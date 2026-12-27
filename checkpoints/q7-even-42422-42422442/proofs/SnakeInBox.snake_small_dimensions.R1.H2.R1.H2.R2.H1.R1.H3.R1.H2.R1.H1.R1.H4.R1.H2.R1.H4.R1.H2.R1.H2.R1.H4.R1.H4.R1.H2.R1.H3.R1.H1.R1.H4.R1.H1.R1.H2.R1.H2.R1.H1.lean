import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s24916 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 112159850692684) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 1144019866925105216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 140753863868476) (lf 16040943819) (lf 16040943819))) (node (node (lf 1663115) (lf 3506559) (lf 1663115) (lf 1663115)) (node (lf 16174686353) (lf 9371900836136794882072) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353741) (lf 122607358148656) (lf 132506252353741) (lf 132506252353741)) (lf 132507192074417)) (node (node (lf 12282175639) (lf 954870335600754742) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399027) (lf 819747499211669544) (lf 34638710399027) (lf 34638710399027)) (node (lf 761883) (lf 1153014974101405732) (lf 761883) (lf 761883)) (lf 8389615723)) (node (node (lf 88859811120682653817520134) (lf 837761899331797032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953526449) (lf 123158724870216) (lf 12953526449) (lf 12953526449)) (node (lf 7315693605) (lf 8707908131370195288106) (lf 7315693605) (lf 7315693605)) (lf 3359007))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 15906218155) (lf 6715326495137909162008) (lf 15906218155) (lf 15906218155)) (node (lf 14027432139) (lf 116009886015530) (lf 14027432139) (lf 14027432139)) (node (lf 110016824868412175078228012) (lf 1153052362329145452) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 918828891648376964) (lf 112163273441356) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 31339772796967) (lf 7379472335485979164702) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 1044951124778221630) (lf 1728659) (lf 1728659)) (lf 8892402629997261095088)) (node (node (lf 2080595987) (lf 1008916280780783688) (lf 2080595987) (lf 2080595987)) (node (lf 68723839311931) (lf 8855392010868080934952) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241820749) (lf 1153022670682914852) (lf 6241820749) (lf 6241820749)) (lf 69827243663423)) (node (node (lf 31338833174537) (lf 94567664681004) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 131956428636256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 8707718983484380266544) (lf 7047274567) (lf 7047274567)) (lf 3326247))) (node (node (node (lf 2617434119) (lf 3309933) (lf 2617434119) (lf 2617434119)) (node (lf 12819194023) (lf 8855211858086892765208) (lf 12819194023) (lf 12819194023)) (node (lf 131405666967695) (lf 1004407181514620964) (lf 131405666967695) (lf 131405666967695)) (lf 13503521126143666995278)) (node (node (lf 9731956873) (lf 107212987891742) (lf 9731956873) (lf 9731956873)) (node (lf 105015642841255) (lf 7527109338470707314718) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 8707655911099364409352) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13724918087124272316500)) (node (node (lf 1581209) (lf 123156242038880) (lf 1581209) (lf 1581209)) (node (lf 11732696719070832541726) (lf 7527172396562072010796) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1585320401457315920) (lf 1153052357497307172) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304358904001)) (node (node (lf 128104447402149) (lf 954863186225037366) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512007) (lf 1144014369366933558) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642313) (lf 140749434224690) (lf 66528037642313) (lf 66528037642313)) (lf 3326259))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 110511187435657) (lf 110511187435657)) (node (lf 1450033) (lf 7084387477402337886232) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 950356289807319082) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946257)) (node (node (lf 1812111379) (lf 13691805772) (lf 1812111379) (lf 1812111379)) (node (lf 35737953443865) (lf 1008893186003435550) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385241) (lf 140749299908628) (lf 5973385241) (lf 5973385241)) (lf 17114783987)) (node (node (lf 24741763391493) (lf 1008889889079164952) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114325151) (lf 109963645616186) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 8560081977201117233194) (lf 1990887) (lf 1990887)) (lf 3211529)) (node (node (lf 128105521160329) (lf 1008911879311720512) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877768) (lf 1008908579166224442) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992019110461608) (lf 140750239547452) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 1144030863249358932) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181279307) (lf 1144024264971616328) (lf 7181279307) (lf 7181279307)) (node (lf 9224444023324234301610) (lf 1153055658179723332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187979) (lf 89620802043934) (lf 1187979) (lf 1187979)) (node (lf 132504104607889) (lf 9371954879332323426328) (lf 132504104607889) (lf 132504104607889)) (node (lf 8265082710607389065360) (lf 140751649783858) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141303419347177)) (node (node (lf 12282224791) (lf 1080971125435793466) (lf 12282224791) (lf 12282224791)) (node (lf 34638576115755) (lf 7379562412976084877352) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 7231916400593078714404) (lf 1007691) (lf 1007691)) (lf 17114816755)) (node (node (lf 100616656707719) (lf 927833891879370792) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231119024) (lf 139651399532616) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709733) (lf 828759092486406192) (lf 15906709733) (lf 15906709733)) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 15906218149) (lf 8855148807692109463576) (lf 15906218149) (lf 15906218149)) (node (lf 15906513101) (lf 116008006680590) (lf 15906513101) (lf 15906513101)) (lf 132507057823949)) (node (node (lf 1216014782356905994) (lf 13087408252) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 34638307680295) (lf 105563719991326) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 1062977070374420584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852679219)) (node (node (lf 10551960965571011592206) (lf 1144024269602144328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1423205656064114732) (lf 9372026945722454507560) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 778319) (lf 1062939679261163556) (lf 778319) (lf 778319)) (lf 14093884496544365527102)) (node (node (lf 26940786647049) (lf 13422952520) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853765) (lf 16107110512) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 8707800048277673082928) (lf 6912794663) (lf 6912794663)) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3244399) (lf 11208302727) (lf 11208302727)) (node (lf 16040583339) (lf 109961363914776) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125297806) (lf 1062972118612672548) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175194347)) (node (node (lf 114910844559503) (lf 1080971124496269356) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076653869361651925158) (lf 9371783745845017919518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777815) (lf 1153022668803866632) (lf 1777815) (lf 1777815)) (lf 16443654356)) (node (node (lf 1843393) (lf 131954482577520) (lf 1843393) (lf 1843393)) (node (lf 12953575607) (lf 918828890037256236) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564909264) (lf 828753594928267302) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 141304291655872)) (node (node (lf 101716168335497) (lf 864793392700719162) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453701) (lf 8855301948771138011194) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 1044936275599523896) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178809))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62126769446953) (lf 837753101896597528) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396716473473078755400) (lf 116009885728810) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 62129856716849)) (node (node (lf 46730922074131) (lf 14227767363) (lf 46730922074131) (lf 46730922074131)) (node (lf 11511308769138242404392) (lf 1144001175227432990) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120901705) (lf 140753058463764) (lf 8120901705) (lf 8120901705)) (lf 16577781943)) (node (node (lf 10773348921001831055364) (lf 819742003264143390) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356260913) (lf 131953878499386) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925315) (lf 1153018273038991402) (lf 1925315) (lf 1925315)) (lf 3162383)) (node (node (lf 8560118009301034123400) (lf 1144019868133081152) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 9372026955618059157562) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992018976014504) (lf 1044949469739221052) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 59927477755949) (lf 1144037460319125600) (lf 59927477755949) (lf 59927477755949)) (node (lf 15772278987) (lf 9372026965513663807564) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930637) (lf 8781713142954398154832) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187973) (lf 1179683) (lf 1187973) (lf 1187973)) (node (lf 11289920815357025861650) (lf 92369580261406) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8855446076609772716176) (lf 129749620514876) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 141303419347121)) (node (node (lf 31337759301653) (lf 954870336271843392) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001528610987) (lf 7527172394363048755240) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056415) (lf 8781442902787499622436) (lf 2056415) (lf 2056415)) (lf 16846250171)) (node (node (lf 1384489) (lf 92368641392680) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 13691191372) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 855780690384879664) (lf 16443613413) (lf 16443613413)) (lf 3260709))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 11879669903) (lf 6715371531134182948888) (lf 11879669903) (lf 11879669903)) (node (lf 61028331806735) (lf 950352990869733412) (lf 61028331806735) (lf 61028331806735)) (lf 8855504637150434525356)) (node (node (lf 10671480971) (lf 918841536568459288) (lf 10671480971) (lf 10671480971)) (node (lf 93696104703966975552176150) (lf 116558836432926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134154915848402) (lf 6493992579054663139336) (lf 134154915848402) (lf 134154915848402)) (lf 16443662515)) (node (node (lf 10671546511) (lf 112163273277516) (lf 10671546511) (lf 10671546511)) (node (lf 69823350956091) (lf 112161729380396) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827023) (lf 1153029267752779812) (lf 1827023) (lf 1827023)) (lf 141304358953199)) (node (node (lf 57727112224777) (lf 15033565280) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 17046683768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 8781695110963702595632) (lf 15638257831) (lf 15638257831)) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 16040386703) (lf 123155503644696) (lf 16040386703) (lf 16040386703)) (node (lf 44535523156041) (lf 140752454975524) (lf 44535523156041) (lf 44535523156041)) (lf 17114734831)) (node (node (lf 1450129) (lf 12215148598) (lf 1450129) (lf 1450129)) (node (lf 9076653868811560468630) (lf 8855301933377975222302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023647) (lf 1153049057083326472) (lf 2023647) (lf 2023647)) (lf 2023543)) (node (node (lf 303139) (lf 711652313672171544) (lf 303139) (lf 303139)) (node (lf 105015911309471) (lf 102266795671606) (lf 105015911309471) (lf 105015911309471)) (node (lf 942183) (lf 1062940778772791334) (lf 942183) (lf 942183)) (lf 3162371)) (node (node (lf 97318121808009) (lf 954865385248292922) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 900822188377571386) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 8707718987882426777656) (lf 132506789404873) (lf 132506789404873)) (lf 3506491))) (node (node (node (lf 7379454317793767399556) (lf 3416479) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1369155863667154984) (lf 9371810764144247308312) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709085573321) (lf 950373881993625642) (lf 123709085573321) (lf 123709085573321)) (lf 62129454063665)) (node (node (lf 1243039678253408260) (lf 15033983072) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 106115288604825) (lf 105564391079976) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368537) (lf 1153012775078117412) (lf 14564368537) (lf 14564368537)) (lf 13872496543863466164312)) (node (node (lf 1026915284316102818) (lf 918821195066474526) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1441187619047702584) (lf 109964048269376) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1597603) (lf 936842186350624810) (lf 1597603) (lf 1597603)) (lf 3178773)) (node (node (lf 10994736881380184383522) (lf 1008916277358231624) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128106595131529) (lf 9371864829330008408128) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 1062977062656868412) (lf 7315742763) (lf 7315742763)) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 11879686315) (lf 139647641436280) (lf 11879686315) (lf 11879686315)) (node (lf 59928551710789) (lf 123153624793184) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 8781713156148537688168) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758734481) (lf 107214598701110) (lf 13758734481) (lf 13758734481)) (node (lf 1089973376418857106) (lf 8264898036627138740254) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 679955) (lf 17180549180) (lf 679955) (lf 679955)) (lf 132506789224625)) (node (node (lf 101715094462601) (lf 107215269625920) (lf 101715094462601) (lf 101715094462601)) (node (lf 137451705688234) (lf 9371846801737359360040) (lf 137451705688234) (lf 137451705688234)) (node (lf 137453853360330) (lf 828752495416639524) (lf 137453853360330) (lf 137453853360330)) (lf 14020088513050675347516)) (node (node (lf 57727112241189) (lf 900814493138354220) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042086981) (lf 123159530176596) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 1062946276330930224) (lf 16443547813) (lf 16443547813)) (lf 3211559))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 16040468647) (lf 7822176175558769311768) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929432590) (lf 1004403882979688484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1957999)) (node (node (lf 9731956873) (lf 918841536971112478) (lf 9731956873) (lf 9731956873)) (node (lf 105015777091751) (lf 10604216350) (lf 105015777091751) (lf 105015777091751)) (node (lf 679959) (lf 747672308961034248) (lf 679959) (lf 679959)) (lf 68727597867123)) (node (node (lf 1581215) (lf 116561319755860) (lf 1581215) (lf 1581215)) (node (lf 34638576148511) (lf 11543707692) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 1153049058962374692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099197104318)) (node (node (lf 57728185999369) (lf 17046831230) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 864791192066850870) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 1153051258790969392) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419))) (node (node (node (lf 9740205152082650513412) (lf 3342709) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071953479747289230) (lf 139648178307096) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843434569) (lf 950363986120392742) (lf 62127843434569) (lf 62127843434569)) (lf 17114718415)) (node (node (lf 14026940553) (lf 13087752250) (lf 14026940553) (lf 14026940553)) (node (lf 66524816023607) (lf 8855355976573503766558) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002143725928598) (lf 1062927584633257998) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8121147447)) (node (node (lf 1351843) (lf 864774701003046936) (lf 1351843) (lf 1351843)) (node (lf 140200551866527) (lf 131953610063926) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990885) (lf 1153051258119880742) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 128104447385737) (lf 102264246075450) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 918836586887086138) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388457) (lf 9003074058645175894072) (lf 132506789388457) (lf 132506789388457)) (lf 3350935))) (node (node (node (lf 2885902347) (lf 3359103) (lf 2885902347) (lf 2885902347)) (node (lf 16174686381) (lf 918817895189413912) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573265) (lf 1098994318964588586) (lf 123709085573265) (lf 123709085573265)) (lf 132507192107217)) (node (node (lf 3691192343) (lf 1335420) (lf 3691192343) (lf 3691192343)) (node (lf 101717040758936) (lf 11275272232) (lf 101717040758936) (lf 101717040758936)) (node (lf 1008925627771322520) (lf 7674611236765148987428) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 13872496542763149099064)) (node (node (lf 1368103) (lf 86871083253790) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 131954281152576) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852597349) (lf 1098971775351881770) (lf 7852597349) (lf 7852597349)) (lf 3375385)) (node (node (lf 12550758539) (lf 1144024266179592264) (lf 12550758539) (lf 12550758539)) (node (lf 128107668906121) (lf 1080969471739166784) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846266603) (lf 1071986461069115452) (lf 16846266603) (lf 16846266603)) (lf 3457353))))) (node (node (node (node (node (lf 90117) (lf 3293521) (lf 90117) (lf 90117)) (node (lf 33538393350187) (lf 1144026465202847820) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443769480) (lf 8855355999663247949896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 8560226106682844512324) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 132503030833321) (lf 8855446045267516456984) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353737) (lf 1004407182319927344) (lf 132506252353737) (lf 132506252353737)) (lf 141303419363537)) (node (node (lf 10671546515) (lf 900827140340645946) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399019) (lf 7084387486198430908456) (lf 34638710399019) (lf 34638710399019)) (node (lf 680011) (lf 6789194542823244169252) (lf 680011) (lf 680011)) (lf 8389615675)) (node (node (lf 10847144912192639614982) (lf 864783497096069160) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197695665) (lf 131954818023496) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564549) (lf 9003074050948594499626) (lf 7852564549) (lf 7852564549)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 11879686309) (lf 7084261376612771282968) (lf 11879686309) (lf 11879686309)) (node (lf 13758980293) (lf 950352988990685192) (lf 13758980293) (lf 13758980293)) (node (lf 110016824881924623227781164) (lf 1153055660864077932) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1171471) (lf 123158389719136) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 7527046288075924013086) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 1044957721847988286) (lf 1744981) (lf 1744981)) (lf 9445818464107209818288)) (node (node (lf 2080595979) (lf 1080973874818842696) (lf 2080595979) (lf 2080595979)) (node (lf 68723570860077) (lf 8855446054063609479208) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389369941) (lf 855774093315112996) (lf 8389369941) (lf 8389369941)) (lf 69826975227967)) (node (node (lf 57728185999399) (lf 12214992950) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747322053) (lf 15033368672) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 8707746005082144538672) (lf 7047274535) (lf 7047274535)) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3342701) (lf 4765048839) (lf 4765048839)) (node (lf 11476983951) (lf 100065759117336) (lf 11476983951) (lf 11476983951)) (node (lf 131405532717199) (lf 950373881590972452) (lf 131405532717199) (lf 131405532717199)) (lf 13503584177088541573198)) (node (node (lf 97316511015049) (lf 107212987924510) (lf 97316511015049) (lf 97316511015049)) (node (lf 135801968418983) (lf 7600896314765679738910) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777875) (lf 1153018270757289992) (lf 1777875) (lf 1777875)) (lf 13724936101522781798484)) (node (node (lf 1843353) (lf 123158389522528) (lf 1843353) (lf 1843353)) (node (lf 106115691405495) (lf 8855337969871575646252) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272273) (lf 1153055656032239652) (lf 15101272273) (lf 15101272273)) (lf 141303419248833)) (node (node (lf 101716705222823) (lf 1008906381753581622) (lf 101716705222823) (lf 101716705222823)) (node (lf 15503843527) (lf 7379562422871689527354) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642281) (lf 8707718984583891894322) (lf 66528037642281) (lf 66528037642281)) (lf 3359031))) (node (node (node (lf 110512261177481) (lf 3449251) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416605737) (lf 7527109335172172431384) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192777) (lf 1004399485335765034) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946225)) (node (node (lf 3422724115) (lf 13826023502) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023593) (lf 1080950780041494558) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288969) (lf 101159096746004) (lf 6510288969) (lf 6510288969)) (lf 16577880247)) (node (node (lf 10773096719422698307588) (lf 83572548370456) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9371810785588751548574) (lf 112162668904506) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1892547) (lf 8707655929791062081578) (lf 1892547) (lf 1892547)) (lf 3227913)) (node (node (lf 6789194545579406164104) (lf 1080969473349779520) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147973) (lf 1008908579434659898) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 1062957271447273532) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (node (lf 59927477723179) (lf 1080987065535823968) (lf 59927477723179) (lf 59927477723179)) (node (lf 5167996939) (lf 8855446073854818779212) (lf 5167996939) (lf 5167996939)) (node (lf 1941613) (lf 8707908152260916215888) (lf 1941613) (lf 1941613))) (node (node (lf 11611021451) (lf 107212988088350) (lf 11611021451) (lf 11611021451)) (node (lf 8855301943827363070096) (lf 1080947481506611224) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8855378520966094717072) (lf 1044957721445335096) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 132507057856721)) (node (node (lf 12282159239) (lf 107214866939962) (lf 12282159239) (lf 12282159239)) (node (lf 34638576050203) (lf 8855301938875533361192) (lf 34638576050203) (lf 34638576050203)) (node (lf 614427) (lf 7674638258362913259556) (lf 614427) (lf 614427)) (lf 17114816747)) (node (node (lf 12282290311) (lf 954855489643642920) (lf 12282290311) (lf 12282290311)) (node (lf 565315) (lf 116561923440716) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 8560118009296671146032) (lf 16443580645) (lf 16443580645)) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907620) (lf 711652312061558808) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15906480325) (lf 950363984509779982) (lf 15906480325) (lf 15906480325)) (lf 132507057823917)) (node (node (lf 1216014782356905990) (lf 139651064135806) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 34638307581975) (lf 109961766567966) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771141) (lf 1099005866588143720) (lf 134704738771141) (lf 134704738771141)) (lf 111830139851395719213236274)) (node (node (lf 10551960982613777399830) (lf 1008918479804039244) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 102266124582956) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 1098968476816998436) (lf 1040479) (lf 1040479)) (lf 14093884494345342271550)) (node (node (lf 57727649128485) (lf 13691387980) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 16107143280) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 8781587024572645507120) (lf 16040927463) (lf 16040927463)) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 16040419471) (lf 112160387203096) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125265038) (lf 1071972720797663268) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192058063)) (node (node (lf 1187977) (lf 107213927415852) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925142) (lf 7527136360068471586846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728711) (lf 1044909887320457224) (lf 1728711) (lf 1728711)) (lf 134706416615636)) (node (node (lf 15100747921) (lf 1144046259834699888) (lf 15100747921) (lf 15100747921)) (node (lf 140200686117047) (lf 8855364991469339918380) (lf 140200686117047) (lf 140200686117047)) (node (lf 843877) (lf 8707691956389057855526) (lf 843877) (lf 843877)) (lf 1157564758318907584)) (node (node (lf 128105521160359) (lf 900822189719748666) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 864793391090106426) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 1062950674377441336) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277113))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369129474381414440) (lf 9371783742546483036184) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 114912858317001) (lf 122606955495466) (lf 114912858317001) (lf 114912858317001)) (lf 62129722695761)) (node (node (lf 46730922074117) (lf 14228676692) (lf 46730922074117) (lf 46730922074117)) (node (lf 11511308765289750265880) (lf 94569274638376) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120901657) (lf 140753326931988) (lf 8120901657) (lf 8120901657)) (lf 1144050111280365750)) (node (node (lf 10773348923200854310916) (lf 837756401773658142) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356228145) (lf 12483231802) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925283) (lf 8707664936990316838954) (lf 1925283) (lf 1925283)) (lf 3211535)) (node (node (lf 8560118009301034107016) (lf 918844284810657864) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035269) (lf 8265060184905422045248) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 1062963868517138492) (lf 1925227) (lf 1925227)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 59927477723173) (lf 131951059992688) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893197963) (lf 1008919574282502222) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930605) (lf 9003074071839315427408) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11611021445) (lf 1335440) (lf 11611021445) (lf 11611021445)) (node (lf 102816619585683) (lf 7084306415907579953182) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728595) (lf 129756532932668) (lf 1728595) (lf 1728595)) (lf 132507057660081)) (node (node (lf 31337759285257) (lf 1008913531800387648) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 7822320299542938452008) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728715) (lf 9002803831672416895012) (lf 1728715) (lf 1728715)) (lf 1144052310303654074)) (node (node (lf 26940786663461) (lf 92368641425448) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 13691224140) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 882802288551755824) (lf 15906676933) (lf 15906676933)) (lf 3309861))) (node (node (node (lf 1351813) (lf 3211625) (lf 1351813) (lf 1351813)) (node (lf 16040468651) (lf 7084306412609045069848) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465414) (lf 1004396186398179364) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1080994218401956012)) (node (node (lf 10671480967) (lf 1080971123154092056) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407757334) (lf 123155906297886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134154714497220) (lf 738665109706276872) (lf 134154714497220) (lf 134154714497220)) (lf 16577880243)) (node (node (lf 999903581552427150) (lf 1144026468625399884) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356211743) (lf 116559775957036) (lf 35738356211743) (lf 35738356211743)) (node (lf 2089183) (lf 8707800041680603316260) (lf 2089183) (lf 2089183)) (lf 141304358887615)) (node (node (lf 31339370061833) (lf 16107307120) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 17046683772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 9003056039848619868208) (lf 16040911015) (lf 16040911015)) (lf 3244337))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 16040583311) (lf 131951596797976) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412365) (lf 950352991003951142) (lf 53331750412365) (lf 53331750412365)) (lf 16175194319)) (node (node (lf 1712273) (lf 12214362166) (lf 1712273) (lf 1712273)) (node (lf 1515577) (lf 864777998195752990) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 1153051256106614792) (lf 2023623) (lf 2023623)) (lf 8121147507)) (node (node (lf 319523) (lf 756688309945958424) (lf 319523) (lf 319523)) (node (lf 140200551866551) (lf 105565330604086) (lf 140200551866551) (lf 140200551866551)) (node (lf 106994141370981130044981282) (lf 140748628918310) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3252619)) (node (node (lf 128104984289445) (lf 1008908580776837178) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874309) (lf 9371846811632964010042) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404841) (lf 8707800052675719594040) (lf 132506789404841) (lf 132506789404841)) (lf 3244349))) (node (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 11879686313) (lf 8265060162915189489688) (lf 11879686313) (lf 11879686313)) (node (lf 132505178595529) (lf 1044951123436044330) (lf 132505178595529) (lf 132505178595529)) (lf 13577312605488510992464)) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (node (lf 864792845495894168) (lf 109962437656616) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272265) (lf 6494019616045590200356) (lf 15101272265) (lf 15101272265)) (lf 13872496543863466164280)) (node (node (lf 8412490009117514285188) (lf 927828394321231902) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702576) (lf 112163071557696) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 1044928579018129450) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227925)) (node (node (lf 10994736873683535806474) (lf 1080973871396290632) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107668971721) (lf 927847084408291392) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 1071984262045827132) (lf 7449960491) (lf 7449960491)) (lf 3293511)))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 139647641436284) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 1144037459111116896) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630988) (lf 9003074085033454960744) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1417349) (lf 107214867136570) (lf 1417349) (lf 1417349)) (node (lf 8929061901273685835922) (lf 8855193846986918133790) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 17181597756) (lf 1745107) (lf 1745107)) (lf 141303419117745)) (node (node (lf 12416393353) (lf 1144021520621748288) (lf 12416393353) (lf 12416393353)) (node (lf 137451504287914) (lf 8265060171711282511912) (lf 137451504287914) (lf 137451504287914)) (node (lf 6510321749) (lf 8560118002699601379364) (lf 6510321749) (lf 6510321749)) (lf 14020088513050675216444)) (node (node (lf 31339370061863) (lf 918828891647868972) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734412128261) (lf 131955623329876) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 1071953475719888944) (lf 15369543845) (lf 15369543845)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 12819243151) (lf 756688308335345688) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644899552838074382) (lf 116009483075620) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826572574823)) (node (node (lf 1187983) (lf 954870333990141982) (lf 1187983) (lf 1187983)) (node (lf 135802505339063) (lf 139648580960286) (lf 135802505339063) (lf 135802505339063)) (node (lf 778263) (lf 8707610875103090622472) (lf 778263) (lf 778263)) (lf 68727329415253)) (node (node (lf 1843359) (lf 116561319788628) (lf 1843359) (lf 1843359)) (node (lf 69823216705567) (lf 11543740460) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 8781713118765142343716) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881518900173848766)) (node (node (lf 97318121824421) (lf 837769595913191478) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217785703672605851654) (lf 8265060179407863906358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1153055656837546032) (lf 1908841) (lf 1908841)) (lf 3195187))) (node (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1071961176731369614) (lf 7084369463003828371480) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192783) (lf 1044957720237375526) (lf 62128917192783) (lf 62128917192783)) (lf 9372026984762366017742)) (node (node (lf 114910844559497) (lf 12886237248) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339772715033) (lf 918821193724297246) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288981) (lf 140747018305550) (lf 6510288981) (lf 6510288981)) (lf 8523800691)) (node (node (lf 1368227) (lf 900803498022076440) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 12214796342) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 6789194546121779052586) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 101716705222793) (lf 1144016569598197818) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729259970569) (lf 9371864826031473524794) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 1153051259327840312) (lf 128108474212521) (lf 128108474212521)) (lf 3375425))) (node (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (node (lf 12953460905) (lf 7822347312344609701912) (lf 12953460905) (lf 12953460905)) (node (lf 132505178595473) (lf 140751649718314) (lf 132505178595473) (lf 132505178595473)) (lf 132507192107185)) (node (node (lf 2080563219) (lf 1597564) (lf 2080563219) (lf 2080563219)) (node (lf 864792845495894168) (lf 11275305000) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761939) (lf 8560054952304818077732) (lf 761939) (lf 761939)) (lf 2056315)) (node (node (lf 10846928731713944436742) (lf 86871083286558) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953575609) (lf 12885884992) (lf 12953575609) (lf 12953575609)) (node (lf 7047258181) (lf 140748897353770) (lf 7047258181) (lf 7047258181)) (lf 3424537)) (node (node (lf 15772115115) (lf 927853683088670796) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443769540) (lf 1080969472007602240) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 1099008059235991612) (lf 15906726091) (lf 15906726091)) (lf 3391821))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 90119) (lf 90119)) (node (lf 59926672416811) (lf 1008919575893114958) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443753096) (lf 8265096218100487585864) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250155) (lf 1153049061109858372) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 1335363) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607913) (lf 1008889887468552216) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085524113) (lf 1062965522348212272) (lf 123709085524113) (lf 123709085524113)) (lf 141303419363505)) (node (node (lf 12282159251) (lf 918841538850160698) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399003) (lf 7379535391378320605224) (lf 34638710399003) (lf 34638710399003)) (node (lf 1007699) (lf 792723698397610020) (lf 1007699) (lf 1007699)) (lf 8523833459)) (node (node (lf 12282306727) (lf 900812294115098664) (lf 12282306727) (lf 12282306727)) (node (lf 17248559289) (lf 13422755912) (lf 17248559289) (lf 17248559289)) (node (lf 7852564517) (lf 1153051258388316202) (lf 7852564517) (lf 7852564517)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 7526983234382605828120) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480331) (lf 950349690858405902) (lf 15906480331) (lf 15906480331)) (lf 132507057873101)) (node (node (lf 1215988393071165446) (lf 131954482741360) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 31339772698647) (lf 100066161770526) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 1062965524495695952) (lf 64327135043605) (lf 64327135043605)) (lf 9445818464106941382832)) (node (node (lf 3959676955) (lf 109964249989192) (lf 3959676955) (lf 3959676955)) (node (lf 68723839311917) (lf 1008898683561574440) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389369933) (lf 936838887815741476) (lf 8389369933) (lf 8389369933)) (lf 14093884496544902529118)) (node (node (lf 57727112241161) (lf 12483428410) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 15033401440) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 1153029268558086192) (lf 7449927719) (lf 7449927719)) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3162479) (lf 9597689991) (lf 9597689991)) (node (lf 16040419495) (lf 102264782405656) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297862) (lf 1044957720103157796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13503584177088541540430)) (node (node (lf 114908697059465) (lf 1144021518340046878) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322663) (lf 8855274911780210950174) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777863) (lf 828737102253850632) (lf 1777863) (lf 1777863)) (lf 134706416615636)) (node (node (lf 1581201) (lf 123158389555296) (lf 1581201) (lf 1581201)) (node (lf 12953575611) (lf 8265060173910305767468) (lf 12953575611) (lf 12953575611)) (node (lf 17248821465) (lf 765703200144965670) (lf 17248821465) (lf 17248821465)) (lf 141304291786976)) (node (node (lf 97318121824393) (lf 100065222787126) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893165191) (lf 7527136375461634375738) (lf 13893165191) (lf 13893165191)) (node (lf 66527500509225) (lf 855785088431390776) (lf 66527500509225) (lf 66527500509225)) (lf 3424567))) (node (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (node (lf 62125695672361) (lf 8264979098121896673304) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226540220488) (lf 950357389318963242) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 62129856913489)) (node (node (lf 12013723795) (lf 14227767331) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 1080950780309930014) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967257) (lf 129749620326420) (lf 8120967257) (lf 8120967257)) (lf 17114783975)) (node (node (lf 10773348923201055662114) (lf 756691608480841758) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1581121) (lf 116560715481146) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 8781442906086034505770) (lf 1892515) (lf 1892515)) (lf 3293449)) (node (node (lf 8560118009301034123428) (lf 105562780926016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 1080966173204283450) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 1098986069003108412) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 123154966970464) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893214411) (lf 1008918475039309900) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930667) (lf 8781695128555888640080) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1417355) (lf 107213659177000) (lf 1417355) (lf 1417355)) (node (lf 1466419) (lf 1080947481775046680) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 122608297689148) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507057856689)) (node (node (lf 6715326495144419672198) (lf 900827140743299136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558541550665754) (lf 864783495485456424) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007643) (lf 8560081973902582349860) (lf 1007643) (lf 1007643)) (lf 17114816699)) (node (node (lf 15503646887) (lf 1008898685172187176) (lf 15503646887) (lf 15503646887)) (node (lf 581699) (lf 123158993305676) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 8707691961886615994416) (lf 15638241477) (lf 15638241477)) (lf 3195173))) (node (node (node (lf 1122437) (lf 3309923) (lf 1122437) (lf 1122437)) (node (lf 11879669927) (lf 9371657641756916432920) (lf 11879669927) (lf 11879669927)) (node (lf 1062963875027697860) (lf 116009885581332) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1080994218402152652)) (node (node (lf 113810124972175) (lf 10939990040) (lf 113810124972175) (lf 113810124972175)) (node (lf 65425170161703) (lf 112160789856286) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098997070630109380) (lf 140753327775852) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16577896691)) (node (node (lf 10551960982613777399822) (lf 1080976073842098252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244535) (lf 105564659515436) (lf 35738356244535) (lf 35738356244535)) (node (lf 778271) (lf 140748494700580) (lf 778271) (lf 778271)) (lf 141304358985975)) (node (node (lf 31338833158153) (lf 13825605710) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 139654083887216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 9002947953457562779696) (lf 16577798375) (lf 16577798375)) (lf 3391789))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 12819161231) (lf 113259898847256) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092016033906830) (lf 1098994318561935396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175194343)) (node (node (lf 11879456905) (lf 1144021519279570988) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 7600923336363444011038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023635) (lf 1062924286098374664) (lf 2023635) (lf 2023635)) (lf 134706416615636)) (node (node (lf 1008911880251703440) (lf 13087244408) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 17114341567) (lf 8855446056262632734764) (lf 17114341567) (lf 17114341567)) (node (lf 876645) (lf 1153022670817132582) (lf 876645) (lf 876645)) (lf 1157564758318907584)) (node (node (lf 128104447402121) (lf 918836588229263418) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 864793391358541882) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487591464) (lf 1098979471933276216) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359035))) (node (node (node (lf 7379454317793297612932) (lf 3375485) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11216124835161333661736) (lf 7527136356769936703512) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709085573325) (lf 950363986388828202) (lf 123709085573325) (lf 123709085573325)) (lf 62129722695729)) (node (node (lf 1243006692703223812) (lf 15033172003) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 106115288719529) (lf 100066832859176) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272277) (lf 140753461166100) (lf 15101272277) (lf 15101272277)) (lf 66528440295481)) (node (node (lf 125905692598437) (lf 864777999537930270) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222010417) (lf 12483264570) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 828755793951522858) (lf 1990851) (lf 1990851)) (lf 3244303)) (node (node (lf 1400875) (lf 927851484065415240) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 8855355995265201438784) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1071971067906097212) (lf 7449976939) (lf 7449976939)) (lf 3260741)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 11068532865974057410602) (lf 131951060025456) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8634004080183119200394) (lf 1008919574550937678) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722466349) (lf 1153051260938453072) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1417361) (lf 1179715) (lf 1417361) (lf 1417361)) (node (lf 133603213631667) (lf 7379454321087469649950) (lf 133603213631667) (lf 133603213631667)) (node (lf 696403) (lf 129749620613180) (lf 696403) (lf 696403)) (lf 141303419314385)) (node (node (lf 10330573028832560988180) (lf 1080971125838446656) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 104466155454634) (lf 900812292504485928) (lf 104466155454634) (lf 104466155454634)) (node (lf 2056403) (lf 1153018272636338212) (lf 2056403) (lf 2056403)) (lf 68727329366077)) (node (node (lf 31338833174565) (lf 1144006673993547816) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 139651667968076) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 936845484885508144) (lf 15906676901) (lf 15906676901)) (lf 3326245))) (node (node (node (lf 1613957) (lf 3228009) (lf 1613957) (lf 1613957)) (node (lf 12819243175) (lf 7379454317788934766616) (lf 12819243175) (lf 12819243175)) (node (lf 100948774286038799349235726) (lf 950356289404665892) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1067481769849749676)) (node (node (lf 13892837519) (lf 10940039198) (lf 13892837519) (lf 13892837519)) (node (lf 105015777091763) (lf 131951999451166) (lf 105015777091763) (lf 105015777091763)) (node (lf 974937) (lf 8707601867903835865096) (lf 974937) (lf 974937)) (lf 16846315699)) (node (node (lf 1302681) (lf 1008922877850550356) (lf 1302681) (lf 1302681)) (node (lf 69823350956087) (lf 123156845821996) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826975) (lf 1153035864822644772) (lf 1826975) (lf 1826975)) (lf 9445881521099734106334)) (node (node (lf 57728186064937) (lf 1179768) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172895966150788) (lf 7084387493895012302902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 8781713125362212110384) (lf 16577781927) (lf 16577781927)) (lf 3309873))) (node (node (node (lf 40134926082057) (lf 3195253) (lf 40134926082057) (lf 40134926082057)) (node (lf 855780697633505422) (lf 10201530392) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843434573) (lf 1004403883113906214) (lf 62127843434573) (lf 62127843434573)) (lf 17114718443)) (node (node (lf 14027202705) (lf 13087719478) (lf 14027202705) (lf 14027202705)) (node (lf 35737953558569) (lf 9371810767442782191646) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630359) (lf 1153055654153191432) (lf 1630359) (lf 1630359)) (lf 8523817079)) (node (node (lf 352291) (lf 10201727000) (lf 352291) (lf 352291)) (node (lf 12819325087) (lf 116560447045686) (lf 12819325087) (lf 12819325087)) (node (lf 1892581) (lf 8707800042780114944038) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 101716168319113) (lf 1080966174814896186) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 8265060181606887161914) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 8707908139066776682552) (lf 128108608430249) (lf 128108608430249)) (lf 3277117))) (node (node (node (lf 2885804043) (lf 3506557) (lf 2885804043) (lf 2885804043)) (node (lf 12953460909) (lf 8855355973274968883224) (lf 12953460909) (lf 12953460909)) (node (lf 114912858284177) (lf 1062965521945559082) (lf 114912858284177) (lf 114912858284177)) (lf 132507192107241)) (node (node (lf 2080579607) (lf 1335416) (lf 2080579607) (lf 2080579607)) (node (lf 105565532897448) (lf 116559507521576) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272217) (lf 6789167521225479897124) (lf 15101272217) (lf 15101272217)) (lf 13872496543863466033208)) (node (node (lf 1026913085091496068) (lf 1008893187614048286) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1441187619047669808) (lf 116561118134336) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 1062942977796046890) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 10994736881380117200906) (lf 109960827437128) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311039013001) (lf 9371873836529263165504) (lf 119311039013001) (lf 119311039013001)) (node (lf 7181262891) (lf 1099005860212703292) (lf 7181262891) (lf 7181262891)) (lf 3375433)))) (node (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234469) (lf 6198817661073102192664) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114947140) (lf 1144046255204139120) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824881924623630630956) (lf 1153051262549065832) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1679493) (lf 107215269789760) (lf 1679493) (lf 1679493)) (node (lf 1499191) (lf 756691607138664478) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 17180647484) (lf 1728707) (lf 1728707)) (lf 9445818464107210014928)) (node (node (lf 119309428007049) (lf 918844288233209928) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004372998078634) (lf 8855355982071061905448) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321741) (lf 8707691955289546227748) (lf 6510321741) (lf 6510321741)) (lf 14020088513050138345532)) (node (node (lf 26940786663433) (lf 927836090902626348) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 14228095060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 1098975073886765104) (lf 7449944167) (lf 7449944167)) (lf 3260711))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 16040583345) (lf 7379472332187444281368) (lf 16040583345) (lf 16040583345)) (node (lf 131405666967755) (lf 122606552842276) (lf 131405666967755) (lf 131405666967755)) (lf 69826572574799)) (node (node (lf 11879456911) (lf 1008913529518686238) (lf 11879456911) (lf 11879456911)) (node (lf 101717107859607) (lf 8264961087021922041886) (lf 101717107859607) (lf 101717107859607)) (node (lf 974919) (lf 1153012773199069192) (lf 974919) (lf 974919)) (lf 68727597867109)) (node (node (lf 12953313425) (lf 1144030866671910996) (lf 12953313425) (lf 12953313425)) (node (lf 69823216672799) (lf 139649520484396) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348696) (lf 9003074047650059616292) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9408965512754617893054)) (node (node (lf 101716168335525) (lf 864791193677463606) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893181639) (lf 1008906380142968886) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642343) (lf 828760191998033970) (lf 66528037642343) (lf 66528037642343)) (lf 3227955))) (node (node (node (lf 9740205152083657170950) (lf 3375481) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1071961176731336846) (lf 8264961083723387158552) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750395977) (lf 1062965521677123622) (lf 53331750395977) (lf 53331750395977)) (lf 1974385)) (node (node (lf 14027202705) (lf 13087801408) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136297) (lf 9371864810638310735902) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385289) (lf 1153051256509267982) (lf 5973385289) (lf 5973385289)) (lf 7986896951)) (node (node (lf 1400995) (lf 918817896531591192) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 12214829110) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 792726996932493354) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 128105521225897) (lf 900825488254632000) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874249) (lf 927843786141843514) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 936853181466918972) (lf 132506789159081) (lf 132506789159081)) (lf 3408193))) (node (node (node (lf 1171595) (lf 3408255) (lf 1171595) (lf 1171595)) (node (lf 16174686377) (lf 8265096191712208519192) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556937) (lf 140752455024682) (lf 123709085556937) (lf 123709085556937)) (lf 141303419363561)) (node (node (lf 3691241495) (lf 17046986878) (lf 3691241495) (lf 3691241495)) (node (lf 105565532782744) (lf 139649252048936) (lf 105565532782744) (lf 105565532782744)) (node (lf 761931) (lf 8707628904894762926116) (lf 761931) (lf 761931)) (lf 8523849851)) (node (node (lf 10847144912192706764834) (lf 1144001176435408926) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12953575601) (lf 12885917760) (lf 12953575601) (lf 12953575601)) (node (lf 7047258149) (lf 8707718980185845383210) (lf 7047258149) (lf 7047258149)) (lf 3490073)) (node (node (lf 8633913990596238000266) (lf 1008918476381487180) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7969930299079227113608) (lf 9372026958916594040896) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 140753326932028) (lf 15906726059) (lf 15906726059)) (lf 3359055))))) (node (node (node (node (node (lf 155655) (lf 3473749) (lf 155655) (lf 155655)) (node (lf 33538124898341) (lf 1080977169931173966) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302231115) (lf 1080973870054113352) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 1153051260133146692) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 107212585435160) (lf 13624500363) (lf 13624500363)) (node (lf 132503030800529) (lf 1008889887736987672) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178546321) (lf 1062972119417978928) (lf 132505178546321) (lf 132505178546321)) (lf 132507191877809)) (node (node (lf 10671546503) (lf 954870335869190202) (lf 10671546503) (lf 10671546503)) (node (lf 33539064487979) (lf 9371783751342576058408) (lf 33539064487979) (lf 33539064487979)) (node (lf 679963) (lf 7010555471708161441828) (lf 679963) (lf 679963)) (lf 8523833403)) (node (node (lf 11342766215) (lf 918826692624613416) (lf 11342766215) (lf 11342766215)) (node (lf 17248559281) (lf 13422788680) (lf 17248559281) (lf 17248559281)) (node (lf 6778560549) (lf 1153055656434892842) (lf 6778560549) (lf 6778560549)) (lf 3490079))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 15906250925) (lf 8264852997332330070040) (lf 15906250925) (lf 15906250925)) (node (lf 14027432133) (lf 950352989393338382) (lf 14027432133) (lf 14027432133)) (lf 132507057873069)) (node (node (lf 1216014781350232070) (lf 13087408248) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 65424767508519) (lf 102265185058846) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632900) (lf 1062977069569114216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445818463007429755056)) (node (node (lf 1302559) (lf 109964250021960) (lf 1302559) (lf 1302559)) (node (lf 1423172670715281452) (lf 1080956277599633448) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 794719) (lf 1044925280483246116) (lf 794719) (lf 794719)) (lf 14093884496544902398014)) (node (node (lf 31339370061861) (lf 12886081600) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377215173) (lf 139653010145376) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 8560226095687728234544) (lf 7986798631) (lf 7986798631)) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3211631) (lf 10134560903) (lf 10134560903)) (node (lf 12819193999) (lf 105563317338136) (lf 12819193999) (lf 12819193999)) (node (lf 8191291231262545068174) (lf 1062965521542905892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192090831)) (node (node (lf 14026940559) (lf 918841537910636588) (lf 14026940559) (lf 14026940559)) (node (lf 7010591510958326464662) (lf 837756400431480862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023641) (lf 8707691939896383438856) (lf 2023641) (lf 2023641)) (lf 16443654372)) (node (node (lf 1843345) (lf 131954482544752) (lf 1843345) (lf 1843345)) (node (lf 140200686117051) (lf 8855355984270085161004) (lf 140200686117051) (lf 140200686117051)) (node (lf 17248821457) (lf 8707655927592038826022) (lf 17248821457) (lf 17248821457)) (lf 141304291786944)) (node (node (lf 128104984289447) (lf 1144014370574942262) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 7600923351756606799930) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 882806686598266936) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506487))) (node (node (node (lf 6198790635083801870468) (lf 3539321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 62126769446957) (lf 837753101628162072) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078771784) (lf 950360687853895722) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 62129856913457)) (node (node (lf 115460667523219) (lf 14228414548) (lf 115460667523219) (lf 115460667523219)) (node (lf 66524279021593) (lf 9372026940224896368670) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288921) (lf 17180360724) (lf 6510288921) (lf 6510288921)) (lf 17114783927)) (node (node (lf 88255274378863047984037892) (lf 10604380190) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356260921) (lf 123157785346106) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990891) (lf 9002803834970951778346) (lf 1990891) (lf 1990891)) (lf 3326217)) (node (node (lf 8560081976655523119240) (lf 105562780958784) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 1080966173472718906) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110232232) (lf 140750642249788) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 123154967003232) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 9371954907919625748556) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478797) (lf 9003056057440805912656) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1679499) (lf 107213927612460) (lf 1679499) (lf 1679499)) (node (lf 11289920813158002606098) (lf 9372026936926361485336) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8855446076609906933904) (lf 127557509644348) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 141303419347153)) (node (node (lf 1253401) (lf 918841539252813888) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 9371810772940340330536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608356753915930) (lf 8707655926492527198244) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16846315707)) (node (node (lf 8486322021408760414342) (lf 1080956279210246184) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 131955086458956) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1153022671488221232) (lf 15638241445) (lf 15638241445)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 12819243179) (lf 92369177608216) (lf 12819243179) (lf 12819243179)) (node (lf 1695823) (lf 1004393987374891044) (lf 1695823) (lf 1695823)) (lf 1080994218402152620)) (node (node (lf 13892722831) (lf 13087473688) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 113260301500446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118761551708356) (lf 140753327874156) (lf 118761551708356) (lf 118761551708356)) (lf 16846332147)) (node (node (lf 10551960982613777367054) (lf 112163273244748) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244511) (lf 109962706092076) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843423) (lf 8707718976887310499876) (lf 1843423) (lf 1843423)) (lf 141304358985967)) (node (node (lf 57728185999397) (lf 14228258900) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 1015928) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 8707908134668730171440) (lf 15638257863) (lf 15638257863)) (lf 3178801))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 16040583335) (lf 116558433779736) (lf 16040583335) (lf 16040583335)) (node (lf 1712209) (lf 140751649669156) (lf 1712209) (lf 1712209)) (lf 140203907735759)) (node (node (lf 14026940553) (lf 12214255651) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 8265006123018195828766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728663) (lf 140746615652360) (lf 1728663) (lf 1728663)) (lf 16443539668)) (node (node (lf 1335331) (lf 139651063988348) (lf 1335331) (lf 1335331)) (node (lf 12819325111) (lf 1080958476622889004) (lf 12819325111) (lf 12819325111)) (node (lf 876647) (lf 1044926379994873894) (lf 876647) (lf 876647)) (lf 141303352131776)) (node (node (lf 101716705222821) (lf 927843787484020794) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874311) (lf 9371810782835944980538) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205353373736) (lf 140749836877880) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391803))) (node (node (node (lf 7379454317793767399558) (lf 3391869) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1369155862660481064) (lf 864774699392434200) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 132505178595533) (lf 950367284923760682) (lf 132505178595533) (lf 132505178595533)) (lf 62129722499121)) (node (node (lf 1243039678052057092) (lf 15033720928) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107875993) (lf 102265856147496) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368585) (lf 747687702123823140) (lf 14564368585) (lf 14564368585)) (lf 66528306077753)) (node (node (lf 774711505958748292) (lf 900806796556959774) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 11806208975238779568176) (lf 139650460008506) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 8707691958588081111082) (lf 1990819) (lf 1990819)) (lf 3293455)) (node (node (lf 10994520700901422022666) (lf 954873081829687368) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107668906181) (lf 918839885421969472) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742795) (lf 140751447654460) (lf 7315742795) (lf 7315742795)) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 1144046256412147824) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1080987064193646688) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 1153055658985029712) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1679505) (lf 1597584) (lf 1679505) (lf 1679505)) (node (lf 1089971177395601554) (lf 7527028273677414498334) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 942163) (lf 129757338239036) (lf 942163) (lf 942163)) (lf 141303419314353)) (node (node (lf 10330573028832560988168) (lf 107215269593152) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 137451705688242) (lf 900812292772921384) (lf 137451705688242) (lf 137451705688242)) (node (lf 2056395) (lf 801730897652367396) (lf 2056395) (lf 2056395)) (lf 14020088513050675347548)) (node (node (lf 22542605918217) (lf 11543904300) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 13825409102) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1044931877553012784) (lf 16443547845) (lf 16443547845)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 11879637135) (lf 7527028270378879615000) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465358) (lf 1004399484933111844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1080994217999302828)) (node (node (lf 7600770206283894702214) (lf 13087522846) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101717107957927) (lf 10604183582) (lf 101717107957927) (lf 101717107957927)) (node (lf 729111) (lf 1153011673687425032) (lf 729111) (lf 729111)) (lf 2007157)) (node (node (lf 1302673) (lf 1080980471888609364) (lf 1302673) (lf 1302673)) (node (lf 69823350956063) (lf 131952938975276) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 8707908128071660404772) (lf 1843297) (lf 1843297)) (lf 9445881521099733975230)) (node (node (lf 57727649128457) (lf 1179772) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 7527109351664846848054) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 9003074054247129382960) (lf 15503777959) (lf 15503777959)) (lf 3326257))) (node (node (node (lf 9740061028098481635332) (lf 3309941) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176731369638) (lf 10201563160) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750412361) (lf 116009617293350) (lf 53331750412361) (lf 53331750412361)) (lf 17114718439)) (node (node (lf 11879456905) (lf 12483584058) (lf 11879456905) (lf 11879456905)) (node (lf 35737953558553) (lf 7600977379558972555294) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023575) (lf 8707655914397899292686) (lf 2023575) (lf 2023575)) (lf 8121147495)) (node (node (lf 417827) (lf 819738704729260056) (lf 417827) (lf 417827)) (node (lf 17114325179) (lf 123157516910646) (lf 17114325179) (lf 17114325179)) (node (lf 1925349) (lf 8707908129171172032550) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 128105521160357) (lf 102264246042682) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745221) (lf 8855355991966666555450) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388489) (lf 1153049060304551992) (lf 132506789388489) (lf 132506789388489)) (lf 3277119))) (node (node (node (lf 5033287691) (lf 3539325) (lf 5033287691) (lf 5033287691)) (node (lf 11879686289) (lf 918817894920978456) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353743) (lf 1071972721200316458) (lf 132506252353743) (lf 132506252353743)) (lf 141303419363565)) (node (node (lf 1677910023) (lf 1597560) (lf 1677910023) (lf 1677910023)) (node (lf 105565532897432) (lf 123156577386536) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564270233) (lf 765702100633337892) (lf 14564270233) (lf 14564270233)) (lf 13872496543862660726840)) (node (node (lf 1026915284114751620) (lf 1080950781652107294) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187618913452080) (lf 123158187999296) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315726437) (lf 1071950177185005610) (lf 7315726437) (lf 7315726437)) (lf 3293461)) (node (node (lf 12550774955) (lf 109960827469896) (lf 12550774955) (lf 12550774955)) (node (lf 128107132035209) (lf 1008911877701107776) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 140753058463804) (lf 16040960235) (lf 16040960235)) (lf 3424585)))) (node (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 86871619387416) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285802504266) (lf 1144046255204171888) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 110016382146554406048989228) (lf 1153055660595642472) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1679533) (lf 109964250185800) (lf 1679533) (lf 1679533)) (node (lf 34638441930803) (lf 94568603549726) (lf 34638441930803) (lf 34638441930803)) (node (lf 1990867) (lf 17181696060) (lf 1990867) (lf 1990867)) (lf 9445818464107210014896)) (node (node (lf 972878684850667656) (lf 954873085252239432) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738222026797) (lf 918826691282436136) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389402717) (lf 9002839860469435924516) (lf 8389402717) (lf 8389402717)) (lf 14020088509751603462204)) (node (node (lf 57727649128487) (lf 1080958478233501740) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 139652204838996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 140749300006960) (lf 7986815079) (lf 7986815079)) (lf 3309863))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 16040468623) (lf 7527046284777389129752) (lf 16040468623) (lf 16040468623)) (node (lf 114912858300559) (lf 950363985986175012) (lf 114912858300559) (lf 114912858300559)) (lf 13503584177088541573222)) (node (node (lf 14026940559) (lf 1080971123556745246) (lf 14026940559) (lf 14026940559)) (node (lf 135802102669479) (lf 819742001653530654) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 792708305234821128) (lf 974871) (lf 974871)) (lf 68727597867093)) (node (node (lf 1253521) (lf 1080987068958376032) (lf 1253521) (lf 1253521)) (node (lf 11732417495893935570974) (lf 8855274919476792344620) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1585320401457348688) (lf 1153051257985663012) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358904033)) (node (node (lf 92919941079177) (lf 918834389206007862) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503794375) (lf 1008906380411404342) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755017) (lf 1062947375842558002) (lf 66527500755017) (lf 66527500755017)) (lf 3277107))) (node (node (node (lf 9740205152083657170948) (lf 3408249) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1071961176328683662) (lf 819738703118647320) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843418185) (lf 1098994318696153126) (lf 62127843418185) (lf 62127843418185)) (lf 62129856946281)) (node (node (lf 1543675923) (lf 13423370312) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 9371873817837565493278) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901717) (lf 1062946276330831892) (lf 8120901717) (lf 8120901717)) (lf 8523800631)) (node (node (lf 1466531) (lf 954846693550620696) (lf 1466531) (lf 1466531)) (node (lf 140200551833759) (lf 105565599039546) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925351) (lf 7674638261661448142890) (lf 1925351) (lf 1925351)) (lf 3178761)) (node (node (lf 128104984289417) (lf 918839886764146752) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877828) (lf 9371873833230728282170) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461640) (lf 1062953972912341052) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440961))) (node (node (node (lf 1400971) (lf 3441023) (lf 1400971) (lf 1400971)) (node (lf 16174817457) (lf 8855392002071987912728) (lf 16174817457) (lf 16174817457)) (node (lf 132505178579145) (lf 116010288382000) (lf 132505178579145) (lf 132505178579145)) (lf 132507192074449)) (node (node (lf 10268893331) (lf 900827140072210486) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 7084369471799921393704) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 8781415881189735350308) (lf 1007709) (lf 1007709)) (lf 8389615731)) (node (node (lf 10847144904496058220550) (lf 11275468840) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 17248559295) (lf 139650862661696) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 8707800044979138199594) (lf 7315693637) (lf 7315693637)) (lf 3522841)) (node (node (lf 1417261) (lf 1080976070419546188) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 105561438748736) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 140753461166140) (lf 16846282987) (lf 16846282987)) (lf 3440975))))))
set_option maxRecDepth 524288 in
private def p24916 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c1bb484f90a2213a7b9c5c30ded3dc643d87db10ba1de41ba86f7036e045a777c52d1ddd3bb619780f506e23bb477e4f6f9dfe1f727b6c3531c8e3da27b5c33b1c7f14ac71f4f098a563c227b4c535021204ca770c6e70a663b827b3c40d0a313b861a98ee10e1a3d8c39e4f6584a20bf41674f638ca21d3a7a6c5270a3e1bf47a642c98f0221e4095850d0e4d0b1e16384d7059138fe71f812a9ec3125435f84a89ebf0c841b84f5d86a63b827adc6d506623c227acc12b1dda0dd277ac52709ca147c77a4e79893639e23e7c8710f9d3d5e01680a08f8721ec3e14f558caa3caa7a9cf1510b9202643d880909813cae37086e50ae51f9619987e51e553d462868f0e9e9f1adc37a4f058a5e120c27985488fcb1e041908f048fc71f943f14efb90460c8477d480190a2200271ec52d067a38f27a6c7271e2e14f27a5c5c10c2237c27a4c4e91e8f170437b4f0d880a3c3229cc4e308c614e27a2c49f0a313c361a7831706320a547864f438b62178a7a0c47b08953cfe37e8f0e9e7b12042a44e3d8dfa38f47154f1b8fb61f8443d88250f02208c78d812a9e773c2c07a882702561e263f287889e730abc3e2c8630f893cde40f8f3590c61dea799c6111c4538f671e8f0e9ddf3bbc0954efb9df60dc2437c87110de1c72798c7db0fc221ec4128781104604ac280853c9e0f0cd47838f129dd73bac43c4f2f8c9e1112796c70b0e1215ca3c3c7871df60dca258c0ad088d12b624d84b087470e8c2564f2b81fa3bf2794c51f0a4e1f6c40d886d06e614fc337871c9e4f16243174f25893612b2791c82510453c8672181149e3f03d477e4f1d8a660d84038c6510e7501be037800b00e121662d5858910b13c6e25b853c8caf195432b85729e331c0c190871a9df314ac29e881b10f61e0443c8ef89df720943f048059df6201278bc81b1e2b21ec43c4f138a561b7c19a87269e23206c7174f0f8a561b7c19e87269e1b07ec2b94f0b89ce14f2784c7271e0f21e4782c87b0fb60dc2781c3bd08053c0672b871a9dff21c44374efd8a5a0cbc092812a9df721c443e4ef9825612fc3934ef786ae1cda77ac71b0a7a395e72b886e9de720943c34ef1904620944324eef86e23bb63c08eeb90f61f6a774c6fd0e35059e01581669dcf13bc2574ee5874612ba771c2e509d6045a3cbc0590b6f1e5c434875e8b6b16dc2da84d89dc31c34373873680a3056c2db80508efb2194412877c9dbf16242f04edd8b16178276dc1ff0c5d3b662b086c682d305440b44ec18bfa01fc760417d854616940be4ed78b2218d276ac5f91d993b4e34685890b62071c2f045438be63b42262c4c5098e150a3eac84b0fa93b4603a81f282fb05440ca817c8d6b057c35a82968fdf20643f74ecf9d361e2a0b5c15102d53b3621285189d9716443634ec9884614621e0c3c100393b1e1c584a5073d05960a881649d8b0cbc1968aa49d431e34750826c9d8705442c281649d8308840fe4ebf89de136242cc6750bc50146028818e8eb71d6c42c4ebd8f6620d642d88349d770d1418a4eb98b1e3a0a75bc7a70ea6399a3a8c75100113ad62ca862e8ee71dcc42d87d29d670d9417b4eb18cce171a757c85b107d3ab60ff8e8290ab215443588329d573a4413843b5871e10ac1da47b98716160c25283a08eff21a43dc475d822e1d743bf48578d8603bc3ac88568f7b1ef442d87a682eb05642c781749d531bbc57c4ea782b205d2752c38f07693a8e41e8ea190d61ec274fc59902e305640b84e9d82b200cc0ba48438eb6210a74dc8690f2d3a660ac80370b3605d23cdc5ab0bc11d4e3a9879a905f154c3ad882e9d2f17c40f84e958c5a3a4e2fc85fb0a313a463cb88690f5d3a3e08582ce9d1b1ebc137417782b216643588177001e0a5a745c6b10d8d3a263cc87a590d61e923dfc1bb044605be0ac803302dd1d563aa87be9d0f05640bb4e8382b23a0a742c1590b323a0e01981768f931ee443487c89d030e3c01b859b076139fe1c780370b360eca3bbc15302f91d663ac87769cfb05642c781708f4721a43d147bb8f3221ac3dd4e7b89920b3a73cc4ef096139de42d87ea9ceb00cc0e78e7382b205ba738c159006e166c0b94e6f907e1e3e42d878e9cdb1604013816a9cd7181c04381fc9cd3187c31bc7a310d220ea319c6330aae18da733c155007e05fa732c87b0f01398e7328e6308be11445034e659cc627cc22a89ec94630b8c16c82e51461398e4fd89ff08b227aa730c03b0b4605fa72fc0870a31397635887f98b161b122a2c86110c61f7a2a1c52f0a8a150c39a8517088917a642887f88bcf17a42aa85e69c9f14c47274e5b8bfe196a202c7110e1e15ca1ffc405098a0ffa300c1590b3605da2ffc6010bfe146272cc81d0b9f21c440245cd8b9e152c2e64e5790e2207272ac53309b21cb428c44bb897e12ec3934e538a620ef4206846b088d39460fb827304b5393e1de844a9c9b0ef42978471088d392e38687389c9310342164e478a661b9c386873d04960c62722c70d0d6a0a62721c78110f61de2720c52d024a1c1c0968e3f8e4e38f63c38825110138ee2ce85f30c8138e608181329c6f23dc47a85729c6b13ac16f86f49c670ccc7154e318cca19846f84e2f8a4e136c28d853c9c5b29545bd82d716b538ae07e812a9c53139c29c4e2781021462712c15102cd) (q (ReplayFast.packedGroup 6 0x1a9281cc6e7205540de7a8881aa06b01247c75033852e006400780a0a06300c4752502f87261462816c5c9106a1f4a815c6510e7540a61a390278ca2392a812ce6d20473bc4717502184fe407e1a28388a03b146c29d501b8c9e111280cc34d0cb21cea80bc4d7026540560c28e47058e0a4c00e50138f8e1f14779901190fe38aa2edc12506761c1c77c45d58baa176c2b9500f830e078a806c5f70ae5402e3868316a0130b9c2e186f88a17142c20f500783f60c627fecffd1659401613d8388a0070d2c79687369faf04947eb4ed5881e3b542164d8f8352363a800c61116613ffe0b58da58fe21e52670cda5094a33827fec145132d3fee2c983b09e6303f47984ff98142002c05b4ff78e06203a7fac80b10fd3fce3c488669fe33c8c29e4fef8d5e1b1a7f6c8290de93fae386873c9fd30ef42224fe790ea3c8c29f4fe5806a0eba7f1c597076502ce09980b101660072724c46f1c913f861a9873c908b194c4224fdf8b363a927eec339024a3e5a7edc5f70c613f66269844c9faf0cec7c24fd5806a0ec27e9c65308893f4603e80a09f9f11cc7d74fcd883e142438b4fcb82121b9c1af82ca9f9300c40344f4f9e9e12b2798c1251e613f1e02280689f8b21fc07c880a9f8714243924fc18a1a1c9a7dfc1f906313ef671380a09ea3399478a8e2b9ea238aa7ddc4ed0a91191e208864708893ee62f685770b92187c41588329f6f1bf436a87249f470cf47d18f0e9f6b00b4050801500d13ece36a87269f631adc25644438bfe110c20a4f7b85be3dea7d7c3bd088d3eb61cb8f9e9f5703e416f81169f531b547a64fa78b2218ba7d2c40f0a3121ae085886a9f472204779812e9f431bf438b4f9f8a361afc7178e599cb2129a7bacf170a79040e081801c9e831b5437e87269e6f139c2a046cf8b2e0ec2364c6cf0ab21b22798c707067238fa750cea11c493cbe2be8e249e37146c35f853b1cb212a2768c10301cd3a5e2c683b09d1f06141674e4783123a3a1efc3df0de11fde41487f71c8e0e543b8c6b709651d463a887709cdb1afc71a4e619de215021efc4bd07bd391e2e086f88fef1fdc41485c107be12f437b4e41880e10ca43dc185058d21c602584d890d7041400e48698a523cda431c5271e6121862938f1a8c0300cc300485b869e391a429c33b1c8121362398f2e9097098c7ba48458a623d020b3c58702cd20f60a98ed090730694730482d82aa3a5a412c1511cd904b6296812c82f7054c0bd45418a4e1502147c157051d0a460ab829082ff054c0bf418382a6060a0f9c15503e507be0aa81ee83e305540f841f582aa07d21cec38b07390e7e1c5839e87430e2c1d044358a5210d2254c4950951129e24a84a68a7f149c29f47278a561c9a094c52d025104be296812e8e5314ac39447258a561c9221dc529087510e62948438886714a421944378a5210da0b1c15102c5204641288108ec7216c3b1481390d6204a3f4c86b0fd11e36435878c905721ac41e480b90c6202a414c86310c11aae43886aa901b21c440647fb90e21fea3d6c8710f59203e43d880e8f9b21ec3e647d98fb2213240cc7d910711fc63ec87f0877720641dd48039032200a3b7c8190edd1d9640c87648faf212c3eb47cb90961f2a3bac84b0ee9154e43485528ea321a43a8481790d221123b4c8690ed11aae42986aa8aa720a42a94815905a154a409c82b0aa5143e40a850e9023205c287480f9022143a406c8130a1d130640784c09017203426047f3901613021ddc7f307753e7636a8f6b8e0e04947b54f9b8b4606060a981808a73149c29c4f998b161b1a7cbc0fd025714b4095453b8a4e14ea1d1c4ef07451cae295872a9c6b1b6471a4e338a5a38ca773c49b1dcd1ee601487b88a8705542a14e4b8a66392a722c15f1c890eb61c783ac87670e3c1d940e78942039a0b9c15902e5063e0ad818e8a9314bc2a444b3893612ca257c49b095d10561c98414875f0e3c1d743b1871e0ec2223c531088d07f60ae81fc889314c422444458a621112225c53108951136298844c8e7b14cc39e47358a661cd239cc5330e710a660af82988537057c14d429782be0a5a39bc5330e6d1cee299873a9f2b0d447b44ec182ba3b02735c15d1cd538e629a8e389f2704241ad81338a6a04ca038c533065601c27c8c3bf09b13cde094850b086938a62738527022e3cdc714475d89ce38bc3ae88269ea73d4c37a4f8f805a019a7c6c58b0d8a3e2e2b085e09e7b14c41de84d89def14cc77b4eaf87d213623f5ceaf0fd53c2e2978f3c9047163c2f147818a661c3477b477b8a4e3c2c411881f104a218c432877b0b8b13ac17380550b8a1e0229ec5270a793e2616e86d90de91df627582e700aa171408b877d0ded11b6236842c9f0f217c3784f858a5a03d4095436f8a8a0dba7c1ceeb06e93e063ed83728fef218c3fb4f7f85e6373a3c0c781022d3d6e29587071eb521e643d852b10f21c9a7b8c5330ca23dc27becef10ded3be677c84b7096a38fa258c535077a11d42584f7b8db21bda7b8c3610e713d662968f588f0312fc37b47578f0221ec42e86f685930cdc36a82e30a5a03d42758f710591002600488190ead3cee2968f3a9ef303d408a4e2b8a5a0cf47154f5d8a663d727bbc1b9196d3cbe1de8f2e8ffb21ec3fe4f7584d2267a1d1c49b07453b9624d8ee490a3) (ReplayFast.packedGroup 6 0x42e603e80b6a16f00fc2d1817ea03b136c80e476380b21d8c3d950b582fe42ce2e490b190321e82857c045016d42b64c48453130d42ae10090a980463892853c3ed1d0142962f9826f209e07ca851c03f0b4642861378e9102fd427e2a5854f0c3d427602c909b8fe21d9a21ac3b908ae10d27cac0b51f29192e2fb862c8787192c1e18444a13310342378629075610b284bc3f10b1a00c41d94f4f89c63d3a84ac4e30a810ec6018858d07e20ec26d0c03d071136461e98c0299f733ec6b98d270402365a67dcd910406083467d4d919a1a081c6b04d2f8cea3b7a691c9430b822482683cd071b2234bc1088d229b2308341078dde9a0f341c6d082131b21424616e8f7c85f300f417c508b80e20be282dd05b0ded3df627285c31efa14f2832c1d11ce51bae2ca81708b5b16b4375505f87f607841fe504d8bba41327a3c51d0a7539862ae856f0d8d19562ad856d0d8d01c603881390b7b05144b342f189120a1635384410d3d01c60a486d70b7a417c0389057028a26e2038c07105e20a1452981490dae3d1c28f85bd20be1b641c284e5007a0b4c29e8e611036207c5248e6510523f7437b8a450b760d1c7ee8a450e1a1cdc2698e4b09de22bc45689550caa018c79583a708010a161c2803d0946052436b85270b7a139482f86d901fa0b4c7a3851f0a7a207c79a8117103639943e190551d961d4419580711fba38ac26384ef0e6e1c345b48e6116c101c60a486d71e8e147c2de905f070a139401e82d3050a419429d807105a616f40a486d71e8e139482f851f05e20e1414290650a76206c7328fdd20522912832c44f0db2139429e881f10521bdc2dd86510d4901c636c80fd10361f0c82a881f1e6a39942728527094638ac7658117098e01c43a84f4782921b5c2de905f05e2295c82b8bb3070a139401e82d320ca2eac845853d1e8e025c4db508b91f223ec40d8e651fba2db41a386e4a0cb1b642728e61170e13bc4678f470a7a38ac40f505781fa1b64272833d20ae40de81b853c8ea300847c2812f0a0e048c0908039101603bc1c68750a0bf0bb407047f788c615043fb881e9e8f147c28e8b929c5720a47154e6189ca118c7308f46a0ab054c0ab82b0a00341543099000a0ab2e4c7d8c61516753d56832881c895314742544f4f8a3e14ea77bc15f02ba0c5446b4ee58cb2392a765c4eb022938ae7d88e349c531ac476547398e721b1a53ec6d909d63f743c288291e9d23a625687398b2e12ba372c6510e761ce426386e5095e12b42cb8f2c91cb123c467848c91a7135409948cf89de3b9240ac4ef08051fb601a84ae8ebb3cac39d47018066417a01ec149007a1b5e0a289b08d7b1c0c38d403d807a16f60a289b48953025c5c844099e5a0eee39b8f550e710ede203841e83cf11cc32786a4807b29f401e82ed07762d7407c82d309ce38bc40f84a90db220a47a38b871ef616ec2938495103620241db8f150f8639943ae80530812079c281c1391571079e53e82ed16ba03e41698fdd1c562db45d9870d068e402c13d9055051a0ac40bc860103cd10261768b5d0802131c09c8ab91fba38ac5b68bb30e1a0e1477b43bb807a29f417686bf211603860a289a2807b29f42738b9d0a3e14f453e84e7095223944748b9d05da2d5436c80f910362074169881f10523d1c71a86b90d7a3dec2de8f35022e045401e8b8b012e26ba01ec0210ff6147c293861108c200f420e839f0fce1fb42a987750e0203bc24c80e1101900f628184070812202440a803d07751b4e273853c895312a45cd8b9d0a3e29f4273853d10363c5473282ed16aa0dec1c2813915623cfc7ee8b9f204e2d92307c45d0a3e139c2938e29022a00841e883db1012140c24c841d0c1e20543ac80ee895329f427382ed05a6064428d8e2f103a207c2e78eff1052424435f8e6d0dea129c25486f9119e234c25f86d30dae03ac84a83d307b638a284ac57b0b9220c441985530fd21c041ce860f0e2d4246717881f1052206c78a8e65092a29f4273852705da0b4c5ae8bab0db203e47bd8809212a4244263813915723f747158b6d1766424e38683470e821cda848c3b70b76146c8488b87079e424a84acbab0a3642545c38487136d4256227909387a238a2848c40300a61d72847c1692047172440c879494fb052417882ed05a629545288a4f1486295c53e86d90d7e408c37a508d8a2e10b2845d0231c694226767817ea0e3018c83850878dbe3d32842c6df055d420e6d2839ca103172402c907f8eca20da83ec441091941ee0fb8314820f145c39c4103820e040a83cc6110e061c727cbc4150a31204640888749e4303f47908f96a0ef07f412590758e161cf2839c6190e3941c62ee848707fd41be100820f041a35d2836c20704123662835c5991d0d29f627284df09d629f2834c3f307ca1362833c5af0b5a1362832c7fb083d418e0aa820102cd4186103820d1ad1417e2ca82291d0d271e36a86d9138d41765cf833d16a93d4e37e8f530e4d416e778853aa0b301d40f750578a0213fc71f5055868a414e0fb8318a0a32d6c35f8b5c9e731b7c79c887ea09f1e943d8504d877a11cc201504b866603f44318370a0930ea47735031a0620fea823c8430c3d411635f86f4a00b0bb480250439dfe1e0a820c083003940fe05a844c9d6b17f475a503d8d26152281dc4770ca6))) (q (ReplayFast.packedGroup 6 0x207477f881b1cca147430b45618dc615bc2b08741200528261a18294901f268c5048a571b0229144078a4e9b032d5452c805f149d28264d189b72266206c73283c71b023ba435f8b651fae43fc504832b1f413ba6899881d1dfe206c732851d0696282430bcfd70c2d2826504880f16dd360673d82ff2266207477f83c70a3a3ba430bc6fd0c2e3602774cb55137139ee35f89ae9b03207477f84e50a3a1bf438b861920592d563a08f5c8ee71afc5aa46178c2e1c5a182c7030609189e31385728737131c73d405f8a3a139429e881d1dfe1dcc1cd8fad00bd35be35f8e58873335bc6c04305864641ca02fc51d09ca14f440e8eff10363c5429386bf1f3e3d0437e8ee90732017c182902d903e20a440e8eff10363c5436a86fd1dd21bd43788725064e0b9c2ce902c86970d2c7d0c741207110462eb86a3082218d23b9c6bf0c323e821cdc6bf073511ce239911a87371bf4272851d0a4e14f47cf880f1dea20741cd85cf1dfe017c7b0871702421864193877301d92de689f8b78a29f07148a0c04900d5017e77f85cf0a4a137c35f84a72282017a72cc45d072e396429d514d8b321b1a8a5c315056e095a8a4c6590e7a145c224844d077a124283ac5910c9641d431651458a3217fc8a24e5f8a661c3472f8318a28f186427f51458cb210528a1c3231bbd203e29284e50a7a12547cf86bf103a3bfc40d852d0a4a0494381880f2283106438b513f828a26ca741c21d1d0544f601a9118852b3fbc3638295062d44ee74084b2a27311744f944f189e212b289bd05716b144d688c8033005a07aa899c51d0da51c6626384c90e313dae07a8f6aa2630c847764f6f9ede13fa7acc4f308e23c0a4a9c26912a53c86134826715d53c3e7328f1522613bbe19b8eef0a1a3c2243cc0f9022a3c843bc850d1e2a3c3a3edc6d5066e0dd47ac87db0a1a21e2898c337225f3ecc2868f84a25b367c2a38d94a2570c8418f8b3aa25337f42a38dea9c870cbc07a90ff1c863b8a893cddb0a8e374a6e1c5d30bb23cb26bec65106ba09726b1cd0f20da358a6b5c3570e1a414a5bacb7d0d7e2dd2183cd6b1afa370c1838dde9ad7449c6ba83011ad5449e18483031b7d35be6b786ef1b0544960fe85571d0d3e5e1c8849d09b1024e00c84a11f2d022e04580930039448e11c82350e79448676584f10d9e12b288fc22f045a0b3a6c9c0ff01cd34266c98d090426368a88ec33706622a9a406c40307fa16347524781808a00b403546f986ae1e047b18fea8de7118422a8a0480bf1254290880c80bb0174000805e896b1bcc25a86f8a237194c7f44e8f824a3fda177c35d0dce04041778e8e93770cbc19989baa23307e40fb80a09f5f02bc23a8faea22f02bc32c844aa147067c85150918db2424283cc52520f141de04190769f5b138c7d6500989d640227d1c0fd1f4543d606d90f48f37162c3cd50ab835242aa836c20120d93e7e26d8f9e9ef713ac7bd4fab89d63eaa832c6fd1e2531560e28c549a5f16ac6974f55805e4192426c5331099059e0a88166895f13b42574ef98e0e0cc47d94ebf8dfa0cdc77c47d1861a1f443e78ef310fa3d5225cc49b1d7d110e732852d0e063bf409284b9101d021628c80850885441e1c7856d0ab6441a88ac407086923ae1909078919323ac35f88fa918f231c30886191191231e4968613118d444e1a3900aa223177c6918e1a88db0e3c1c9846ca21f13b4792447987260e4423c80af088d44361c783910ac6156c279848507f60ff403185e0a2171afc70f5109871e15b42ad84f1220f1b1c792501b8e261462706ce0b1b4e198c7064e378ab615b42b485631c6d05ce0e881729a47348c49f4061890e01827aac1251e370cec39384bf897e04aa640c6e719013b2e27884ae991b147422984071eaa4072030c38f0722018427b83fc990f0e4c1c8901a9907074c73e4c8182021362635c109059d318e31783230c2635d249ec90f072e2442494c93312520e5c49e471f85ca3b2a38cc185069e0b3a27fc71909fe1c7a61ec4e51e3529f616f8a7c986f13fc2868f3a986730dc61e8c6b041a30ca61ec203187930de6408c37040e318a005c00b189300540504c39987231241068213190d312661b821118910ed601a8593076931066208c8d041a320a324c64d0c9215ca850c185059931f663e8207193d32be6578c9f0426314281ac15f02ba0c6a645c6090ae5316e01f90a09073054c41c4c55819a40d2622c04900cd30f61008c3c9873325c640820f187930be61c8c2f188a065462d4c2f834606bc6174c3998aa322c0cc8c38a20b072c3505103a1ee05a2880cecf02f543fe0928f84a1fb163c0ec802f02e543860e690e0a1f7190440b8830a1f30cc456050f78eca1e4a87ac1df0d320a2a879c68d051543c62d88edea1df16cc0c74edf8d123b7a876c3f700d543ae2d8818ea1d30124022825893b70cbc4ed50e78f4e1694872c03f0ea6060a871c78b0f46150a870c5b10092063a86fc5f103e518de31b8542a1bb17b430f50db886238ea798c6df1e61436676790c4961f0cec58750d7807642f286ac2a30eed434e3d8826ea1a301d40f950cf80760602866c3dd0b91432e2f981f2a193199c863c59d0b91431601f90bca18700fc0bd46ab8d561fca583c337160d430601f817ea17f1d4c0bf50bd8b4a05fa85dc0752149) (q (ReplayFast.packedGroup 6 0x1a7a1efc45f07bd455e52b8f1f16d9455616c911b85ca290a849cb6d1fba41425cfc413173d412e27282d920953fb6197833316a1129e1cb84a68a430c844d243df8a420e5c2e083de83f33fb40a181f8a0e7389c20a44a789be14842534e5f9cbe1462826c06520993e463748f90a073087436343538dce0d4c7f54fed9fda26c21d6c59307590f7e27483de9fdb04fc0fc4f6f97321afc5d24de5872e379242fc3370daa3bbc1b884b71fda1f7a393c525064a41ca36bc5251e3107e636b81f90e4d201e27984710a9117a6373835d22350f7e25388070b9e17a442f83de9e83170c25a4e5f8e1a397c18c8dd18c0e10524d0c4050a31104e19b8f4083f304540a38954822b424c81c811503f2455482a814705ca105c20982f71ad60d5c4d086331ba20ccc4d14413a2aa051c20b8d6b08260b944cb89b704ce39ec7b75155a0aa454a893c5c11ef507e608a9039212645540fc82f71ad6197417284170c662684893845f194b051c4d449a1882e40020fcd1550cba424c08a870d0a5e105c37383530e7a0c6430181471ad619640fc86331342122c7318415194a14624d0c6110c2a26828aad093022a45448a9c1471365454639f902786ae409a8a3c4ed0959412627983bd08e20ff27b7c3250c323dbc1bb43c187220f022dec71f0b790f461e8880a822b045481c4891864a451a08ac147136e26e444881149f9b1fec77f8fcc8fdb0b7c5a944138e1a14bc24d85190726412481a84f30dce0d4c209873d1cbe0c6430184148d9f13b43f686cea29b1adc73c8b74a0631b547774f5988e20ef427990311eb144ae0ee82fca12740e48498b6d05ca3bb48958095136d44ee373835d0e7944be373835d20553e8617284eb0daa0cdc7d04b3f8c322cfa88dc73f2055424e81c814720e30b9489889a4898b1cfc3278477098a1522209c6e70a5e3cf41de847110d6152420985190e5e111282ac73f1e0940e60a389a6a05b0804696501b8dfa1c0c5e750038db20b6437a48ed8b12177a182c52506091c7e17288291e6a1f147bd8e350e3e3b8c15782b30d52038c4764f638eca0162476c2910f7620e2437c6bf0e3521363ee850d10dd1d46044809110d51cde39b8f630e791c9e5288727109a1b5c17b900316ae1d4436b8b7706662e946b58357166a0c946e2475191da1b5c5bb8ba7022a2e92393c72714a10026004879e8e4f400c36b8b7711da2e9408a8ee1174d045617280f509d614b436a83370dfa1c9c80d887f110221743bc8ef30dea3b8c08a86bf0ea140a61a7825ca037399478a912ea0231adc73c50038dae400a082c6e70ca2061439e870902093b662aa8ed8a0072ddc5d28a5116ce3fce17291308b6b16d40c74fdf8ab6158c2f04fd78ada15a41c9901a9f83156c2b185de973f1afc5cf45658aba15942f0417183a205c210dc21b0c653eb61118f54806f00dc7ef450f9016143a7d0c6f510ba399478a8fc11f093e261fb85e68e27155c2ac87129ef312cc73c88571fa91b3e27684ad0d9e12ba7a3c20d1a7d3ba62fe81fc9d4b38d474bcff31fb935be6b785930a321c443164e8f87d63a5a736c6711c35360638683189adf164c2fd862c9813402c72f815f00393016022806697a3155c2b386c482e316641118170909b21345284105858e0b3c082829896cb062c1674b618cb212325aac2190d8d29362cb80351d491b5e0a486d694931c0c37e8be8948b1b9c39d4a099fba29724adc2270c6522562998e6b00fe146438581fc90f31ac48a648578b22164c259484d85be2d5a407c52d1d1d1dee26f84e918091ce62298f468e33165474346e5867a21e2363c07f0141183e2cc8ea68b7f39e489d45bd8f0a40422b7cd7b1ad208346804527869a378224cc1f704b5125e7aa8d2c80bf017c36b44118daa3daa0f3c1f704ad038639c84ac80bf16f402f8b79092e05140f384e50a3a185c29d881b14ae3c5479f8a59115e22b407087410821079e4aa8a57012a121c14484e5082e12642938f4708a615bc42e8f151e7e29340f38a588adf1b6437a8f890de20b4c51785bb20e2018c30081ea8a4f121c14486d91036207c78a88291e7e1bd47c486f105a628bc2dd8a5900c61d040f587010d4d126635b86bf1cf2293a24bc6c7028a139416f9133103e3cd47bc8fab004220a471a8f7b0af21b6407e881b1cca147481b85270ade16fc1e88809092a125c24c88568b7f30247ee874120522f422b7d133103e20a471a8f7b0af20b7c36c80fd10361f0c82a8e651fba3cd440e87fb0a3a139481b8e6d0d7215bc71584c70dca16fc44a860e8dcb2d848498b888d8f44cc40f88291c6a1adc73c814509ca0b7c899881f0db203f440d87c320aa399428e9037136e15be27282df1e6a3de47d58fdd105203f436c85271cda2d943a88b9f065615ba30bc45d12b510461a686e483cf1d04327884d0822079a2b7c741204d017e02f85bc8ac308ac050405f80be0e9e0a2895481c3139428e8a4f1ade292202fc14516f203841d3805f069626dc07a8561134a3e744dc456196aa0d0c899881b1e2a147420b89a90ef626e436a86fd0e4a18e44bf827f030a0bb412b87190fda446202fc9b70696158402f89ae8ac32e7c7d68b88874f16f40a2851d1346203c73c8ee7071e0e9c504856f0d8e158452c85db148915be4db86b7078e1b1c2b089b92266) (ReplayFast.packedGroup 6 0x1034224432985b2139407e833310c60dd482587e50db209a413383290a7a150428086710eae38ca194c6d901fa206c40f8e650f8620a47ee812f05661bdc194803f0b4642fc3e9426389ca219416c83330f8e1aa407e886306ea1f9436c852d04c614f471785410a0213ec719878510521f1440586f705660f3c2bc85a1033e1b0a131c2d906660dd436c80fd1036207c73287c310523f74719812f22ba0acc37b8121007e098c2d187ba94871c0c28f91671cae1c724d0c77316b919ce381861322fd173e02f85cf0ce604fc52b8a470fca290a339c05f09ca14dc093814d0ce62df45ae82d920ae0ccc43287c70d6e0a345d984f1212519ce33988698fca268a3becb531fba2d7a339c05f134d195624d8ec91d95173e02f8537024e043c1a6c09702990bb63f28b508253063412b405f828a05044aa814102520514176853706ca049c32e805f13550bb61768145069a3d221dcc5dd07f50e9e1c7865509650d360a2814102520bb4723834301ea3e7436a853706ca049c32e805f09ca14b47be91670dfa0e9c40d8e650ffa3c543928639135e3bdc44b827f069a26b446789a90efa0ee422b897f10d2028c81443a789ca459c40f8829103a173c40d86bf0de21bd41738672869b126c298840d08de0f0c4d042f98a623d9a176c14513720bb4094874102820d3413f902b098e1b841c480e105f10bb61a5812982820bb452982ed02520e9c89b8bac874f14dc0a08365024e0bb402f8129028a0e9c3a28bad0daa13948b3881f105227fc802898f05ce1bd435b86bf22e50e9e176814514290bb61768141074d0bb609481450a6e3df43a28f610a3e26e436a900505da25fa7b0c9b91e93415c4d14e4781ea3e744d247f789ca1fda604c6b7096610ac2138def0e2a38524e0c4210a31213e84e839c9043063412e46738a3e139424a8f611f3e2024014857b0b420f2c1dbc5c9073a0ac63f48832825305140a089551efa04a40a0814506ca14dc093867310420edc0a28f7d0ce613948b3881f1052213c0a281291efa19cc2729167103e3cd4414881b0f86147c1a3900b051a1afc15889a30db20b7c7158f4909de26a2410c9b309ca459c40f8829068e402c1468821109f38d44d1482189ca459c40f8f351052206c3e1851f0d6e1afc15883a31352449c4d142b193820ac4848803d13150ac607a89c10db20b7c84882b11ef63eac4c581790b76014c13d81e88ce713947be9167103e04a41a38141028a0d9429b81271eba0e1460483b709ca0d1c8b3881f1812208442786731f9a26aa339c70d1fc218e435b86bf135e26ac23086110ce6170473c89a8981320a460489b320121c34373889712fe40d404e808f2029302680582930dce1adc35f89af112e45cc24d8e47013a3022094c141028a25540948f7d828a26da176c2e71ef904a60a0814506ca14dc09382ed02520ede02f89fe82530bb42729167103639940a289a51fba268c27291671036399407a8125025243fc195881d0ff6051437380a30a3e14dc4d58461076e45244d64fcd86ca14dc7e642eda27e13948b391a1103639947ee8145134646840a291a30d6e1afc17686bf0d6e13948b3881f22e73cd4414897f135e17141d189a885db0bb48b984c9095a26ba8d1c4e522ce147c40e8eff0e061c5c3098145013e265a8d0c14513490ede30883b6a33f10342358fe8a0ef41dc12b5005869240128cec6591489268684c89a09e8b15cc2028f44a3370a4c073519982f218e412c4fbf9f7e00728cbc18503c5465630a8b72a327291c1738af0a323008c2c08168a05306148144a5d85b20b9452e4fe18dce3f827f8d13303f13c3e13383729dc721841b94b1b8fb21e82583c32f160d1f860fc8b1a89330d3c24c45059fe21f821e8c2e501ea13a429686d51e1e0cdc71f885d0ef23e1428286f71dc60f443c2518f85c60b94517518d82be056c1684bd3865e0cdc5e9518b8d6e451a8c4c5dd0e99461e0ce90d6a30b057c0ae8314908b02bc42251838b1a17828c0d0430e39157e2af862e9f9b147c272812700be1844230853b1f9a20728bfc3230e3945f65af830522f702545964f3b8a3e3cea8bccbc51f3a2fc28bbc0450039411626f904487bf1afc1ef4fe59d1207d242ac4271fc91b0e36188550b9135f60c28d7ca2eb1afc78c47e58bde13948b388270fc6207c414881b0f86399436c82d9066603f43e388651c660acc37b8375025e1ae4090803f0b46067c3ddc2910f7605fa2f7c7e50bdd1cde373835d0e6d3c861d584b28bdf13948b388270fc6207477f881b0f9a399428f8125065e0c842f747bd8e1a458a2f7c7031e32110c77e830f025a0dcc186871d0d7217bc07d8075051e08143de484b90963c844c747878b0e05aa095c7870255255e32b913a92a7254c4ab9173830a1b9c1ae82cea2d3139419b86d501ea3c3c61b881b22d238fa8b8c4e522cd45be2918f18a1272e74717881b1cca424c8b6c357201545ae1728eec8fcb0b643f247c78db203f43e346098ae6189420781fb0c111f1e15787c71e463bcc8b54865a00621744328e651e4645ae71991698a0214f28b3c51f0a7945963ec8794a2c7194489d51618fbe20a425a486783ba179a428c85110cd1ef63de81f2a2bf1c9c04a8b2aa2bb1b6416c833301fa0acc37b8375214604ba8adc5250e3a142420e51598ca6)))) (q (q (ReplayFast.packedGroup 6 0x35f60c28d7d0ca241da86ac321175d42fe5bd8b7303f22aa2425c84b165a260c13289e2a13b17fc55c507392da41b60fc89de9c4f232447b4df38a661cbc71384150a3124f649e890c990314cc640455fa0e614622aac5550abd37b65e88fa69abb26d46ae89ae96eb2dd45bd4de982b6057412c45ff8d7e2ac221ec5330e5e451220ac5ff087a10526aec6bf136d34166828e311bd2197c6f54d059bda37cc3358df899ef33dc837906d1ab933de6828d29040a33da84dcdcf1a5a06546a950939c021bbc6fb4fc3835a068467747c9839643aa175c2eb0f923f0a720c0210af20f6c252839f0562172a392c023219e3b3c71244bd8ffa3c5472084bd0e4914e636a85389e9b139c7a6509188c214fa3f6c7ed10e91f46383812506761f427d4c4e51f513e967d285729e0f1c1c7834f7b839a01aa282c51f09ce14147bd505b9fba1c0c1908e651e513dd62728f751df13d9e1ad8f669e0f0b5c783504b8daa0b9478450379bfa34b41048d7a9d6f405c39e4e4985ca3d6a645c23f0265191e2378e490c8e0f0c314857293df0d140fe48579d6e20f2256c857096612b421584ef1fa9262e24e849f0a261454645495f92be262c02a89eea05f16341d950158be24342804c41b07aa0e7276dc5891db51196330843108c9013e26482bd009d3a762c78e9c80a30fe4757404f80a2063c02784d89ef30fc47bc5005a1b205a2412c209104900562d2819318b5003600a800d00d50de600a800d00cd0bd633190dc85770aec0f0837905e93fc633090dc9fd70afc8704fe1980a011409a80b69fb304741fc806e9f9b0fcc2f34fc38d520a3a7d5c585004e05a27afc0251ebe01623d4c0750a86029c3b787a89f3f15f40b44f9d832a05a27c2c7a10f563df60bf800503e53dee16b8b889ef316342f24f67821202d40994f61999e0f6c6f34a9d8036004c05049f38ce20f744f94a9b8e1a1d1254bca9d1536184454b4f5fa1ee059a7a4c4e520b53d0674c8ea70b1e1002744c57b07b6017484d839c8de307bc74487768a7313942e085391de21bc2791c5770b460f7433585c89e4315ec41c8f1b873a3c5e3f487989e1f076c779c11b00cd3b862c3878d02d13b2e38685331cbd3afe0cd90d48c0b18140fe4e478a6a1f4a644c821191138fe6ce8f171df136762728540886f1ff478a8436990f1afc7d046f589d60b9437a4bf5805e05d25f7c36522aa38b2159c6df05651b3624d849f0d9910e684582f6886f10e421b84bd1f852f7e40d8f151df2207c36a80f9066a1c7a5d6c3db07392e7e10f871897130cb47af412d866e3c54732812c96ff2dfc19d832f17e92dfe5e3833717bd2dc65e7863d17912db628f86728ef713943bd478181721e023cdc67d0f352d8e28f8ebe91d714944754b5f805a01a25aec12916d52cf67ec873a94d3049478a8e650e0e3c6a3bec0fd0ef9296622d89ac93a31964395434d869a04a4286c13f136904be0948bae825b04b4097850d09751cae1ab8fea897f399478a87290e56143425f486990d20e041c28d1490d334841c38d0290cb41ac7908e8690c71bf438e48218942127c14b4773864a3c3a1a6c1270a6e1dcc1b2834c8fdb3c8c8b347e59ca608fc8cf46d39e463bcc36985011f091e160948b7a8efb1b7c71f47738d8604a40a28b7a8bdf2ebc52a85ef16b51b0e09489b48cab139c8b345ef8a3e139c81b45cf8fda291a296c51b1715104e1728a4a872b0d3c4108f0c86530b9452c42ed8bae1b0a131c033207104a609484e50f0a04fc19482ed04c60e5453c8a690a3a173c29e4395972614b47f842638f0a0bb409f8a570652098c176805f0a6e0e54386873716b90e56194916917660bb619487850252017c1ca84e522ce17bc20984e522ce207477f85ef0a6e0bb439b86fb22be2d8a176c5ef05d9104e40d8f1508262dba1cac4e522ce207c41483290fca1e1409f812900be14dc1ca870d0df21cdc26386d10dc2446c37a80e10ee50e56272916710363c542098b95012a13948b3881b1e2a104c40e8eff072a2e7c32a439589ca459c40e8eff0ff6025432a86b7096639e459e839517120c9430c845d22b519564488b3c8653017c5be805f0252139432a881d1dfe1e1409f881b1cca207c41483290efa45f45b9477d8a6e3b8428f84e50caa207477f8b7310c62dd43be917a90c714dc3a4851f09ca195440e8eff01a6025459686190efa1adc8a68f7916e2117470a477d8c321c5c37e8b7e8653139429b8a470efa1fb419486f9098e1b4437080e116ea1bd2194c86316a5098e19482628f0b017c4db8785134e14dc2f788690dce1be44d247858f0a269a431d05716fd1b0e2e885728cab459c29e851d17dd173e17f852d903639948ab4129812e1b0c09485ef136d04a62e7852d00be04a429b874f1eba2692094c1270a6e017c0a685cf0a5a14dc39b85170a2a0404373835d231a194489786f90a66049c04f808f0caa22544e88863072a219434786910252096c00b8c87016d21962168e490d36095c12d818b016d218e7cf8b6c82531944897835d0c521a4409447d3893a40ba094c1291e591f1e28f871c8f770b8c7a047858f0a26e2296c6c30a5a04fc3c2813f13711e1627286d5066e3d344db47579bf635e41028d9c8cab13c476583ab1fde1952361c05f0a5a04fc4d3452d80be14dc093834c89f7) (q (ReplayFast.packedGroup 6 0x1ab63568f9888f311e402f48bb805e46fa45bc22319051bae11486ea810f021c6e8446d88da017a1cacde9072904161ae810491630d3c8a548afa31e464a455c02b07412266092851f06423b8a0c6c18d059d225e8118162911f044c02d48878b0e420c0b3485f800a000c8808e24902b00d41da842b102a3fea408c5811c491ff66708dba8fef33240cb8d208fa7114c50346178c2e25823bdc58121511dc61368e910eed1cb62ac8f8a88fb0d8432c80b5020e234c3968eb680c311f44a2405f80c21dc471b814900be23c2030c7d300c2244c0a3889c80c31f4c47887d30ee238dc0fc8143028e1dc403091c70e1a38dc8e687f70ee238dc454888705ca223c3bd88ab064a217a3fbc8c9013e24cc7d088b08fa738dc09487708ef726bc35f88a88ee322dc09b88968a5314a448f4739836a06bc658449984f21262030c06111b11c6e38685330fa51bee2528ce480c3018471b447d8d7e24d2030c061025211f2030c06111e119ce49b86bf129114a635f892680c3052403044fd9aee35941068cfe89f335c46af820d19f111f645b813900c1026604f862e80c313e40308e370132237423e84fd117a04dc45144fda21a04ec445447d871e0e440fc84fd09e64434450847d02860ff4721888689fb228c04b892a89f313f427c88a889fb38dc0948137116d13e671b88dd013204a41908703071e3bd435b86bf090622ec09b89ae80c3238c46e80991c6e018427c838f11521c0c1908ef50d6e1afc24189ae89f3025c09b81291172139428e8739103a3bfc461917523a222ea030c09909f202640a18061114513e647883b9828e0ee2241c4ef1e49110e35f8f8687730e3c0098391002e13cc1dc848323a5063e27b8c80816f22f40fc892a813323dc2b6855b031e237405b874f01321b147e084431a4625148858934888715b42ad818f11c6237405b874f0132110c3628fc109f2249c2e08e271c3d13e647188dd016e063c04c844308b61dec28f853b103a3bfc7138f188887248c4a3893f129224dc22b901d0d7e421c40e409991e6238c1c783930886250c492894d08b63d3c38183210a3e207477f88eb0e3a19cc497860b119610b404c848e8887110c88488ae88870b9447887f711bd10d63818529080e20420c7c18f11b902de46e80b7031f051c09d8143110e229c4548ff3111502de46f88f1016e238c27187391036147420388dd112e063c21a8137118110d6221894c831f04dc271873910363c5477c87fd222a028c41387e321b22314461914511aa3da445b40b791c2238c46e88f123aa115c04f88cd016e223a098c35d0dce09f46be40b7863e0bfc2b4801b013e07f4471845709c6150441387e309f202dc130818f06e644bc1968898816f238c22b84e30a82207477f881b0ffa194400d801704b6028c05b84350262142427e88a920561c6c26391071c4d13e618f832b06ba0dc445382d91131063e34d8691239504c63288563002e04d41b081311ed2096c12f827d031d04c672386fb08ae138c2a0881d1dfe206c3fe838f072612741c880a3026210d472a84fd09f222a43b8871a919b0bfc04f8749119a0c7c24e8c9f1fad38fe6bd8d9f040a37f2466c8cb1c7e23328eac09711c1474e03383fca3a313bc88351cf8d7e24428e6c4ed220d3e1e38d8eff1f0d0ee61c7839109e6120c1dc4f6986be3da272cc4db1cb1472e1c783930859472638691c78a5e1f4a8b7c2e50daa4112843ceff22dd39be19a908697eb07645fa46458bda160430e8e6f2151190e321854f0c8947161978be88c4f18ac31351c39d263c9a8e0c2470711085e10b8172a37f07543074f31884e1e0a378c5a30de116f636c833301fa16f22a2c5450fbd16f679885bc9f7f40d47df4f118a3210847de44bf897e3c42809c0fd20260aca7c0ca691f0146e68dc90d6a37b115430886fd10c618f425e886c9023204483c51bb9d9e20e28dccecf215129161af8a44a36f266c22e8998a36b0fdc2484bad804a2eb265ccfc31971390e0298e42a367162433a862ea36300fc73380a50ede1e7a8d7c5f70cf618c287bc3eb21ed3a3e2138e8ea35b16347ea51ab8226008402d51a989b20afc2da51a58b4646928d3c59d0b921c7c41851a58b9242c47334ec9806a3b247de51a383fe3ae28d0c8170c8145ee0d2917aa31b0a7414b517f805a033403e8781047e3f848cf80a0a2fb3a6c41b8767219e172c16f805aa2f7168c1ed80250afe3c8441c8615216545ce0ff8e72a2d31a6c1454ec780523b1a8afc1ff0c0145760ff816ea2b707fc0178e728233011c08c80669f2f076c016815b0092315408c811d0b6a0adc15f8d931f2e007285ac1990b4600fc85a515787da1e0c03450eb8b4600fc875515583fe3a12527c113149d3b867708832a29b168c8754173805e05ca8a4c0311ff52e262e5907f00b51c7e74d88388a8b1b6438f44df89be1afc5c48545200512fe19b84be8f0744841d744bb90fa1e0c38384bb1df90e7e2c3839f1b4b36940b3514585b22e227a9c4df0d7e1b547a94b3d85ca373a083c10716791f6e07a82e50fb53cee0928f3a9d1716647458314a27f057c0ad82c6975b15ec5d651378e1a0d6418c4f7d8b4a17cc7be511b9d361e8c733854f107943de0ee85e2a1d705fc85885c6a1b304a40fc50778b1218b2469c361016a1cf428b88d30899) (ReplayFast.packedGroup 6 0x3a6c06b81ff02f2319c8c38c53039616c421d8c750cc609ba21dc5890d16178a07bc02303520e0c3ca88190f26200c3b285371842124c24d84c318e2152407b8c7308760f1c1ea8c6f006a40ba21dc17918ce008c0d483830f1a1ec43c9876501ae07fc1d78059184e00ec62981cb0b62094476f8c7718ea198413740f78352008c2be867107ba0ebc2e485cd08ce016402e84690b3a16842cf84eb080e03dc40587ff0875052e611802301ae05e46338485029606440ee81c3070631cc6298795103215446388f23044e31d22a8c54718f51216011865d165631d42c0848518e606c41c18795103231ec342869b18ee31c42ce90cc890b130c34b86990a91052e1478c7b0a8e052a1c1c0d703fe12120a5cc230046035c0ff814b070612163bf8e24870731c428984cb0f161e4c74d87650536309c22380391312263c22c8058853708fc11b8c7721ae314a147c27701ad052e61184cb098606c40cb8c7318a6179c2d8828e81af132c26187d50b9631ec14d814b0322035c61181b1032e31cc62986970bce16c41458485051f460c1fe40d78296064463d85cb0faa05e463380d705161a5c639819902363154629414b851e0a6c63d85cb0faa05e4633814b18e60e0c2a8828b03b6070c6118ad518a5154663d87d50d221fe4566438381a21f520a5c515093e127426584c303ba1a5c2f385650e8e0a2c242814b05f6035c4ab858d07f90d9e24d8550853705e463387d50536070c62981dd18e62ed461183830b0a008c69191bb02d10a6e63d8d23176a308c01185cb070616143ea81690f161e4c3ca8e9b0eca20646bb8c531afa31cc11b8b33184e00e414d828b0cba0d9a14dc0d5053601626bec515099a1a5c891874c9aef00ec41c8c730d2e179c1e38058976b348c63d85cb070616143ea817918ce076c066802d051645fc3428c2718ee2ed4147900518a5348e691819118f6172c3ea8515099a1a5c3a6828b2246314c0cb80cd1845348e63981990362314c611802d176b05e4633804911961f52566c383159a2cea599c5a30b3a314c11c8c7691ab0f6c46a45cb8faa05e41c08c6687070e0c3ea85cb18f20e0c24d8dec9657130c348903c95ab46ec7cf438387061fe66918c688e3f127c24d87f8870731e43ea817918ce31ec1c18c750b02127c24d86cb0b16165c6398ad518de00ac63987d502f2319c5758e2503b6070c3c58c230e3e314a56ac17918ce06440d882fd0236308a3eac7d518c12b3624d8b390d7e2cca3eacc69041a126c0bc8c670faa31cc0d58aeb007a2cb41b48c6d18f62b5463b8733159a31e463d8b3b0e8e1c5433b8c7495ab1f5463981ab0afa31a410681650f2a2064333859d0b8e126c5998acd18f21afc59d4acd89361b223eacc69041a31ec0bc8c67093e126c3ea8c5303262bac0f0803d18462cb4011836918da2b3463b91870f321e347128ec30aea1b2c63c4acd8cfa1ccc3a347d598d208340bc8c670a2a072c57581a91846438415c82b718da0c646328301165505e6634817918c20db410681a70faa1e343d8826a949b127c24e8589201921561bf8c7a8fab05e463081a718d208340b181650faa160463a47d5893600ac1da8c6e86cf172434d829b87ba31c20bccd7718d205e4629823518da0d9c28a8319099e08dc0998c270996144c11c844d18ee1334891849f09421f5414d818510aa29345498acd15aa06bc31e8c7318f61a5c5684a4d96fe0cec2188c7101ba27a242acbc716e20a044e447d598da0d9c16984cd099e31941658301053e2ed22e5c69118f501b601684cb098601b403380cf07f515461e383db07ba31bc42a8c70875f00e402c432784a231da167cc731d5231e20bcc49b0aa205e41d7823b059e172c1508c65093e0a74250829b18d20bfc3c887d5064d0ebe16785cb0542319424f829d09420a6c63482ff0f221f541d7832798c20db41068326875f065416783af18de00ac613900518ee08f40bc45cb859e1e2c74d8179032a1ddc0bd85a5007e31dc1298c26875f1e5440c87930eca065424d8035075e31c46be8c73212e40bc61183c7004600ec4478c2c875f00d424d8e8f084e31cc52683af0b4631e41e386ef0b9535f624d83b518ea00d42d1866b0b92171c1e386ef1fc631e2167c2cf0eff126c2a84179893605e42a8c5870b0231bc1da8c7482f305e43cc878d059f3e74147c027185905e663682a3032a126c0bc877f0f160a3c7cd818118e6152c7ce802b004631bc84b8c22851f065424d800100763e747cf8c230b0e31cc84b8c6e82f331b415181950eee31b415181950aa205e4632828f000e05ea0bcc4cd05a6133c0bc82cf104135de1c38c7a9acb00b424e84a100fa45da6afcd23188e082c6184d238426081c63a4cff8b4a431458d864099c343143cf876f014d32062ce802303620f7444b493385c22be248fc49b0a31244e86c8bea91e713dc0328f028b8b20a479a85c486eb0dd4775872891e32acc86c8ba291c7292c50f81f914a92386188851891bf0f4c44344a78d7e129a46ec68d12b5236659d899f0c22266a26bc68720f9013e26b804e91ab009479048d3804a3a22082c7bd0209221e0158886873f00ac1cf48cd8afe4022465c0d71e1d232628e8e589157161c45548c5840a405210fc21f1d690ee60a183b8918717dc8d948c183c23f6245ec5831d8d))) (q (ReplayFast.packedGroup 6 0x31b41b4830100da022c63382cb053e2d42045cc23000e30c4019801118c2126c0778c7301ae06dc1b38b05007a2f0a026c49f09420a640268c6518d2001c61884cd099e00cc0368c2301ba319c166808b038205d2045c007186200cc06c808a81bb001c618870118ea00cc14e801118c203bc15c8c7318a606dc336857706ce00ec2d190b31f35013624f84a1053231940368c23000e30c40198c690022318406e8c6701de31cc0db80d9009903be0eb817481bb01b46118007186200cc0088c61036603740ba804c81bb31a40088c6106da01b40038c3101b2070462982a110aa2d4a06ccc23002231840038c310e0231d41088c7306ce035c597816d0d9a2e1c38a8c7881af126c26584c30802100c213803680db00446308c69000e30c43808c75042200cc5fa8c730cda01b4633836d036a022c0df8c530b460a843b8408b8022318463981b5000e30c430782ce80db31d463480071862126c0ea88bb1d3231e46168c6f0e2a12945ce404d98e6014c0038c310996130c74c8c6f08020f6c5794011800e30c411180071862013474f80111846001c618804d185a00840c881bb039e074c6298c6718e600ec2d1806d18de0f6c447875f1d36060414e82a102ee3192036c0070c0230c2026cc79000e30c40268e7518cd01360088c23185a00840038c310936133c26182d30226047c02681910376074c6298c730076168c2bc86ef1c8231bc73f83c7171101360088c230226001c61881590a2a144c24d84cb099a39c463784a5147206840dc8c5318e6163c11b85b10472448c0a58c77089a2a0453f863d14f500460038c311eaa001c1118c30800f30b40038c27004e0134639806d0022314c0cc85a3007e42241c14011802205e4633811b18a901b60bc8c670022046c0038c27004e01346398c61035600b406583830f163a6c85b8c5303923112003c027009a31cc2be801102f2319c26584c3008a02e4003811b011631840d583830f2a20640168d6500da3f1c0ad83c720be314c864846901c631dc32e855120f9022e0bc8c670022046c022804d03b601b2003c17918ce00440038c79008a009c24d80311fc60f1c465804d18e615f463081ab07061e54078881918a643241934007800e035c0ff8027009a31cc2be816b0f261fbc00880dd011631bc45e83d301b231c2045c01101ae127425080f118a6056c024808a81bb0a3c003c0d703fe009c0268c730afa05ac3c58e9b002205e4633800718de03bc62980f103b60372078c04d18e6168c0cc801100621e5440c878b1d36126c63090c1184e03c41d983c707da038c3388c7081e315746b240dd809a31cc2d1819901ba430461340dd802200c40bc80dd18cd03be008803102f2319c0e480491de5038e2be81990b461722003c0d703fe009c0268c730afa05ac3c987ef0f221dd43c58e9b002205e4633849f0942129445e83c701e206440e48c5301de001c0718f9b231a3192026c01101ae07fc0bc8c670936078484b8c6f0056161c0268c2d0e3e31e4252816b0f261fbc3ac88bd078e03c6037810f01e1037608d8c04809b032c008c5130996130c611804d01ba31c41f580110b12163463a842d18de0ff420d83d513d500460268c2301ee065c62985b102b6004463080d7029609d414d414b8d1a1a044c540f787d603746388c230296309c01c84cb0a26111c0088c6102f2319c02681dd01ee008c1c18989131a1e4c22b8f6287d7035c008827718c1052e611801118c208dc62981970046052a06ec01118c2308c01180dd046e314c0cb814a81bb0044630817918ce0e046118c27007201340088c610d3205e463380f70046035c0ff80dd05360e0c3c9876507d631bc21d83c7013e124221dc0230a26132c267805b110e043c20b814d091a04cc11e844c87d71a6428984cb07d6163487b848f0b56113206ec01101ba318214dcc23032e314c0088c6101ee145426691230e9a31ea026c04d18e5052e1c1878b1d360a6a026cc230046004463081b107061e4c3b2878b1d360d9c02c80390536309a008cc230046035c0ff81a907061e343d8804d18e2004463b866904dd0046611804d18e2008c0d483830f2a20643c98765002231cc2be867107ba17241d785a3184e0944629401198460134638802303520e0c3c98765093616ac0a58a4d02b60044629803b00b20f1c1ea902f18dd052e611804d18e2008c0d483830f261fbc06b849b0996130c63a88cd18de163401a83b3013e2032026cc23004606a41c1878d0f621e4c3b2878b1d3601341e3836718e6052c21d8c270072015c220846718a5110608780d703fe05e4633817b04d60a74759443b984601341b38c73029619fc1e380f70882031c247414b984601341b38c73078e10ec63b404d984606a401183830f261d941d78c270f163a6c07b817918ce02fc0a58c7308d2121402684938cfe41f2026cc73089e308c01181a907061e2c74d80f702f2319c28a849b18ee461c6298c7b039601343e4869516420ae489d8b2316522c9c28d8c6d0e463d22242c65d20fa31dc8c3866318a631ec63a81cb21e111a606b81ff08d1052e0d4802307061e4c3b283af184e1e5440c878b1d3615f48648c7704a220e462940f7829603dc6114469882e109c4438c6e81ef31842a880f688cf19fc0bc8c670396179a21dc02303520e0c3c687b10f16) (q (ReplayFast.packedGroup 6 0x3dac4ac421b86ea37f431981ff0c1a086c31e8de0843737f410d8d7b0c6607fc64c82730c1a3784185806f199e101c25e896b066225f225ecb511445101e2038b0717a60cdc02a8a2c880f2d44538833b14c10c2e4038407143625b425e8525101e2b7c564830b0869203e5918331158512f687c8adc880f285c5bf84070e3a12f4551471d866e276a25ec52520361c74436880f097a2f3a1bac375147e18f46f0822f0c1a35ec0ff8a7504120a2c6968fb5039e339c66781131b9d18f6499863d238a2ff251fc261147e2a5a551c63b180128fe5b886150c2628fa54bc60d1bc2291652289710c2225ea522ca170c2218ec5d94a17968a2fc41978bda86eb0dd450b8de1045e18346bd81ff16e229d4104828b1a5a073c59e8a12942f24cc31e8a1692672b445738331158918f619b833b17910dd6403826106ea18f44998b710c2a28fe5ca8bd9148a2b6a31ec2610c22184c5ca82731ffa2d2451f87db15450dd6145837503fe18346f0863d14372b1c569833115d118f650d863b86760cdc5e6460d86c608bc11e823b046a0a746bd8dff19b6354c873854286eb0a2c0ff82610c22183431d8ac1152e2b5c5658add144a1c0c31e82e106620dd231dca03168a37841b1823d047608d45a6829d1bfe336c6a987a70c7643925a6c22f047635ec8688cda968b0cdc19d8bc48e27052447844158c66326c64f808d1d2a1c4c2c485191bee199c3388dff082a37ba447c52514d2223a59dc23921351ba63748c171f623032478c8f117192c2e5398a27151b07e454246e98dd22d343088b4494f315642b3862e88871b5437e844290f72c2c43d8b58897b2f245e38b3b08aa12f2374c6130c32302a0c6c6e9031929d653c8a8d0c3229d253cc6130c2a29e25b8d19517f618645f64b3396e20dec5994b719b9e0dfc6e24b538e863c2a5a8c98300aa277259dcb71178d2cce1c28de08a8b03e4172854506e12cbe0699116965717cc01d85a502fe2c6c31f4b298dde365a21bc63d086d0b8e13482e290a345841bb47bb8b0e05a2171c2e310a21eea44cc32f11312c9e01a8f30964714948de4b21867a404a58fc5a50c811c960cb8724882b144c20a4b0da13a2ada26bc3650d990d0e2bb834285ab0d9416a40c98192135a582c66521b5013e267804e9603069479143bb87220eea18ec70d06390b3e01182ce919b00944664aff806a3a3a579c08d0c65030e0618fe08c8f10343234ad5804e3b82566c1a5234d04560878114950301d48d84a6b8afa42d225dc33b09750c9e2ce832694430b9450f464985b20b945104609880a19243044a2d94d60cbc5164a7f886233fa53dc361053528ee7ae843d06a5214e05188528777156c2b68a3a859b0e441c9844c85370a6c1dd4189865e04aa085c10b03120b323ffc3350ffd297e2028fa4949b091c6ef4a4789ee4132522c3371f0128ee2b28393207e017a02ec5cd20fe017251cc35520a5178e2c685e2946f1cfc7854a35977a0cb45f04a339bc20dac6e74a318dce0d7c6354359a02e1cea18ec3590639287674e822a93173c048b346578cb2017c32b49579b7a35241548dc4926709cc59d48cb81ea3bba457c74f1489223e436886290c3145c18b485f9b96083c68c48558dce4062293c3390a4d202e7789002889b113402f443788b610da3ffcf1305ae3e0a1c1c38314691fe630a8b1e8fab021c470477f9b4a22aa3b8c15d02be3aea22ec45d21291d766678d2d036237da378c8af1c591b364578a5512662dea27cc4f90de2081c36646f18de234923acc03b0b464202063c0c70d4915461c985508e47159412b471f8e3e348468a81b3196d1c7e38f8cc9034e330a38fc1ad1b1d1c262a5854d0c811bc627c82031a151b366b882011b2915be2b786cd205a367a366d06104063452222c3910726111402f46b599ee1ad43668203042233f2366cd0f041633ca35accf720de084c6b1465b83ae39f22f2c3910726017c23d8fd28b9701fc0fe45b78056161c80245858b0a34646b682011b1116162c28d5b041a33d22c2c2070406340a2a8c3910aa2017a2bcceab0eed1596329805f0c91154623d8446893b00bc38c4485805e06fc7394469a0ce1792233c113143911062c785e08877263c4c386111325102618a86b506310ff642f86f087d7263c2308986870728dc1cb8a3886d30da40d681b31a190da66c581a91a350c6e28f88eb08c23f9a16ac31b14620b8416a8a5e86cf0494197886106e102ce084835b01650d0e32f90dc864f197c7dc431b863628cc5188a3a86370c6c57f82df16190c6e16b8a3116010c0602b85b721ad0b3e2be81b11c490b2e02f84090cb5008601d883907ba00843cb42c1840a231415ad04f04dd0a6e384870b0cae1d7214cc5a310ad0a3e0ad815d04ad09d63648e008303395c38b4179865a37820a5cec51fda2a9a08fc4ed01c103de1288d5281e3046c03740ef8e2a32aa06ec19f216d03662ce8579036a1bbc75840d78b4a1dda045c02f03aa3bca036c7ef108220dc84f85c8809b0ac42e4401181823012003cc690a2a127c250804d06320c6c14b829d05820ad41a18c5300223184633836d0336001c618870118ea08440368bf518e619b42d1877080db00446308c6706da308c0368c2d0226291a036c4cf0986047a026cc690022318424f84a1099a133c14c8c65009a) (ReplayFast.packedGroup 6 0xd2e123824919b637fc331834a880335ec0ff860b105a08ac3d381bd03ae07543a98d531bee20e4667434b84920904194cdff1aa617b467f42df827606440a182ff1936327c13986331bfa0b7c6f0834b08020ca414744018e1a397a1a5cde104e618cc6fe813b02863b941ac832986960ca46e7434b830a354c14e81dd039e076c1a58df71a5a333c8bd82091bce44f46bd432986e60cdc1948bb086e7288455b435982860a3a17bd1911a590b7e11d823d046a08bc66d8dff1aa635ec2f990c500ea3f9210dc1d103a6086a147c36505ee2fbc6e7418991e204dc0c488f102160d6409a813913c20dcc7ca8351053a19740c881851aa60a3c16f83c70bba37dc2d187770f42206407185c91a5a15ec1e8c6011bcd0b7e24482df1bdd0a3e13e9185077628e40fb81e70e1e19342b28627051d0dce26b82fd1b9d0d660c488f1021604e45bb83551bc2409c5ab8335174d0d26121856e831323c40858349026e3e540c4434b83b6073c0ee81c3199e34b46fb8d530afa168c3924349821623c409b837303120d5405a81f71c72102219dc5a9008605fa187c0dd1aa5062e252895e8217042c09d818a85c33a6c746418b821604dc085818b05c20d6c6f0813913c22e9c1988b6685c3062c08582e1061e274c4e18a111e0e2582187c13916ed0b8609a810a853707fc0504257805a30120c5c18b225e095a147c16d0455095e085818b1e3a194409a83611ee211f426384d31bc20d6402f813901622ddc14d8a3504fa29741478dcf14f6370c34f86a50c56164c24486050802072412b42df93fa281422889f085ab07fc145421b9ec237da0c5c10b0276062c0c481370215062e0c5810a83db117c4fe418b827211f45bb81351ece062c0f68be1177a3c1c60d41ed94ba0f420c5ca65150a2a2452e8f5a8313282c2468def0de627f2085c18b05be086c16a833b06920d2c0a381430e3a122c30689d7143243fc07a81251dda062425d87070fa23dac3c482d305c209843e7830f051a1b44441899103da042c8508729030a132431c854904b211dc85c436381ea07e4172903117290d2e0a38143097a03d431e89e48693051c4b68147028625444bc896b1c9225f219dc2d50bd2086a16ac21b028e050c16a833b06920d2c4eb81f9176e0ccc2a2434b94ce07e45314349891645ac77682d713890cee83689e485ab051c4b682d50676373c17282d7157d0cee0a182f685ab050c0a3896d145619241e8429b85aa3dfa10dc21b027e2acc1b1829b080e105421a8eed1282250c16982e1067244bc60d87d11ed60a3436887512141086e10d8ab286731f84592430b835634b216fc14905be2acc1b1812502820d2460d833b0e0e1df419c42df8292062c0a082df080e0d8c1a5830b0a4e2ef2185c1f906150b7e0a08a2715c20d2c55e82df2116373a374c1f913f9062609281888c7b07e48bc460da2d643644e644bd94da07e4537448b92c607e44ae4435882a2fdc5de82d71dd910568b58912880f2a3453943d185ee373a1bac2391aa50d2686c8c0f17aa104453943399bc20d245de418b83160ce40a18ab28673062c0a1813f043727f40fc8a0c8317062c10d8149028a25d20c5c21b0672062a1b9c6330dd237f219cc149067230340fc8c1886730d945bc833906c72f540fc8be08673051464c812513fa07e42929079086a21b47328fdd182621545de430b97760ce416f8b3284370c2c10d814715650c2e185821b0316051c1b9836314ca2a1c541832f11d637844368e6506ba28221b1cba106c62f8c1978eed1bc20b5c1ae8bbe86c707e41b18be086e72f54539832f1dda378416b835d17750d8e47590431e3d0c2e10d830b028e2b3a185c21b028e0a6e5f581f917ed086e0c5821b06162ad40a68aad06c62ae419586111bfa222c4b58889065a25a4373829b20ea164c700910f1ab90d8e556897b06c61f7477f88eb12d50d8e1b8897905ca2542185c30b03f20dcc1b1832f16d10d8e5b48de114a63bb416b836286e70c2c4db8373065e275a1b9c9d7024a23ac43688771cca1f8c71990ff1dfa0dc41b980f305a6254a1b1c35d16b10c2e185832f13990c2e6f089cd12ba3bb416b835d137d086e4b6814d16e607e45fc821b17fe0cac64c830b06c62f2c19c919d17710d8e731848b1bdd0c2e4038bcb0a4a049421a8bf284372ffc6f08bcb20f221b473290ff1fba0d7452d418b91e2051c38988f10436367c0c58dfd0616105431e430b83160d8c1ba8407061630445478c1f17d243fc524852523010c2e5c781f917ca29a4436830b17550dd65f68bfd17922b444478bfa86c7062c10d8d9f082a37f2185c52510c5062e0c58a450c79062e10d8d9f1bc20c2c0c584bd13c60dd41b18bd703f22f921b1c60b1b3e049438384bb0f9e0c3c0f6820506c62d0c52083d1169d0d8e1158e810d9e379c5c18b9b072e2e3a0c5c21b1b3e37841858363031612f6568840795ce2b945148a4920962b8a0c5c8071b3e326c64f89e303160dd660881f91839062e279860b03160dd45eb8b3f17cd0dd6092870709761f3c187820511b1062e5b4870700be1f4409284bb051a1f3c18781ed0456023404d815910d6039c7c883c1003a396c26c818b04b21b44429430b86c60a743318dff04a6093c1248cdb1aa635ec01f88c50f4e1d4c0bd818304d2169c4b689e91392))))) (q (q (q (ReplayFast.packedGroup 6 0x83c0d4877b0f1a1ec400885370922197413740c99b3e37f46f781ef119a0ebc6f38cdb235a37dc35380bb13e5013e6968ccf1bfa013c1048d7b0192065c0b640c99bfa34b402782091af6333c06483c7041235ec1198dff004608c466d803900b21d7c74d90c502db08b46a940c99bfa160429b80c91bde03545aa8491006a339c6f38ad507c5032611980c91bce00d40688b54819307bc6ff8dfd0cc2113c20d88cd1622300c3f8869d0ece0fbc673404f9a5a16046678537050237bc06a804f0ef605b43c5879515fe00d440b88191bee2d546bd8235078e10246ff80c919b6446c1ba42359bde14dc24884890cba1a1c2178e3b1bfd013e6968ccf1936327c0c8875d032e06b434c8d531b9e123424882370b623f3402783bd09b20afc39685ad047208d408344098cbe431a1f7c1c703ba354c6e7803b235505b66f38def01aa14dc667858102ce1e5440c83e309220f1c0b68f5e87c7197434c86871bee37fc1ed90c6850334b46678c9b193e113c20a8de7006a10240c8875d032e06b48d6858d07de0f8c6a98dcf101a16c402784b9057e17842da828104f23122204c581199e008c3bd87930f2a1d9440c84350b1a37dc1ee866b160217246a9859d081110d66678fd5078e01640b6c039007605b220acd2d0b02333c1ea841b119a221c3f781971082354c7f88409847237fa203c02f173d05ce2ca822502e5100633c907c82d7336c2a187a70f1e05aa1fec0c90472336c6a9819922361e2c0b343ad903243246ff4383849637fa1b1d0cb1af50d6611b8cda869707fc38c40c5818a01aa187c3d307390a160178045050a0764035430b8486336a13fc27f08c244e217bc23f19b5036e06d8490856b09f44c2427f93fe118c4f541e79bde37f4353841b03cd07d62c98fd483df0f741ea8df703cf46b46f341898176336a0c3c6310bfa15ba0b6ccdb046e354a085c3c703be07141f68df71aa637bc33580e2803f0a8c86140118312051c0c481430216007c008865d1e0a01bc667818703ce367c0fa8aeb03de1bac2b7814300de333c0fa9119006a1b3c6f3816d12bd07d60d481b3036e34b46e7865b1bed07be6fe8d9f05fe2bac1a582b483cf45440a18f0500de333c130827f03ce1a4c3468fbb1bde04ec6fb83ad07ba379c0f786eb0eb907be1c18b15152a2c643ed8b0883cf061c0a18f0500de333c17f8dfd03ce07bc6a98237046a08e41168cdb1bfe35ec03a85ed03ea1eac42182f71ce23a2c6f384af1c02101c4af42f78cba34b43ae858104121a648d6861f1bde0a2e20d8de683df065c0d28d2d116e37da0f3cccf15d6079c6bd82091a5a39f47388df71ec22c5c30c8b1083cf2bac32e822d046208cc6a98cdb1bfe17b48628cff0f3210c43c68def0d3237dc8bd8de71ce20bda0c3c1431e0a01bc66782ff04f207dc6cf8d7b030e079c0d486eb1a59079e0ff865d1d1a3a6c3d1905903de07c466d80050a9e17cc0bf80f781ee37fa0c3cd7b1b3e07fc0a18f0500de333c32e82ff1bfa20b43d187af03ce09ba0b6c987072e2612008c01102920a2c4258d9e8023326c64f816d1b3e00447498187078e41dc74a830f1bee1654185430f83fe326c64f8d6f1d2a379c2c885950811061e0088d9f028601bc6678187035206740db8d2d1aa637dc2ca8f42830f00440a1806f1936327c74990771ade3a546fb8de70b223d84700910f080e2c4a008cd9f03ee35ec0ff814305fe37f4115882d01361e9c3a9818709e6152421d8359199e004403383f719b601241878df686b307dc6cf81e7836e28746fb4187828601bc667843b033a06dc6a98df70b62208a0b6c1f705fe089c6bd81ff1bfa20b43d3878f044634b44128ce6803f06240858c9b193e05b413e8149030e007c59683591c7e15bc74981e686b309f46cf8149165a0d2c6fe81fb1e0a050c7da8635223200d42ec8df71ec227721a5c20f1a5a00cc88c401f821606240b6818704fa367c09d819105fe326c64f801f1d260d2c6bd86350bb2164c2ca903b1bce34b42b790630f161e8c82c81ef19b601cc7fc434b9936327c7498f052232339c3678035135e379c2528ed71c01079e2ca8634803f0624085813b02da061c13e8d9f22a23c1432e819102860bfc6fe82b503ce28cc00f8d2d1d0207540de81d71bce333c6a98df70afe00ec7b0914d22f628f41b18aa0803f0bfc0c8865d04fa0ad46fe8d9f041e446400f881105bf1e3486942b59bfa367c6bd8e3f056a20b2147c07d19b5079e64d8c9f0faa10bc1a5418784fa367c32e819105fe07fc0fb8d7b030e09b43d987af0f1e1e8c41681ef03e237f4001854d04523894696418783ee09f46cf813b05fe079c8c28a3320a610043878dfd0c561c8c2b281870396394481d90b883cf050c1a7828e82db0624085814903ce0b7c13981f702860bfc1ac8dfd1936327c7498d9f1af607fc0c884151ade3a5483b83c71bce05b46fb8d2d1ec2418c04d8fc700d201243c58cdb2236354a1acc2731b3e35ec0ff8191105a1e8c3d7826a85bf2cb43198b711bf9079e09d814305be367c1ac829d1eba0d3c0c28a3303ce18cc6fe88d904ce29d4509836312ed079e6a9819105fe07fc0fb90530802079c6bd87111bfa192c83b857502da37dc1fe8d2c882b07fc0c88c9b193e35bc74a8de702da1644204cd2d1c020e7c203c4a519cd) (q (ReplayFast.packedGroup 6 0x8c3c987950eca20641d790c919b610046ff40519a5a15f46678d9f0352008c24886791bfe07d46f38f61219220c441988371d361e343b28167075e15bc11a8cda809f34b46cf85890d16013c0ff8186809f2bfc6f385870a6e1a2c24883c7089e06a4011860b21520e7c443878b0f26146c80e8e9b0f461d9440e83af0ff6336c20f8401081637fc865918702da35ea01bc011006e013c7d6802d019a2d546bd8dfd0a6e326c64f8d2d0412016c0288def017637dc33581af0332373c6a982390d3a3e5c0468b36817714dc69680511bde064401680cd16aa35ec10485810be2326c1d88de70056106c05d83c707f20e743f788411fe2187c6ff845b167627ec08c8f3d0d5a38042418d5c81770ec46f3841b005a03345aa8d7b0be209fc3c0865d0d02336c30f86371bfd01460c880cd005a326c64f80511bee06bc0cc8dcf1aa6046462a8049023a01ac2da83e7057e136202dcdfd005a03345aa8d7b041214dc06d8def0176016c0768aeb04f20faa076c0db1bde00b40668b551af608241e380ed1bce160408588330f1a059202dcdf71bde37f401680cd16aa35ec2f891b704fe0a0c34e87810472016c66d40bb83be0ec41f58de70cba03b41e380ba81b700b40668b551af608242c085f100a237dc06d83c707da379c1fe81671bfe1e5440c840881b701446fb802d019a2d546bd80db0d0e37fc2ce81e70f0201ac66d804910ae354a0f3c02d019a2d546bd81c50506354c0508857051d014634c83f701b5013e01b802d0022367c027805103222fd46fb819f036a354c6e78049011602547394111873a00a46734063823201ac1f383f5235101466cf8dfd0a6e01446f7866f0222025487e8df70d4e079c0318e7105162c720f3ce811bce106c6c841119bfa367c29b80511bde19bc01690391af638fc2f88111078e079c6fb86a70aee05541f581bf1aa5079e6f78dfd076207646f3841b130d044629b80511bde09fc35381e703b2261a028cd9f005a37f406790a71bce15fc81c8d7b1c7e01441e383f7050237dc66d866d118a46943d387a31aa620d43d78049219209b40458dff049e28ca028c0cf1bfa1244244842f050a336c8ac865d03b2037c33f80490651013e6cf80371bfa326c64f8d2d041e013c0c881a70356064c6e78df71aa60ec402490e11fd6379c15e80df1bde106c028802d00d6025459840df805a033c876404f806e032c6fe8d9f1a5a083c01b8011009e0f1c06f8def0cde03b46f383b10d4e267c6fe8d2d1b3e083c02783c71bde03b46f383b10d4e37dc337822b0222336c85182c11aa6091472741119b3e083c6f780ed1bce0ec46fb866f13fe114c1c185810bda167487d90c881db106c44340df878e083c2c08c99193a113c1f683f71bce37dc0158167073e19b43c8879509b640743ba88431032206c40f85c90b9a20a42a7859f0b4218744048c3d208a044406f80ec809f37f46cf8d2d041e013c6f7866f01761a9c13f40bb8b0216ec1d88de702ce106c3ca88870efe210c22b84e30a363fc4311827f13f637fc3278a010886280a027cdfd1b3e34b401685370922122421791590cba083c1d8867f1bce37fc0b385ed0f16205c58f8d5300923dea01bc04f006600dc11180bb01ef064473940bb999e03446fe88b71bee088c0198b55014235ec03e85f119b602ec3df8d5322f60f4205dcaeb0376016e14c8d52806f013c0198ccf0022367c01b8191036e05d46fb4037806600dc0ff8e3f0d8e468c02d80d30c020ffa02dcdfd1bee15dc6cf866d1c7e333c7408de71ec200943ac8d53048a1a7c6018619180d00de6cf8ccf1bfa14dc02d8df70cda02ec6f786a701ee0ffc01b84ef1e060b0404a82f1968e114c5a542c18fa627fa05dcdfd1bee15dc6cf866d01760f1c1408cdb21460b046a98d7b048a37fc8648ebd04dd0a066fe8df70aee367c336803300fa02fc050821d1af617c40aa8d5304a237fc34f90c90b3a1234418842f234105562d185c910323e1205dcd9f1bfa37dc3368e811ec202ec66d90a307de0b046a980951af6091434f8b42817702fc178849080b7367c6678dfd0b1e016c6f7866f01ee02ec66d82c11d0635ea05dc0bb1bfa367c6f7866f136637bc35185dd130e114c329898881ef3a040f78de708362d0404a89ea80b7367c0198ccf0a6e2bfc6f3802501a603dc1e3805b19b60ebc3af87a3118a0a0202dc537199e03dc1f983e5078e2bfc6f380250afe0e2c019807d092602846ff821d1af6016c6a981c11e81016e0aa85ed0cc600ec8c385a516561e643cf87a11d3620bc41587a50eca1ebc36d861d105a016c13683311e9903de07b8cdb07df00cc248865d05820a0681c8d7a81ef163c01980bf09221224249865d085e37fc2f680c91aa6070475340c9a30e2c6c58f404f999e37f40088d2d004616040278d9f0352083c3bd87930f2a1d9440c80c9078e0ebc66d82811bee19b486480e301ed0a0610781a90ef61e343d8828107c737bc337826e8503008c10781a90ef61e4c3b283c7075e336c3c587a30a6e326464e844f017e2bfc6f38887073e147420c901d1036124c6ff86630c8a0a046bd90cb00f23fdc41642818046083c0d4877b0f261d941e383af19b61e2c74d8235a30e05b61218d528193333c008804f1a5a008c6cf81a91bfa083c3bd87930fde1d9406480d31b3e) (ReplayFast.packedGroup 6 0x941ea80591bee19c42bd88d30eb2354c0de8dcf0226339a02cc0250322196c0e08dcf1aa600ec02c875f0ec23a6c3f4839d0a96160c8678e01053a0a840bb8dc08177004405d805a817b394c12782ca8177333c0278def001a105c21582290dd6379c1ea80bb07fe025c4cc40bb804a06440e08d53007601643af87611d361fa41ce80898a9605fa027c429001900466fe805b199e367c02781ff1c7e02ec6f78011048a354c75c8df7107242c45804011999e02ec6f7866f001a105c6ff85ed011239c40c880bd1bee15dc1ee8409106220dc74d8803230e119400840bd8322196c0e08d53230e032474d84310f5e336c1388247146502ee667800d082e109c6f380891bfe09146a988d51d7237da044cde70afe333c00684171d7237dc0db806d9ec22eb41588408809f37f46cf800d00da37bc337804f00f61a9c75c805a80f7025c4cf406d9bfa016c6678d9f001a105c2138de70afe013c75c8df70cda06dc7b0806d175901e66cf8a3307122cb203bc5f10afe1e2c3c987951d361e8c3f7884302f6437c41683a10c420a9c152807900f6148c381850e80b7333c006805b1b3e34b40d48023082e10a42158def1bce161c1ea8887073a15bc3f88767075e016466d803b02d9016e6cf8dfd1a5a083c6678023035220443c687b107c6003420b8d9f1bfa34b42c0820f199e008c0d488110f2a210c17a8dff0f1a1ec43c987ef0f161da43d18e9b1932327422784271bce0e7445583d9079a128c027805b19b600e44628d7b048a354c12490c102f609ac6f085a705560ccc26080a50156200403b843280b734b46cf820f199e06a4575802310221e2c3d18e9b049609446bd8d5303c617c401d803d03e205ec596825302f1013e04f800c806f2c141ac40118616354a006c011006e013c02d800d02e634b2006c05b044e013c01680cd014202ec6fb807d16aa35ec044800d0cf6256a006c57d1bde336c6ff8665086217cc71d8849106a00340c881af06f2046c6e7400d8b3a33fc2e48d53078e071400640bb8d1a2bca044c05b009e00b4044405b8e02013c065805a8103367c6bd856f2175016e027805b1bde00b405d86c7014215bc03e8081236e266c2298461133a3f3c4cf40bb809e016c6f78d2d1b3e00b429b81ff044202346bd80bb1bee19c40d5857d017e17dc07383c7017a379c1c783b50b26061c6a9810b0c59061e0d580ec821707fc0ad80490b6600743138e790d62339c6c98ed1004e05341b28ea081db15f42d180e3106220cc74d878d02fe000471240bd817a367a073c1ab0ce2452405e8de681b7193c4fc40bf9bee15f46cf81ab1bde37fc352827f078e432441888330f461e3486580031c4902ee1108d7b03fe0ec46f380bb1bfe19d405f81911a5d02fe13f83c70762379c4438461017902ee0168c9b193e19a405d83e907f202f40c881a70326373c6a98feb0232136205ec2df20c502ee01680930322064c03580491aa5024e831878b1d361e8c7be85431aa6336c0e6878080b734b46cf802d0a6e033c02d86c71af6024c6ff86790c65016e29b80cf00b637dc0d5844f0c1607fc1108d7b012637fc33c907d0922336c1e383ed00ea379c831839f110e1e2c28d901d0f4620740f987fb0bea107a049c05b1bee15f40d58093078e0fb48648de710661e34831409380b637dc33381ab091245242178de71c764594831405b8d1646d2027c04f044e016c01986eb116e16540c881bb1bee46bc6ff80891bde19940688dff1aa600cc81c80a11af601f42f9809194fe336a044c22701aa1a4c57980a080b7013c6678d2d0046016c6f780891bee1d741ee857d012202f466d803922060162048c0891bee1d7402d8def199e013c1138c9b193e02441ff80350b263ef42fc863481230f7415a827e81132374027405b809e1a4c4ad404f8e02013a028c0250af60ebc83f90c8809f367c6678c9b193e34b401181a9009e0244044809500a237bc02d8df70ce20f742be87591aa6056c04983ff071e0ed42c9881509aa0efc1e08e791d26039c35885728127016c6fb804f199e34b40118091012a01446f783dd1b3e06a42be86710eb2354c0fa8de7012602fc1a48cda80b7013c048809500a234b46cf8ccf0b12036c02d85891bde02ec3188fdb0bf637fc7f4866905e1036e2c4804f012202540288d2d199e46b46f3805b017f37bc0f78d9f03523d7c01c818880a3333c6cf8d2d0352008c05f8cdb00a237dc2be80930b263fec1e38487075e3f6c1d68766812734b42be8ccf0072367c0d480231bce3d841d78f5f0ebe1d9c2b78e9b103203748648d53048a37fa028cd2d1b3e16243458aff0c623f6c6f385fd1bfe161c6bd856f21c642aa027cccf1b3e34b40d480231936327c0278def00a237dc33883dd0afa1d646a9815b01b60ffc1c78035076a164c40a83bf077a3a4c2b98635011a0f0473c86af0125036e6fb8ccf1bde0f7413f89eb0d4a114c32989ec80a3367c69681a90b12014406d81ff0ade17f431885dd12fd036e05d85891936327c74a40bb878e06a4011865d0cea17746ff8aeb044235ec852826f000a1d8a028c5891b3e37bc696827f235a07bc33a8de71bfe01440ff805b8ade17f431a40518b0e06a48548f5f13321e2c00282210f460d8a027cccf1b3e34b40d480230a6e013c6fb857d00a20f1c0b4857d0352))) (q (ReplayFast.packedGroup 6 0x19846f7406d80564012027c01503fe37fc6fe8003001a105c667806d006622dc6fb85770cbe01dc07b804e80ef22dc6fb8e71084e06ec6f78d5307ba2b32036cccf1a5a01b403b8d5280f3109c11880911bdd01de6ff81971bfa00541048d7b0046160403b900519b501de118800280db37f400a8d2d041200446bd404f999e01b46f340159bfe37f42f68003001a105c00a8df70b3a197c1a1883b107e1e8c40b8e77009e01dc66781d1005e01e46bd85432196190466d8073085e030a03cc2170b32166c70081111bcd01de0278dff001a105c1a1883f1cee20ec74d8bad1bce01dc41c8d5280ef000c0dd805b844639c2027cdff001a105c1a1883b0f463a6c0018d2d009e35ec2a18cdb046e354c0cc8f7c809f003420b8343107e1e3c69680111aa6066402d4015802a22dc00140159bfa37fc001800d002a333c0ef8d2d0b0217b420b804f1af601dc66d85430f56210c7f8861f1bde19747c440778b0201143c080df078e0fc46f78de71fe200ac3f5839c809f34b42c085ed082e08c41168cdb1aa616940208def0cc23fc421891a1107501060ef86991f11005669685811bfe000c0208d7b002a008c2c0823702d501062c08011002b354c0cb91b8802308b4001c0411bde013c6fb8015000600440068d9f0ce2105c21586eb1bce06440df857b07a6354c000c5a30b9220c44198e9b0fd205fc000839c809f039c00ac015008237bc0018d9f001a34b403b8df70ce2013c2b78245049610ac6a98cdb1bce0f4c535404f9a5a367c03b8df7035601046f78003001a105c02740779a5a000c00a807703fe230a03bc00d0022000c00a8d9f00ee354c0c986750b56105c2158de7110e0f1c47640778cea16ac2c485f702b6073442c8251017900560208def000600440068445002a07fc24e81ff1bfe367c20b8c9b193e34b42b7842b1bce00ac2c380771bee06ac1e9839d0562432203bc4251d8223842fe815d00fe00b4215858900ee097405c8ecd1e8a1c3c2d78f270c8e174c7f040778b1243841218076802b01046f78d9f1bfe19a40018011001a00540738df700f235ec2f9842b0dd6379c0c881bf07a615ec0aa8d5280f300540018407002100560208def0006367c00684171a5a00546fb81ab009f10ac46f8de6802b34b40208def1b3e37fc334804f19b601e400a8d5280f301046f78d9f1a5a013c66d80030b1237fc334801121c201e4040825b034e0ae46e74079808211140018077872a3b02027cd9f1bfe000c008800d082e013c6a98193085601dc6f38d7b110e0f1c049407784422bac12381e100f1013e0208445000600440068c9b193e073487085b102b61624016807d0f0221ac1f483f90bc2136431286e305d901060278003808237bc6fe810b1bee15dc6cf866d00060044006841700ee01ec6a9819f0b46022c0ff8e3f0496336c12480dd0f423a6c40c87af0b9209c41e98a331bce0754738408b819202fa03dcdfd1b3e094466d82451af638fc05d4077821601043538def1b3e37f46fb866d000600446ff84450bda01dc0ff8e3f00fe12146a9819f14fe336c05c80450116373c01781591b3e01148e08247003a378451982a316b221ec149912480ef37f4020810b0d4e367c6fb866d00ed01060858003002200346fe8df70aee367c336802f082e326c64f84270842033c6f3804100f607fc71f807f048a092c3018d5319b609240fe819f01ba43ac3cc8f110fd21c3c18980d711763804088c7b919cd035e6f08d531b820aa40ac8dcf058e424c5ac85990ac901ee06785771b3e19b420b80d71aa6067c2d1807b1af6087408881d515d5044610e824900f1035e0178c9b193e01240df90ef0b6601ac033847f08d60f9c0c78e5a8083379c6fe8df70aee367c336802f193232746ff869f0bda04446a9804103fe38fc06b81d51ce5035e03f8dff1b3e354c6fb819f019e00bc0ac8c9b193e373c06b8cdb04ba43ac67f88e1212610bc0fe8bd1095e239206bcdcf00fe033c6cf8c9b193e011412391c11bc228cc48a82a3003a2d6443d8f1105261812020c19f02a616742f6838b0aee19b4193834307ae0f2c41d883f10863a6c40b8553106a1edc06b817f0c7e1b7438285c704da0cd40208ff51f650446067802f1bfa01240df806b078e45cc2bb8343107e39dc088410b8006039e5fa8010818b011406240bf99b6092c6bd807b8be2411c7c2405b9022009c67340039bfa367c02d8def0cde0034696820f0b02105c03d8d53032602fc6ff80c919b6092c6bd85f10c3e20ec41f87a30f1e437c0018810819319bc62d826f1d46427a05fc193041e16047f8883b107e3a6c3c790bd0002204203dcdfd1b3e016c6f7866f1a5a083c2c0800d082e01ec128824519b635ec05dc5f11cd2231203dcdfd1b3e016c6f7866f1a5a083c3518077801a027c03d405b9bfa367c696820f0b0200440068417084e379c015805b1bee19b40d588110efe1e5425188431032427c31185c70d7e09d202dcd2d005637f46cf820f0b02326464e85bb00b2354c0c98811110e1dfc3c5879509ba3a6c3d1884305ea37fc02d8d7b04562bac86f833b03c2001403b8dce80b7113c0298c99193a092c66d803f21820cec0bd85a707c21fd440482ab0492378202cc049039a037a008cd9f001a333c02d8011017607fc0278def082e10ac3758de70322) (q (ReplayFast.packedGroup 6 0x18bc47d804305d6472c38d844f0302184c4a3893712124074381832302a220720c0c51f061e251c49b89090ce640743818180861f229c28f84e50a76207477f8b6d11350c363778db6861715b42ad86c505ef389c71140a18bca094c009801b057e028217ac9271c4e14e2178c5471c090bb602f82bd88ee0af2175c253153902de05b894285bf3d9c0a642cd84263452165cd6b00850b06452826711390aa61548e3f1ad2082c6dc426d84da14fa15fc05f08de0af63298444855b1394405917082473bec8b340eb80663a1443285be81d30d3c0c68f0c8087010c09b89968087010c54f81291671010e1568b3480131bf4270849505ae2c840a986e51c7a3e8c02185a901d203ac091800921810ad628f832106cd0ac68c58fa0855b051c4cb429984c20a6415042ab842208146b98d790dde35b2154ce3f040608446c242a7a06e0a9c69f820b1a010a9e10382131b09089e1138da71b5e19846d84227844e19ac3328db4844f089c6d442a19c1a19a43378e188533199c3388e10851f217c6c4428b846608c4166427f976217bc55b41ed84fe27c40f68a0a83e713ac0f9428582722a9a141cd4d197a06b46784281832a32da13acd391bae06b4668426d8a3a14b2135c6e912e9095e54881291321061e0c389b484a704e412980951369094e04a814904910946507812912f509264d8812912cd03f619c8a98815f03f419e8f391e7d00de02f80af006d07be35b81ee806f156c01b42358b860b746eb422986a24612113c65f1b55089626386e101c101360e4804c81db066407642218062455a0bccbef02f100560db801482631ef40984081837e020205cc0b904ad01060ed8040843715c41dd41a5834a1d62010c1a50041085e388900683eb159435041f385ce3dca07dc30d096e03ec175810683e3337c6d184a51b6d07be28f898a820f147c3f686bc816b0d8432c80b5020d079e19b8966831f2e5455d81f917610626309861915b1061e4d5817b83f2259a0bcc5cf1c5905de5498b0f160505ce83989e482e3300431d8ad282a33bfc0a8416d9c561f7c8a2412b8c26099c3b9812b0a0221320b5c6bf1715058633b844482a714ac36f8fc520c90546291886e822327d402a896282170b0450540d78b12035a043c43f010d040e470825c81ef01fc7ab40e78336067c6e440d79e56035a028c0511b2e36240dc8cbe81c707041fb802f2281035e6e18734819f08ec6ef4047808e21c2064c8c10232419a01bc56d0726195c01b40c39ada372c1048d18817f02fc65c8d48817f02fc0cb8fc31a3102fe6598195198902f605e80bf1b92065469340bf817e02f205dc0bb1bd502fe0d181991a3102f66a78cef035e352205dcd7104123492049c3db14d502460818132811739dc45e4081805e311203dc09f1cf901e6019809f1ce501de266851880c71e8c7be405180a2332c0d98dc880a306dc0da8cc4809f083c6f8404d809200b40678062806f0e44226401587b60142008c3c707aa46b46f1400d82ba101430240038006004400a803702e608946678c831bee00340d28374801b000c00a8037001a05cc6678417085622dc3758de71bee06ec0e7821b0af600945d68d531b9e1f9c3f787f10076168c8be40378022000c00a8d2d006e064411c8d53033234bc6fb4041805a033408c4037802a0044001800d009a35ec11c8d531a5a089c11f8cdb118637dc2d180371e2e399a00ac011000600346fe80151bee01046968033044603dc0208d2d082e013c66782391aa6168c11181d11ce2379c0b88e010472354c1198d7b22fe336c73387990fd20442027c0411a5a088c20b82391aa601dc0278dee80ef105c21388d51bcd013e58088330fd22eb41e840418472354c0cc82391aa6168c1198d7b041217c442b82f6802b004400180150082354a026c00304660042020c5ab0d0237f445b8d2d046635ec2f88209009a06440cb8ccf047e336c41e87a7009e01046f3404f8056013a026c8b71a5a08cc6bd82090b561a0411f8cdb22361e2c3bd8167199e379c0ef804187e2178a00ac0110472000a008c003001a37fc00a801102e6333c0208df700ee354c0d2859d199e105c214842b1bde379c7b086650af601345d640778006005400881bb0dd501060018015002208946414011802a37fc0068d2d008237dc0088d53085210ac01b8def1bce1fbc33283d3106e038a01bc57d082e10a42158def1bce00ac18740119bfe01046fb8d2d0afa0054001800d082e00446bd8429085637bc6f3802b07a60e743f38817006d01066968041002a37fc001800d082e3b4c6a98077085210ac6f78de700f2333c0ef80cd21e645fc1be825e80f3161c015819700760f5478d90bc80ef000c00a868d008217f4793404f8f1e1e1a020c015044e000a00acdff000600346fe801503fe013c0208d7b0412125a020c1ff1eaa37f42f684171a5a05442c08231045a336c6a9803f0b4a01046fb865f0332453403c90bd1bce1e641c5882b0fd2204c30d88ab0d72128c13a40419a5a00b40668c9b193e08b46a985a50462336c01f822f1bc216042f68417193232740ef807702c2426c02088c1023237bc83386610862190442488470ea639dc41581830c360aac15682a900f63de46f3407b82a20e2c455839d1026137435d83c90dfe1aaa03bc5810bda01b46f38079084e) (ReplayFast.packedGroup 6 0x370a114c01310d5086e00985d4840b004c78641f780263caa0d6c0131e59068e00984048343004c2b9401d802600720c4c203073106066d7830d1b1905be109816f198e065465d416f835a065c6a5416b9c1635540d18dd282c309d40b081af036233220b0cf771a41013e0b08d27009e365a0b0c161041a084c6d741619a6e0844686415b9b1a056c6d740e782c2066c073819f042237520b0c1611aae06d46a54161842208146a2415b8346351a0a8c25302dd053e6958d3d0422344a091c1f70085042e26684d11d9902de14187f703420a02056c18915ca185456d409982161bcc04c845b13f9026637989fa812b026446d8095029e235c05b88fd015a22d40928b6311f102b60a788d7016e23f41988095026a22b427380ad024623e2056c135015902de0a788d7012a054405b88b482a3054404a40b7816e04d446888ad0a0a23e20a7c095029e22d40a8c12911e9053e47c809502ba057c18e813511fa22b437e84e722ce206c78a8f130452234204fc09f0085025604a88ee816f1b9c0ad815f06be04241684095812a04f40a180b7115a23e446b88f51fe604ec45a413d8e1a40d204ac099012a236a05bc09911b5025604a88ef11fa04ec13088b511ea1f6c0a188ac816b09cc021409591de025404c815d02b202840a1813b1cc2236c1698099029e12b444288fd11f222d447388ad2262235c77b834f11a20bcc0c88008812b025447780b50132050c09d88ad116a234446d88f9227e44c41a788d6816b23bc04c88db028602b647a82e51159028611586b50085025604c88db012a0b6447a409582ba05642c28043012a224a04cc0990142094c021856b02ba05642ae862f06fa1ad204cc77111ae028412980430ad605740ac855d02be026405683030612345c104862f060d02b63b888d70142017c12980430ad6157447c862f0c26450a04cc77111ae028402f809911f1028612980430ad605740ac855d11260a2435a80970c69026612980430ad605742ae8c62811b02340214061a0a6010a02fc05f22a62e8202fc05f156a04dc4d9405f82522ea201bc01302ba410200dc09711e1005e04a804280270e9c713805f006e006c0a381430026005c40380690ab6158c05085df0ada1b141c78e1f19aa38241ed889e803700dc02f801b00c211dc0b040618036156c2b480990c59006e01b846d0142018400d8fc080c301841b280a10e8e00dc236856d0ab61b1402f8f59015a02d44918925124e184429491c91bf60c8448140b5806e11b4050806106ca1d1c056838f239202d44a6893b129217041cb845f05e2380a05ac061071e02d419080b70c223d2c6f18397127102de2b6855b0d8a0e3c49b830f1bc902d6484890b07be241a056c55b006e017c7ac80610ada1b14498816b125e24b448e85c11bea0c848e4890480c300dc030891904a602b401b85690ab611b4176862e80c30184050803704a615a42ad862f08da02b2030c061239e245a050c2ed006d018601b805f057a018401b847901320bac4874099806e15a42ad809908d9018620b803700c2006c0508253015b11e454e401b8ab615a4316803700be0e3c00983930036443482484711c9a3d64222823f04963f7c0ec85608143245c488890d07be2452030c03700be131423b84450c7201840508743122e244448d890d1f6e201425340a180c2017c01b8477082e15b42ad86c5071e15a47048e170836388c31a8253127901861dc803780be0e4c03080a1015a00dc48c89171222243c35f88c9121a11cc03080371232245c48886bf015a243c2b6855b0d8a15a4316874f1e66245201bce27014202b401b80b50436060402f8653088a113c136881d1dfe1fec1c98473016e054438b85090dfa107409e8928830324bc09488b882a302d40508061015a017c3298445089e09b440f8829103a3bfc1c98473006e15b42ad86c51122010c13c81510e9204f609e8939119224920a8c60b0d3e36ec2dd8e0106da12d447b40b5806e02b405080b700c215b42ad86c500be0e3c2b4862d0e9e05444a38937061e24b427281291c12388c20d853b117e207c05a81351052252c8b788b282a301843a7855b015a15a431680370ada1b1402f839302a2389c6dd8e230cda184470f88a11f5e3f020b5c16b125d05460c08037015a05420c0c0610e9e156c05685690c5a00dc2b686c5118e0bda0a8c55b0ad218b42b686c504e609dc7ef888d114e22844d785c30c221afc70d4037814205444a4894d016e017c1c98571115200dc7d782f5129d054605689311276028402f839308e6249c71388c8827b028405b84e5088a113c29d881f1052207477f86d7200604f4464890706a6240209ec90306a623fa056c2bf0ad2156c04c80ac816f146c28f893a815b389c030874f0ada156c3628e230026156c04b809f00860b046dd828b1b0e08247438d42814324d44a288a31286017c1c98097016e24ac05684b10aa224841ef893e80c302840308097027a02da030c0a102a2250c03082530ada156c362805f0ad2158c17582bf0c5e472c235911082a3251412980430c26186449f82bf1255028612988fb014205440c08097118d06060a882530ad2156c050862f0ae20c2c01b874482a3094c05088fb008605443a285690ab618bc2b686c503020bda187c673128d060630988a482a3094c2b4855b0142)))) (q (q (ReplayFast.packedGroup 6 0x4a40b880f50caa206c7328efd0f7a2daa0b8c0e10252143452a40e1956e055c0b886510f7a1cac55284c70dc20ab407085fe82e3055c5538171012e259a0b8d171103a3bfc556830506f9055e0978ab882ab147484841538cca0db2095c025034903be015878681d3057407440d7864e094a064c15f0d620682061c19f02a902be192812a80f30784064400989c201e416b80af071a055c00440799c7a141c0a9405b8a6e016c09d814702f626d202dc14302760034556800d00b62e2c19b8b9108263d4c5c9405b801a2e4409d800d155a050c00682b1149500360a4838b012e26d4006805b013e0b9436a813b00f2232c4b34079864a26da006c00d1371016e0a1809712a9003651b84f509021cfc7dd9055001a01e404e805b0aae0eca03cc4810e7e28dc27a800d098614bc76a805b812a194413e86a301ae1a92006c079001a13b40a4813b00b6025c0c5405b801a13cc04b806f098e052439f9151225e3c7417d86cd00b60e5a03dc9b712aa259c4d390711369016e6e7871f018609e2006c09f22ba027c0a3852f001a126c25783ab228e3fbc194400d828e0034037809f027628dc0a4805b0c5205c436486cd00f603bc6628dcd12be1afc4da418b936e26bc4aa8967134e26d464389b882e3052417e405b801a027c04e813b146e051c0a483b305fa016a061c0c3073e279a061c3250646272202dc6c90d9a01ec02d8325134d016e0378dc7198a37340c58ce2801b027c09d8f0b146e12040a381490a5e233c1478171001a016c1d082eb05fa030c366807b01df1b241d340c38d9a030a03dcb7d15722bec52b8baf05922eca02dc149013e14bc2408f0b119e0a3c0b8800d00f6098409d8a3700b62df455c8a57175e1f6c5d9407b8a5e12041d082eb01de0282006c1710a5e120478588cf051e027c04781490d2e175c2e8807b014200340ae851905ba081417d826d136d05c629784811e16233c147809f0a2610b417581710d2e08be0fa8c350413311c1088c3a83eb07d41068213190907d6649820f18fd05c6047809d0942027c29784811e16233c1478513085a0bac0fa815d003a132c2018c05009205c20facd5f000e324c1048c3a82e3144c24084cb088e027c21682eb074a127c26683c7027628dc0a4865d072607d411985b9045e09d41c78171075a30946218c4b187610c418f8bdc875b0e7c6148c5714d6323a1cfc31f13b107d624081f487271204289842d074a127c467809f00b607d2147c3b50d120fec26583a084db016c240814316a60574297826d0d4203bc265849f07f60e942b2426d80f61b24366828f064a0e7c5ba814e81df01fc0ae86a10c060a8432683a108460e94136405b82760274240814316a63c2c51b815d0a5e08c4119827d045a08bc34b869101de0bf4366839300b60ca41d0c3ff07f63e3c269804680b701fc18e870f211a0c4c1d2805b0d8a0e841d3c325073e2dd468f43a19b9a37144ab8b0d20a241721cfc32504262dd46ec4393845e01fc0ae8229223e0634269839307f50e7616e851887270e940bbc00d065103be13e83c70cba1334265849f0b720fec1d2805b04ea1b141c7839d01de0e4c0cc8a6b02ee0c94614439398ba317c38a8c5681df1454289839301de323a1cecc4d188e1c5461d438f89961334267838f185630fc5358c58873325f408a8a1886eb0dd46d4439795de28bc57c8afb15e23fcc548434b872e0e641a58cb08733083c1088cb2872f330465a820d19990dd61098d0a8697084c65f42db85b60d2c1ba439580761e5c8c343939952329c28c40e98b5603a21bbc37709fe19ac337885086ef21cc43b88290fc612d43388376872300fc670438f9942328c26c4369935e27741cb89de85730da415c81b11a05096612c825a857306dc1b44259857209621c5c097134d0e0e4db89550a0a268a1bec01712cd0de64dc81e7134d0a863018116853336dc6d6866b1b65089e11382990cda0a821bac58f0d410db62bd83d30b3a0eda0d2c57b07b606920d1d09908f610341e185310346247a168c87f0f8a0b420ffc1ff22d10d9e0ff85ca81d707fc0754043a0f6010a129c25300850d8e0ff8fd086bf07fc2aa400b83fe002a07bc1ff01ed0d660ff8a78801b07fc00643518932010a1a7ca1d00850d260ff8484868707fc425433d83fe3ba219dc1ff23850ce60ff8f10866307fc8bf432983fe3b22098c1ff02610c9e0ff89ee863b07fc302430f83fe2192186c1ff20d50c2e0ff8fa6861307fc363430383fe225217bc1ff21f90bd60ff90f485e707fc73e42f183fe4002176c1ff20650bae0ff8e7085bb07fc73542db83fe3a1a10ec21d0085088e11180428137026c02142198432010a13cc279008507f60ff8632822f07fc0fe400981ea1bf427082d71ea22c843ff80090ef2045a16cc37d0add045e0ce811685a30cd48424273869e09cc1a78b648403001c1688203040230ea168cc7f040e30d2160caf715f204a454842bf8252259215ec2dd05b62a2a145c5b10881044608889908513372c3778df083030604144820b0eae2ca46c442899ace356c3778d6080c73a6c031428395662e9c19e8b56850337ac692820f1b2903a630181a08027004c07440d78026035a006c01300190246009809084ef004c52f427580261822059c013016509ce0098fbe84db004c7a2422b8026) (q (ReplayFast.packedGroup 6 0x12cc0a08253069607c4132800f12fd07c60f88cdf149e3632105c387014201fc129822f187209b2104c1db0409080634b81dd05a907d65858a77025228920f5c1c1051505fe34b886682e3006c02f414f80361d3a014c6b11c52027c8aa8097012a105c0508c39045e09d418983291382079c76c82770aea162c027801b021a342402f83d3044e19ac125824519be335c6878d470052066401f85a31e3605fa09fc6a1044e017a096c1710571043602f8201021a0e14104410d8402051409c8265029e095c13081f5014230e413a834502920e24096851710c2003c01680f706720d34206813f03cd003e09c81410292051413081f5014230e413a81fb03de403c8cb81e303d6091410681e7067227040078491021a086c3599068829f080409c8149028a2834135826103ea028461c827504020d140a48145029e103417c812d062608ac1c4414f84ca263413081f518720d140a781e7084223940968da0829f2814506826103ea028461c866f0ce2083422c804f0b5627c472d88cf041626bc72e8a0f0d7e053a100c225012e0802112c26103ea028461c807f04ea08941058a3b06ae3b2c4e884d30dc22cbc176427580fe09b616e8132841b19bc334820c844b0894100c20100bd08ae0fa80a11a0e082c136807104560de4112c147044909b6136827500bd09e618b839c84eb02840fa820b03ce01fc61c866f0ce219a4027820d0542092c2d58e5b10c2111c1de85e684db034c136807100be09944bf426d81a6341c0fa80a104160de4115c13b044b1d2c104c00304223d1a0fac1f5041108366fc820d1a75082e8b68302840b006c16a420184ce269a0f7c15902ba02820a7c14f041a37ea0f3c28106ea08441068d3280cf43a403341b980660d8a02dce931d9a157a006c13b001a14dc02d4173999e084c669405b92aa05cc02d83991729069664d8c4f042632b2049c1a3034a084c6698cdd1ab238740498e06835b109c01a8b54834b37f46fb8de71aa645ec66741a39a7234c46788cb722f634fa0d0c36119161cea07ac95501ea03e44b4407b82760d9417f807a803b011400e418f820a079c7d489b4831b0e1c001418b989e314428c417b80e205420bcc25302eb006c0fe417183721ce20a9c253070e054c00d814902ea33ec1008c3300be07f42148ecd09f219c433287450e5e13f40b88d9a82eb0804619833a82e3081c688415786b20a5a0a9c387014102ee24680ba82970fac4c6413f92e6116c4ba4047808e019a099c31d0a3104b654d85188177026405d812d0416084c67c412d9afe081c6994123805606bc0a9411f8d920a542ac811e822b27dc30c89ea81af184c3fc40c78bfa035a028c0510add010e57b8a9115da2bf482b8af88037031c021801b028e04dc5bb87851551031e0a2804280a31c0415440438086259c00d8139134d010e00d89a702921b0c4d8401b8036031c021805101c30d344b340518036031c0708051137226dc021853706ca04d44aa8655103e20a43a489b50daa1bd435b8d5d1ece0e8c4d689a908ae3022021c0c7003626dc28f80511372010c4d28f751369010e00d89ab136a006c02889b9136e1bf406380e1025245c44b3881d1dfe1c9c02140e180a2031c00d89b509ca0382083c09f1355041609a895481c326e44d18e6f136d02ce12280a080870d6c04a80430526026c05940c781c226c400dc13f020a04dc028801b14aa2adc5d8805b066e2e8c3698c3704fe025c440887517221ca48998639103604b40518baf0e4e0d4200dc137018e051c00d40c7827e04dc02884e502522aec50f86d5020e2ac40638aab012e2ab428e853d103e20a480886f4818f04dc1b28129027e0dcc0838ab1143e014455d86d509ca14dc08281151036207c5ef8f151052171455286f7152216ec1438ab90e923edc31c80c72051045604a8d9d08ba115c55681a3155d041e09f81370252287c0288abb1c5e207c414916f1571041609f813700a204140838ba7001a063a083c10500a204dc55d81291761041609b805b020a041c5288ab308222e8a083c105026e44740838a1f026e1c1c55b904b063e005a083c105025212a42ed4105826e2a9c0288b6f00b62d745b34051820e04dc083810500a2006a083c0511362041602880e18286003409d88e3028e04ec4b38147001a0d944da811513550146070813500a210e40708f6d02ae03840288365029604d429b8095020a0c8417e81711486041c30586b708fa19448b1813104f208ac350809f091239e46ae410582962692028c14b024626940bc832b01c205ec08481331f9628c40ab814b026a05c48b3881d1dfe147c04a83210e06290c78c81ef0c1604148b1818d046e090c26b8e45035a0284007859b22ba05d4040809f19c616fc6e38051094a2bd20bdc14b01c204d40918383134905e60ab814b024614840ab80e1026a05c48b388270fc60dc41b280e1026a05e408286cc82e3139c2728a5482af052c4db412381c204d40a589b70a6e0d9409182250df1048e070814b0a6e0d9437c86c9226e0d94373817902460c946ae8dcc81c314dc070414b8a6e04dc070c15701c204a40b8817b02960d945cb86f909a621144da417b8252052c4da809702f62e4481382cb06ae186422983251bbe1a3c6ee417b86662d6a0a5c14b02522dac4da8f3b027e29520b8c15701c2) (ReplayFast.packedGroup 6 0x65c12980230302043c8954011801636640088d29000a08dc6a88197004602cc0c081f51b96077410540119a52008c6f586391be234142be859d03620f74847400b83ce09840508d29035237ac3348005048604b2002cd2919b200146cc80a10016333401181a9005637ac2188669002209bc3d987af0f1e205c38490a8802336646f5866919b201fc31c8c93192e00e40fa8dcb00ae35441ca8a7f07ba0f542f58df11bc6045c00884230205015e6cc8deb0cd2336421886390166324c64b8057089611241e28517048209e419482b71bc61f2400a8df080af281c8828988807337ac3348431007204ca015ccd9000a36640058ccd1a5206a40118039014202cc015810f00ae1d843c68021015601063dd8de2805733640028d990016333469481a9004602840598955005602ac6f1858703ea372c10180051b3233640058ccd016602840558de3002a37c469481a9039601040ab898e808302cc32e8343070a37f2015c44f1b3206a401180b300421e4c3c687650f620ebc13783c70cba44a404f849080430b3c0b38df115fe378a005c01b0015004e0268dca801700b40028d9919b218e4059800b1bd610c43348a071c9e112c27d81ed078a050c034400b805a00146cc8d290c7202cc227800b032200840e68049039237c40148dcb0afa00ac04f82211bc6059c3ca881921920f1c009402b814201fc0598c93192e0a6c1208185138209b46ef8b5906260a7c6df40218016064400280a119b234a40598d51007e42f43cc878d004202ac2db8de28043113c05981671bc6109c1f68013a2521242005c02d000a366466c8d290166002c6a8803f032642f43cc878d0026059c6f183ed164e01ba009c005014201fc31c80b31926325c14d8421010e0972005c02d000a366469480b300b245046f883c707da15f40d590c91bc620cc015878d021a3892002ccd91a5202cc6498c97000a3334016800b043235d42a187a70f1e1d4c0098deb004201b40208d5100b2453c0268df107da372c2be8de3035e00ac712406d832207140654041a18a06647c48df080431a6c6fe4013800a333400582191aea33642a187ab0fb22c146f887a70ea61e3c0168d29016637f4009914f07e20082009ccd90c7202cc6498c971aa2097c86281951b960104460817f05763aba005c639000a3334103826119b234a40598c91192a0334104800b032207140ef8dcb1bd634146a88df114fe00fc2be85eb0be645345358d75042a13a437686ef07a60f3c0ae83670f5a1fcc6fd8de3003603cc152859700262d62005c005199a336469480b305ea03346f88191038a15f46a880a70016088403640a7832233646a88d29084e01b60368de2800b014c1038005199900860778de2800b34a40118cd9007202cc6fe8021038608140c880a7017600e4059822d1aa243143cf87650ede015c002810f024e053205dc023007202cc21784311bd61a6c0d6848f091a378c1e38417038d029e0c88d290046336401c80b31aea02ec20b80a7085e10c46f5869b084e123c6f183c7038f161c42740a780ea064469480230072029a05dccd91aea01d40c88d29004600e405d80a78722029c6a8876d038e1e3c7cf8df0817702cc217843101761a6c6f541c38166086404f8d750f5210bc2188deb0d361232010c0390166008410282191aea1ea42189128804302cc0a18955225233940898dcb03ba070c6f880211aa1082e1028207870e37f2101d0051aa107ee1f8817f1bf902ce06880b2819743146a840b39b3202cc6fc81710cd2032a073c2f30439032e0698dea8167032c6a880b301ce070474e40e79be2034c6f580e71b3102ce06580b31aa107d60898ce48197005c0658d9903cf006c08640cba346032a0f1c12b04dd032e6f881e3019633320f1c0d31bd600846724189833a060601d830082df06dc0d48df105e634a20adc1c91aa1055e34a8dfc825737c4095915f1bc504ce02b875f0eca3a6c3b488170f6a4314002864304e2354419b82411bbd04b66a882e1230d045615185a30af104461218d50818301140608b5e81d3313c1038c9a81cf19c40b840e59a82084c710401d805a01f400e40cd819a0812064cceb19da197c67440c782e229644d840ab884e00d418440a980563e7a043c8e10265001605480050155016e3a1805e80ab039c0ad4019814200cc18691a3003100a66cc8df10cce37e200cc18100320aac0c4828880331d5c10882031b05003e0078e29001e0e1c0148018809f26341a689648033094c1c3822f028a30e40a9827506260ca428c81fb028204e40a4838506fe003c35880f70696013c2c580c901d216c40f1825d010e079c02d8ee70222006405f816f00aa185c0fa405585ce015408a8d1c80b73974007404f801e05240a28253070e08bc61c815304ea0c4c19480f70696050409c83850d62013c89a812d00323b9c1c38253069604e40a483850d96162c027812d0581006608882bf01f9003e0a9800f02f2094c00c8313011e0c7200cc15704a6003c0bc8149070e006425080e5067a031c17c919b0272025c02d85330415055e129800f02f20e14047809d1d82042c00d815f02ad082e62080e1050507c676083131d99057e0af8293045209ca007c385070e0284129822f1872082c1898139028a05241948171136e184c00780f701c226c2007c1710036))) (q (q (ReplayFast.packedGroup 6 0x1d3406380010ca637e2009c68320f900460db81b500423332005cdf30e95001600f8dca8003000400880050166002c0dd820a800300046f58d51002636643348011000a18e402f803305b5004e00880b3041600440028013199a00046f581d31c6204aa009c011000a02cc0094011800a088c005cd990002014c6f5400180023334227800b0166009c6e5801122522634672811300462552008c01d016600444d340158166269a008c011000a18e400a8025005100560028015004b07046a880271b96000466680111b322bfc6f18ce5004a044c0c44015802236640138dcb06d6377c0008ccd001600140598df103d2093466c80151bc6109c1318d7500ea457c8524027800233340088d990016001431c802703ae06f40148d51230e3a6c3d781e2804f113c894800b016600744c182d3000233340088d99089e18e44c68027029a255409384e70a8220744138eff0fc60dc419582fb053a3e4c0158d51230e1e743eb802d06821c843e38992805b290c4c9402b856e090c45883071301009e00580b3004704d412b401d9bfa0e146e581410002333405981f512a900060088d99000a02cc017800104a60bdc6f8801d19b205040408d511bfa0e140138dca803b18e400280010166094c017807d037200748cf8139215d00760a08fc6800300140088639000207640148170800300746a8802b008a00446cc80231aea17cc002802f001618e405980c501be0f1c1f68df10052378c2bd80010186105c0dc401d800a0564008802300560074022802f1b32002c0598c93192e06fc0409141009a13dc07f83e71b9616d426c824d0586377c18a830706d62c0a015c011004635d4002802f1b32002c0598cd900ea46646a881bf2282038c1e383ed1be2378c2bd90c910621e8c1a490ca8047001410e8005005e00446cc82f71be2167401181d5037e372c6a8802719b200ac6fd80d910623a6c75f8a4c80570014017830c804f001406e87a1103203641868dfa8047456c002401383a2082a008c00b000a004c0e781d103a606ec6e58ccd1be2354401d801121ae1e7c3b280231bc60f6c8d58ce48047457c0024013840e001405982050445004611180048017001400581910166004a005c191000a36640058ccd036e05bc6f8821d069d002e00280331b32064431c80b3001602046a8819f1be2039c033400b800a0644005915d0439002e0088dcb023a06440598005006604646cc800b0c72324c64b8d75004637c40cf8d51009209642da40238022372c672811d032202cc00280330232183c6fd800b19b2324c64b858f05e601e42a18f7908d21e9c6f183c70115004600280331b32002c0c886390166324c64b81b50366066c6f88ccd1aa2039c04090e12282096c27b810107d20b1426c400b800a002c6668191016600446cc80138416088a008c191036e3a746f8400b800a06440058d99002600446f84013816606440178c05036a0082008ce9d0009002e10380cd044500166948005001600440118ccd008a06446498c9701be37c40cc81af00263542011c1a9032e00da010c11b1b95004664b8c93016600140058011014201f40108ccd03de00740118045048e377c0158d510b4a3664694809f0442378c2c381670f161e5474d88191d7e372c08d80c1078e0fdc8648df0804700b407b827506720c4c7688d93215e11ac06040218056354400280111b32002c69480b30046461c0108799004e1e34020402b800a004412180a0804300446cc800b1a52461c7678020802334a40088ccd0046002c00280b3046e354486b87990f1a00840208027884e00d41b14011800a011400580111be2077c06f4011800a00446e58207001634a40598dfd004e07fc11d81c51bbe35440be807d005a0a6c3cc84270f1a02a46f140279a5215f400281650f1608dc1188d5100c635d2008c2070016001469480b303b6082467280270022197411b82311aa235d40318f890f163cbc6f840119a52339401380b3040e08240058011078e0fdc6f8857d0b3a225a008c1db016603c2005c0051a5218e40598deb0016333402280110056015c10381db007208246728df11a0a009c2be859d1e5e1e5440c85c9078e0f4c03580311bc5015e002800b199a004402b815b000a37ac0058ccd002218e40158d990cd2028402c8d291be215f40f7801d005a01f40598c93192e046c7e383c701da0a6c20b919f04da00048578de31da20c4c194405983c2015e08d80b8805734a40158d990142064c088402b832234a401c8df1033200aa01ccd2919ca009c05982070412324c64b81fb1bc6161c016878100f20f1c6fe86971dba37ec7ff88bc802300146948dcb0022069c0ca80379b3200ae11b8d50802300140058ccd1b96011469480b31926325c67280270056020c02b80391f5600440b48dfb0aea161c6f183f1212e00c47e484ab006e03fc8338176807300141218d511a521e2c74d803880af18e402b402b9a523394013800b199a18e401580579a0a05c2015c0a1040e02cc01581df0f16081400840538cd205c201cc17d149900ae3d18e9b000a02cc6ba80a1040e08dc0ef8d51040a3df2008c1631a51002e0028d2900a6008c0058d99002200e411b802b1aa2372c05f81631a5200143c58e9b02fa033a01ccdeb0c7237c4682857d190100ae008800b1b32001469482371aa2) (ReplayFast.packedGroup 6 0xc9400540158666416a007cb85001e04a46528b80801f003c555401391320cbc09283210e060ad41348f3b1e5239943e680fb1df9003e09b89a8801b419416b80f905a1002e30c8000800f05140068007001e0524005911300361d12003c007001a0052003c00d04a6001c1538149001640844da8253000e0524005901f04f6004c2f3801f003a04a400c401f919e3b9c1d4830880333e347b780191c45007600680070292002c80f825304f608b40a08139003a0384559401d81ee02b405b8ddb19d6119c6694013801a001c0a4800b203e094c118827b045a08cc0a08139003e0c2407b8035016e068c04980fd15f2035c0b980c90252119c6ed400782f2003412981490016025400d835f00260084003401382f2094c76d8021002500561298381002a05e400d801c802b008c00a80251a59005600a8f46803b0e04129801d021a008e6cf80151b7100760a4800b06f6094c1c0821702720c2c21584b300e20b0400e817104ca1ff2010c00b0e1a008409c870f0e22144428a809d001a094c1c4814104f6007c16085e71db60a9c189822d058e02dc2d683f9008d0086005800d04a60c4416c401f80160d1400580130e1a008c288851502720034129838902820b040b0833118aa01bc3f288cf00420c4c163801f04fe2e8a010c2a704be0d7c72d401f80be0b1c11a85c30d92268470f4013801604e4006802700260d14005800d004e007c047809d07120c6418b828d005208b4010810b02be32240218c2f03e10086005800d004e0e2418c823304a608b40a08caf034a2704194802b07fe3e3c02583fb073609840a08417001a013c12980bd01ca00b44348d3f1a6a1984010402d842605ac70e8ddb0246381a015c141001a01bc05b804e8053002c0069021004f0dfc0078316802709ec12981e5071209042b74007881e159c2ab80070bfa32bc0d28276800f001c0098518804740840054021857a2d6200fc3471c9636041198388801b05440068345003d0036129800d04f60e24075803c801b003400fc149001500765cc834d1561003600d81490e8a00cc1c2838704a614cc3a0870d0632098c03f821f222621e48d1830f001a1cc40af8821067200740b88d5d053219bc736401d82e2357414c8e0f0cda384a006c00d084204fa00cc01d02e1002e129800b0042008c00c801f1a5a15bc6cf8ec1004b083c00040198046002c129817b0e023ab42ab836700322e8a011c00b04a60634010cb6706462e92005c2530042008c0a2801f0e0205c4309800b0646269200fc38704a6054c760801e8047008412980230646000a011cb5d050900860978502803f02841178c3904e900763098ba4802b0844166401398fa062a003c0e9000d00464b5816d12d1003629980770e7900163788f7e8003002c0008011001600141b28143000202cc00640058002197400580b3134e016c6fe4001800a002c0008df91bfa1ccc0a48746800b002c0a480151bfa002c0098143016601ec0008df90cb225540a4872f02e2002c09d91290a6e02cc002806113ae276400e896a800b002c6ef91290a6e00046fc80b304ce366411980050632275c4ec801d939e0b940fc845906ee27344e588cf1ab9004e00987471bf9004e0a4800a80231cfc6fe400b801637f41bf8ddf02720e146e580b3028225541c38d9904a60d9400880a1006633940898ccd05ee02046f880551aa2095408a867106c601f47e38deb08d642ba008c0b3001637f41bf8ddf070a372c1c38d9904a60d940008df90c06092c1228cd91aa200fc0cd82a321861e743cf87d70ede26c400880a5067e01cc17f8116802300046fc800b049633646fe837f1bbe0e1c6cc8365070a372c1228d5103360a8c861879d0f9604a4174400b8166269c0088d99001600046fc82670026194402f40139bfa006c3a64011801637f40008df901661a14102823d1bbe08cc0028127029a269c3a582ef1b0226ea002c0011bf202cc11f8cd9046635d403a82391aa200fc1028191150202942d1876d1be21d4c1008004801700046fc80b30026049c0058d99047a08fc11c82331bbe33646a88d75007e01d4052876d0ed61d4c3d2883d20b2153c0c1832d134d002e0098135001606446fe8011013e00046fc801d1be21e6c00f8ccd033a06a46a881eb1a51007e6fd80b300de0ec46f184830df626ba00ec0b3035606dc0cf801c802300046fc80b30d0a19f46cc8df1036e067c0d58011003b33346a880811a51004e0058dfd000237e4059814d00261a1433e8d99002237c2009cdfd0e96027c0008df90166004c6f586590131004e0008df9013e02cc5b0400b800237e46fe809f002637ac3418c930015004e0598013029a027c6fe80011bf2113c00e81ed029602644798659231100760598013029a027c6fe80011bf219f46f8801d01361e0c8908de3135e0da41e9896f13d627c464684bf01b627b200ec0011bf237f433e8df10cba02cc0a6810f078e007400f898d04d6019402e8ccc803f0f1c08780b3215a0194666805d025225cc2298970803b053452382571319004e04f8dfd000237e40468013003e00746f586830e99007e0008df9192610f200eccd9000237e4046809b016637f400e81ef1b3202443a6865d0cfa37c4851824f1aa1007634280b50295004e64980b31bfa027c0008df9192e021439780131bd6)) (q (ReplayFast.packedGroup 5 0x16016801906660024000802d05ae000c003810f01ea26dc4da86d900760044805828d055e1f0c42e8e35208a0012004c00312ce000401682d70006001c08780f513720cd44db906510fe1f14159887d1dfe1bf43ff86df1e120c94190800d00123e8c71e803f0a0204842de817104d2002c38b8611020d002e35482910f821d543ad879d01121b02000c02d136e2554000802100462552000c00312ce00040058023005a26dc0b8801313490006011801900360d3400082ca8017008c0a18007005a000c4db812912d200cc1564001805a26dc19281fd0016000430989fe8047050c4d84021831e26e200cc00312cd001e4da8003000e25540a18248802b00b44db80150031001e001810f007614dc4da802d05ca26dc4b38171002a061c00389af1aba321c4dc809f00220d4c6c0832504ce08cc1bb912c800f000c087803b12ce00b44db8015136a0ac44dc8011023e451a001c02d027626c40108023027a14dc0018007135d000e4db813512aa000c81289b4804704d44aa8003136e195440f88290a0a006c4ea89b5204a38d48938027135d008608289b9136e000c19a86df1e9a04ec4d840038006268a003c5350e1a44dc48f8607007a131c47481f68007000c7c980a3027604d40248955136205c44dc80071359000e7c980b10276216c01689b50042000c017809f004500be020870b0dce042408b8131005e068402840278d6e39e400740038062000c01380338d6e00ec27889af0d7e0942018c027136e1afc002d18b135d000e09d80050036000a002c01b026a00c4019802f000900ce08480431f261b9c0224031826a25541b08355005a00c41ad8361138e00b409a80470656255400d805f04d20dbc0f94027805a25fc17181708007009c001403185ca26047ad8994803b184c00e40198276259a00ac9b5028641c44aa4011936e00544da836106ba00c4195814312aa0d5c83885370286255407a8019135e13b4008401985ca00640fc8ff3015e027c4e640318286255400d8977142a3fcc1ab89d4802b00cc00d8031028625544da836106ba0d5c01a8039006e00540078e97224d00560a1895509e63a9453e8e7a80270054009400788b610dc40d8f36800b001c002404d800e053a025c007217d012600382de808f001c3784045800e3d92021c007115d01060038736807b001c37c403b800e053201cc007137900de00389c8806b001c4b64033800e279a018c00713c500be003874e805b001c4d3402b800e2df2014c00716f5009e003874c804b001c554402382e226c44db89ab06362692010c521136d007e1788170803b0c94000401992d2137c4b5400b83fa) (ReplayFast.packedGroup 4 0x400c80090026002c01b8003000e36a2000c0090026002c01b800f000a00040078011002e003400a4011801e004401b8013009a3852005c03100150036017800c803300b40064017804e003200ac015182900160268db880030004003800b001a00540048037006200146d48027001e2e9200ac033001700ac006801f0015003600a800d00390056007802302520082005c00b001a00d2005c00b007600e440e8eff0031002e01290d90052006c01c881b1e2a00ec0059065002e2ec2005c00b0076009400d8017002a2f02005c03b004a0134005803e802b00e440e87fb004e149400a803c807f00e440e87fb004e149400a8bb1007b142c5b1403b8252009600680250067006c0044019803200ca00fc537027600ea009c013003d00ee009804a807305540b84037802605d201ac01311e100ce83c81708063099c0b8402f88aa05c2016c45f02e1009e23081708047004c5c6402180262e4200ec0131559006e0098171003a19740fe400b9eba002a00cd0d50051005e165800b801a003c0058b66802b18440b8400b96d604a4553400180160002009c0970001004606a8000801f051c000400d826e0002005c475001d002600b8000800f034400040058c2a05c2001c0d30003001c4d18001021e000c00280150075))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24916 : (runProg 6 (evenMask 217) (s24916,get4 s24916 0) p24916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h78 h80 h87 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24916 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,(R (R Z4880 u8 8) u124 124),Z1096,Z1096⟩,⟨Z1887,(R Z5788 u126 126),Z1887,Z1887⟩,⟨(R u113 Z2719 113),(R (R Z7796 u64 64) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3885,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1237 87),Z5046,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2089,(R Z6460 u94 94),Z2089,Z2089⟩,Z2873⟩,⟨⟨(R u107 Z548 107),Z4492,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1467,(R Z5360 u124 124),Z1467,Z1467⟩,⟨(R u45 Z2301 45),(R Z7422 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3113 45)⟩,⟨⟨Z960,(R Z4788 u8 8),Z960,Z960⟩,⟨(R u80 Z1668 80),(R (R Z5620 u26 26) u90 90),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2529 49),Z7623,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u70 Z1131 70),Z4925,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1973 70),Z5903,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2759,(R Z7850 u64 64),Z2759,Z2759⟩⟩,⟨⟨(R u70 Z296 70),(R Z4020 u8 8),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1362,Z5213,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6610,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2889⟩,⟨⟨(R u45 Z631 45),Z4604,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1523,Z5404,Z1523,Z1523⟩,⟨(R u45 Z2334 45),(R Z7452 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3226⟩,⟨⟨Z997,(R (R Z4811 u8 8) u126 126),Z997,Z997⟩,⟨Z1756,(R (R Z5643 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u49 Z2578 49),Z7663,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1185 87),Z4962,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2032,Z6320,Z2032,Z2032⟩,(R Z2810 u23 23)⟩,⟨⟨(R u80 Z384 80),(R Z4244 u124 124),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1397,Z5260,Z1397,Z1397⟩,⟨(R u43 Z2225 43),Z6825,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2970 u26 26)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4698 u124 124),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R Z1598 u23 23),Z5473,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7487 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3299⟩,⟨⟨Z1019,(R Z4843 u8 8),Z1019,Z1019⟩,⟨(R u107 Z1819 107),(R Z5706 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2645,(R (R Z7704 u64 64) u94 94),Z2645,Z2645⟩,Z3561⟩⟩,⟨⟨⟨Z185,Z3860,Z185,Z185⟩,⟨Z1201,Z5002,Z1201,Z1201⟩,⟨Z2063,Z6402,Z2063,Z2063⟩,Z2843⟩,⟨⟨(R u1 Z411 1),(R (R Z4440 u26 26) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1430,(R Z5304 u124 124),Z1430,Z1430⟩,⟨(R u43 Z2246 43),(R (R Z7237 u64 64) u74 74),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z895,(R Z4746 u8 8),Z895,Z895⟩,⟨(R u87 Z1618 87),(R (R Z5599 u26 26) u90 90),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2512 113),Z7573,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3352⟩,⟨⟨Z1035,(R Z4863 u8 8),Z1035,Z1035⟩,⟨Z1862,(R Z5744 u124 124),Z1862,Z1862⟩,⟨(R Z2676 u124 124),(R (R Z7775 u64 64) u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1102,(R Z4893 u8 8),Z1102,Z1102⟩,⟨(R u45 Z1898 45),(R Z5816 u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2731,(R Z7832 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z3982 u8 8),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1247,Z5050,Z1247,Z1247⟩,⟨Z2097,(R Z6530 u64 64),Z2097,Z2097⟩,Z2877⟩,⟨⟨(R u107 Z557 107),Z4540,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1477,Z5373,Z1477,Z1477⟩,⟨(R u45 Z2309 45),Z7427,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z970,(R Z4792 u8 8),Z970,Z970⟩,⟨(R Z1673 u94 94),(R (R Z5624 u26 26) u90 90),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2549 113),(R Z7643 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1140 70),Z4933,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1985 70),(R Z6134 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2772⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R (R Z4044 u8 8) u126 126),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1371,(R (R Z5237 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2178,Z6676,Z2178,Z2178⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z746 u16 16),Z4620,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5414,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7457 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1001,(R (R (R Z4829 u8 8) u26 26) u90 90),Z1001,Z1001⟩,⟨Z1772,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1772,Z1772⟩,⟨(R u49 Z2591 49),Z7674,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3821,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1189 87),(R (R Z4982 u26 26) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2046,Z6336,Z2046,Z2046⟩,(R u87 Z2817 87)⟩,⟨⟨Z389,Z4356,Z389,Z389⟩,⟨Z1408,Z5267,Z1408,Z1408⟩,⟨(R u107 Z2230 107),(R Z6847 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4716 u126 126),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u87 Z1603 87),(R Z5485 u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2482 u110 110),(R Z7522 u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z1023,(R Z4849 u8 8),Z1023,Z1023⟩,⟨Z1838,Z5713,Z1838,Z1838⟩,⟨Z2651,(R Z7736 u94 94),Z2651,Z2651⟩,Z3581⟩⟩,⟨⟨⟨Z189,Z3866,Z189,Z189⟩,⟨Z1219,(R Z5010 u126 126),Z1219,Z1219⟩,⟨(R Z2075 u8 8),(R Z6414 u94 94),(R Z2075 u8 8),(R Z2075 u8 8)⟩,Z2850⟩,⟨⟨Z463,(R (R Z4447 u26 26) u90 90),Z463,Z463⟩,⟨(R Z1435 u26 26),(R Z5312 u126 126),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2250 43),(R (R Z7286 u64 64) u74 74),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z907 u26 26),(R Z4772 u8 8),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1627,(R (R Z5604 u26 26) u90 90),Z1627,Z1627⟩,⟨(R u113 Z2516 113),(R Z7577 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3382⟩,⟨⟨Z1040,(R Z4867 u8 8),Z1040,Z1040⟩,⟨Z1873,Z5749,Z1873,Z1873⟩,⟨(R Z2680 u124 124),(R Z7782 u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,(R Z4897 u8 8),Z1110,Z1110⟩,⟨(R u109 Z1930 109),Z5834,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2748,Z7837,Z2748,Z2748⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R (R Z3997 u8 8) u26 26) u90 90),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R Z1279 u26 26),(R (R Z5195 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2101,(R Z6585 u94 94),Z2101,Z2101⟩,Z2881⟩,⟨⟨Z568,Z4568,Z568,Z568⟩,⟨Z1507,Z5382,Z1507,Z1507⟩,⟨(R u109 Z2320 109),Z7431,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z989,(R (R Z4796 u8 8) u124 124),Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5629 u26 26) u90 90) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7652 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1177 87),Z4940,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2006,Z6298,Z2006,Z2006⟩,Z2783⟩,⟨⟨(R u87 Z340 87),Z4092,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1384,(R (R Z5241 u26 26) u90 90),Z1384,Z1384⟩,⟨(R (R Z2204 u74 74) u110 110),Z6781,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u80 Z755 80),(R Z4644 u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1576,(R (R Z5435 u26 26) u90 90),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7473 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3242⟩,⟨⟨Z1005,(R (R (R Z4833 u8 8) u26 26) u90 90),Z1005,Z1005⟩,⟨Z1780,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1780,Z1780⟩,⟨(R u113 Z2605 113),Z7679,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1193 87),(R (R Z4986 u26 26) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2050,(R Z6348 u64 64),Z2050,Z2050⟩,(R u87 Z2822 87)⟩,⟨⟨(R u80 (R u70 Z393 70) 80),(R (R Z4422 u26 26) u90 90),(R u80 (R u70 Z393 70) 80),(R u80 (R u70 Z393 70) 80)⟩,⟨Z1412,Z5273,Z1412,Z1412⟩,⟨(R u107 Z2236 107),(R Z6877 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2999⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4734 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1610,(R (R Z5587 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u49 Z2496 49),(R Z7535 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3317⟩,⟨⟨Z1027,(R Z4853 u8 8),Z1027,Z1027⟩,⟨Z1847,(R Z5723 u126 126),Z1847,Z1847⟩,⟨Z2660,Z7744,Z2660,Z2660⟩,Z3595⟩⟩,⟨⟨⟨Z193,Z3875,Z193,Z193⟩,⟨(R (R Z1226 u8 8) u23 23),Z5020,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2080,Z6426,Z2080,Z2080⟩,Z2859⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4452 u26 26) u90 90),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1456,(R (R Z5342 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u107 Z2272 107),(R Z7410 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z931 u90 90),(R Z4776 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5608 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),(R Z7599 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3412⟩,⟨⟨(R Z1064 u23 23),(R Z4871 u8 8),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1879,Z5767,Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z7787 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u70 Z1124 70),(R (R Z4902 u8 8) u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1949,(R (R Z5866 u124 124) u126 126),Z1949,Z1949⟩,⟨Z2754,Z7843,Z2754,Z2754⟩⟩,⟨⟨(R u70 Z289 70),(R Z4004 u8 8),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R Z1305 u90 90),Z5203,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6597 u64 64) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2885⟩,⟨⟨Z599,(R Z4584 u126 126),Z599,Z599⟩,⟨(R (R Z1516 u77 77) u94 94),Z5389,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z7444 u94 94),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,(R Z3180 u64 64)⟩,⟨⟨Z993,(R Z4804 u8 8),Z993,Z993⟩,⟨Z1748,(R (R Z5638 u26 26) u90 90),Z1748,Z1748⟩,⟨(R u113 Z2557 113),(R Z7656 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1181 87),Z4946,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2021,Z6312,Z2021,Z2021⟩,Z2787⟩,⟨⟨(R u70 Z380 70),Z4224,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1391,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1391,Z1391⟩,⟨(R u43 Z2218 43),(R Z6797 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2947⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4684 u124 124),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1584,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1584,Z1584⟩,⟨(R Z2456 u64 64),(R Z7482 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3261⟩,⟨⟨Z1009,(R (R (R Z4837 u8 8) u26 26) u90 90),Z1009,Z1009⟩,⟨(R u43 Z1789 43),(R Z5669 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R Z7684 u64 64),Z2626,Z2626⟩,Z3553⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3849,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1197 87),(R (R Z4990 u26 26) u90 90),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2055,Z6370,Z2055,Z2055⟩,(R u87 Z2833 87)⟩,⟨⟨(R u80 Z397 80),(R (R Z4428 u26 26) u90 90),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1420,Z5288,Z1420,Z1420⟩,⟨(R u107 Z2241 107),(R Z7141 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4741 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1614,(R (R Z5594 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u113 Z2508 113),(R Z7563 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3326⟩,⟨⟨Z1031,(R (R Z4857 u8 8) u126 126),Z1031,Z1031⟩,⟨Z1852,(R Z5730 u126 126),Z1852,Z1852⟩,⟨Z2667,Z7764,Z2667,Z2667⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3880,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1231 87),(R Z5034 u126 126),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2084,Z6442,Z2084,Z2084⟩,Z2869⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (R Z5349 u26 26) u90 90) u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R Z2294 u124 124),Z7417,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R Z3078 u64 64)⟩,⟨⟨Z936,(R (R Z4781 u8 8) u124 124),Z936,Z936⟩,⟨Z1656,(R (R Z5613 u26 26) u90 90),Z1656,Z1656⟩,⟨(R u49 Z2524 49),(R Z7603 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3432⟩,⟨⟨(R u87 Z1082 87),(R Z4875 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1883,(R Z5783 u124 124),Z1883,Z1883⟩,⟨(R u113 Z2712 113),(R Z7791 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1097,(R Z4882 u8 8),Z1097,Z1097⟩,⟨Z1888,Z5792,Z1888,Z1888⟩,⟨(R u113 Z2720 113),Z7818,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1240,Z5047,Z1240,Z1240⟩,⟨Z2092,Z6464,Z2092,Z2092⟩,Z2874⟩,⟨⟨(R u107 Z551 107),Z4520,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1468,Z5363,Z1468,Z1468⟩,⟨(R u45 Z2306 45),Z7424,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z962 u23 23),(R Z4789 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1669,(R (R Z5621 u26 26) u90 90),Z1669,Z1669⟩,⟨(R u49 Z2530 49),Z7628,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u70 Z1133 70),Z4927,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u70 Z1976 70),Z5978,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2760,(R Z7851 u64 64),Z2760,Z2760⟩⟩,⟨⟨Z300,(R Z4032 u8 8),Z300,Z300⟩,⟨Z1365,Z5214,Z1365,Z1365⟩,⟨Z2155,Z6612,Z2155,Z2155⟩,Z2890⟩,⟨⟨(R u45 Z633 45),Z4608,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1528,Z5408,Z1528,Z1528⟩,⟨(R u45 Z2335 45),(R Z7453 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3229⟩,⟨⟨Z998,(R (R (R Z4826 u8 8) u26 26) u90 90),Z998,Z998⟩,⟨Z1768,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1768,Z1768⟩,⟨(R u49 Z2579 49),Z7669,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1186 87),(R (R Z4979 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2038,Z6326,Z2038,Z2038⟩,(R Z2811 u23 23)⟩,⟨⟨Z385,(R Z4248 u126 126),Z385,Z385⟩,⟨Z1401,Z5261,Z1401,Z1401⟩,⟨(R u107 Z2226 107),(R Z6828 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4700 u124 124),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1599,Z5477,Z1599,Z1599⟩,⟨(R u80 Z2479 80),(R Z7488 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3310⟩,⟨⟨Z1020,(R Z4844 u8 8),Z1020,Z1020⟩,⟨(R u107 Z1827 107),Z5708,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2646,Z7708,Z2646,Z2646⟩,Z3572⟩⟩,⟨⟨⟨Z186,Z3861,Z186,Z186⟩,⟨Z1212,Z5004,Z1212,Z1212⟩,⟨Z2066,Z6404,Z2066,Z2066⟩,Z2844⟩,⟨⟨(R u1 Z414 1),(R (R Z4444 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1431,(R Z5307 u124 124),Z1431,Z1431⟩,⟨(R u43 Z2247 43),(R (R Z7248 u74 74) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z904 u26 26),(R (R Z4748 u8 8) u124 124),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1621,(R (R Z5600 u26 26) u90 90),Z1621,Z1621⟩,⟨(R u113 Z2513 113),Z7574,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3353⟩,⟨⟨Z1036,(R Z4864 u8 8),Z1036,Z1036⟩,⟨Z1866,(R Z5745 u126 126),Z1866,Z1866⟩,⟨Z2677,(R Z7778 u94 94),Z2677,Z2677⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1104,(R Z4894 u8 8),Z1104,Z1104⟩,⟨(R u45 Z1899 45),Z5828,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2734,Z7833,Z2734,Z2734⟩⟩,⟨⟨(R u70 Z276 70),(R Z3984 u8 8),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1253,(R Z5051 u124 124),Z1253,Z1253⟩,⟨Z2098,Z6552,Z2098,Z2098⟩,Z2878⟩,⟨⟨(R u107 Z558 107),(R Z4544 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1480,Z5378,Z1480,Z1480⟩,⟨(R u45 Z2310 45),Z7428,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u87 Z979 87),(R Z4793 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5626 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),Z7647,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1143 u94 94),(R Z4934 u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u70 Z1988 70),Z6138,(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2773⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R Z4048 u8 8),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1377,(R (R Z5238 u26 26) u90 90),Z1377,Z1377⟩,⟨Z2195,Z6682,Z2195,Z2195⟩,Z2916⟩,⟨⟨(R Z747 u16 16),Z4632,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1572,(R (R Z5432 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7459 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1002,(R (R (R Z4830 u8 8) u26 26) u90 90),Z1002,Z1002⟩,⟨Z1774,(R (R (R Z5648 u26 26) u90 90) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2602 113),Z7675,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1190 87),(R (R Z4983 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2047,Z6338,Z2047,Z2047⟩,Z2819⟩,⟨⟨(R u80 (R u70 Z390 70) 80),(R Z4360 u124 124),(R u80 (R u70 Z390 70) 80),(R u80 (R u70 Z390 70) 80)⟩,⟨Z1409,Z5269,Z1409,Z1409⟩,⟨(R u107 Z2232 107),(R Z6851 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u80 Z821 80),Z4720,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1605,Z5490,Z1605,Z1605⟩,⟨(R u49 Z2490 49),Z7527,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3314 u126 126)⟩,⟨⟨Z1024,(R Z4850 u8 8),Z1024,Z1024⟩,⟨Z1840,(R Z5714 u124 124),Z1840,Z1840⟩,⟨Z2652,(R Z7737 u94 94),Z2652,Z2652⟩,Z3585⟩⟩,⟨⟨⟨Z190,Z3868,Z190,Z190⟩,⟨(R (R Z1222 u8 8) u23 23),Z5011,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2076,(R Z6416 u94 94),Z2076,Z2076⟩,Z2852⟩,⟨⟨Z474,(R (R Z4448 u26 26) u90 90),Z474,Z474⟩,⟨(R Z1437 u26 26),(R (R Z5314 u26 26) u90 90),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2252 43),(R (R Z7289 u64 64) u74 74),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z908 u26 26),(R Z4773 u8 8),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1630,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1630,Z1630⟩,⟨(R u113 Z2517 113),Z7584,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3384⟩,⟨⟨Z1041,(R Z4868 u8 8),Z1041,Z1041⟩,⟨Z1875,Z5763,Z1875,Z1875⟩,⟨Z2681,(R Z7783 u94 94),Z2681,Z2681⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,(R (R Z4898 u8 8) u124 124),Z1113,Z1113⟩,⟨(R u109 Z1931 109),(R Z5844 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2749,Z7838,Z2749,Z2749⟩⟩,⟨⟨(R u70 Z285 70),(R (R (R Z3998 u8 8) u26 26) u90 90),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1292,Z5198,Z1292,Z1292⟩,⟨Z2102,(R Z6586 u94 94),Z2102,Z2102⟩,Z2882⟩,⟨⟨Z579,Z4572,Z579,Z579⟩,⟨Z1510,Z5384,Z1510,Z1510⟩,⟨(R u109 Z2322 109),Z7432,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3153 u126 126)⟩,⟨⟨Z990,(R (R Z4797 u8 8) u126 126),Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5630 u26 26) u90 90) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7653 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3794,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1178 87),Z4942,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2017,Z6300,Z2017,Z2017⟩,(R Z2784 u126 126)⟩,⟨⟨(R u87 Z343 87),Z4108,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1385,(R (R Z5242 u26 26) u90 90),Z1385,Z1385⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z6784 u94 94),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z776 u77 77),Z4648,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1578,(R (R Z5437 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7475,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3246⟩,⟨⟨Z1006,(R (R (R Z4834 u8 8) u26 26) u90 90),Z1006,Z1006⟩,⟨Z1781,(R (R (R Z5652 u26 26) u90 90) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2614 113),Z7680,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3547⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨(R u87 Z1194 87),(R (R Z4987 u26 26) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2051,Z6350,Z2051,Z2051⟩,(R u87 Z2823 87)⟩,⟨⟨(R u80 (R u70 Z394 70) 80),(R (R Z4423 u26 26) u90 90),(R u80 (R u70 Z394 70) 80),(R u80 (R u70 Z394 70) 80)⟩,⟨Z1413,(R Z5275 u126 126),Z1413,Z1413⟩,⟨(R u107 Z2238 107),(R Z6880 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4735 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1611,(R (R Z5588 u26 26) u90 90),Z1611,Z1611⟩,⟨(R u49 Z2505 49),(R (R Z7538 u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3322⟩,⟨⟨Z1028,(R Z4854 u8 8),Z1028,Z1028⟩,⟨Z1849,Z5724,Z1849,Z1849⟩,⟨Z2661,Z7755,Z2661,Z2661⟩,Z3601⟩⟩,⟨⟨⟨Z194,Z3876,Z194,Z194⟩,⟨(R u87 Z1228 87),Z5031,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2081,Z6430,Z2081,Z2081⟩,(R Z2861 u64 64)⟩,⟨⟨Z512,(R (R Z4456 u26 26) u90 90),Z512,Z512⟩,⟨(R Z1460 u90 90),(R (R Z5343 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2273 107),Z7411,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z932,(R Z4777 u8 8),Z932,Z932⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5609 u26 26) u90 90),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z7600 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3415⟩,⟨⟨(R Z1065 u23 23),(R Z4872 u8 8),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1880,(R Z5771 u124 124),Z1880,Z1880⟩,⟨(R u49 Z2694 49),(R Z7788 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,(R (R Z4903 u8 8) u126 126),Z1125,Z1125⟩,⟨Z1955,(R Z5867 u124 124),Z1955,Z1955⟩,⟨Z2755,Z7844,Z2755,Z2755⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4008 u8 8),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1306,Z5204,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6598 u64 64) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2886⟩,⟨⟨(R u80 Z608 80),Z4588,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R Z1517 u77 77) u94 94),Z5392,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 Z2330 45),Z7448,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z994,(R Z4805 u8 8),Z994,Z994⟩,⟨Z1749,(R (R Z5639 u26 26) u90 90),Z1749,Z1749⟩,⟨(R u113 Z2558 113),(R Z7657 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1182 87),(R Z4949 u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2022,(R Z6314 u94 94),Z2022,Z2022⟩,Z2792⟩,⟨⟨(R u80 (R u70 Z381 70) 80),Z4232,(R u80 (R u70 Z381 70) 80),(R u80 (R u70 Z381 70) 80)⟩,⟨Z1393,(R (R Z5246 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u43 Z2221 43),Z6802,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2952⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4688 u126 126),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1588,(R (R (R Z5441 u26 26) u90 90) u126 126),Z1588,Z1588⟩,⟨(R Z2457 u16 16),Z7483,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3262⟩,⟨⟨Z1016,(R Z4838 u8 8),Z1016,Z1016⟩,⟨Z1807,Z5682,Z1807,Z1807⟩,⟨Z2628,(R Z7687 u64 64),Z2628,Z2628⟩,Z3555⟩⟩,⟨⟨⟨Z165,Z3854,Z165,Z165⟩,⟨(R u87 Z1198 87),Z4992,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2057,Z6384,Z2057,Z2057⟩,Z2834⟩,⟨⟨Z398,(R (R Z4430 u26 26) u90 90),Z398,Z398⟩,⟨Z1421,(R Z5290 u126 126),Z1421,Z1421⟩,⟨(R u43 Z2243 43),(R (R Z7144 u64 64) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4742 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1615 87),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2509 113),Z7568,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3328⟩,⟨⟨Z1032,(R Z4858 u8 8),Z1032,Z1032⟩,⟨Z1853,Z5731,Z1853,Z1853⟩,⟨Z2670,(R Z7765 u64 64),Z2670,Z2670⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1232 87),Z5036,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2085,(R Z6446 u64 64),Z2085,Z2085⟩,Z2870⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1464 u124 124),(R (R (R Z5350 u26 26) u90 90) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2298 45),Z7418,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3105⟩,⟨⟨(R Z957 u23 23),(R (R Z4782 u8 8) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u80 Z1657 80),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2525 49),(R (R Z7604 u64 64) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3434⟩,⟨⟨(R u87 Z1083 87),(R Z4876 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1884,(R Z5784 u126 126),Z1884,Z1884⟩,⟨(R u113 Z2713 113),(R Z7792 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1099,(R Z4884 u8 8),Z1099,Z1099⟩,⟨Z1889,Z5802,Z1889,Z1889⟩,⟨(R u113 Z2725 113),(R Z7826 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3923 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1245,(R Z5048 u124 124),Z1245,Z1245⟩,⟨Z2093,Z6478,Z2093,Z2093⟩,Z2875⟩,⟨⟨(R u107 Z554 107),Z4524,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1469,Z5364,Z1469,Z1469⟩,⟨(R u45 Z2307 45),(R Z7425 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u87 Z967 87),(R Z4790 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u80 Z1670 80),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u49 Z2531 49),(R Z7629 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,Z4929,Z1134,Z1134⟩,⟨(R u70 Z1979 70),Z6110,(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2763⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4036 u8 8),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1368,(R (R Z5235 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2175,Z6658,Z2175,Z2175⟩,Z2891⟩,⟨⟨(R u45 Z634 45),(R Z4612 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1534,(R Z5409 u124 124),Z1534,Z1534⟩,⟨(R u45 Z2337 45),(R Z7455 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z999,(R (R (R Z4827 u8 8) u26 26) u90 90),Z999,Z999⟩,⟨Z1769,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1769,Z1769⟩,⟨(R u49 Z2588 49),(R Z7672 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1187 87),(R (R Z4980 u26 26) u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2043,Z6332,Z2043,Z2043⟩,(R Z2812 u23 23)⟩,⟨⟨Z386,Z4252,Z386,Z386⟩,⟨Z1404,Z5264,Z1404,Z1404⟩,⟨(R u107 Z2228 107),(R Z6839 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4704 u126 126),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u87 Z1600 87),Z5483,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u80 Z2480 80),(R Z7492 u94 94),(R u80 Z2480 80),(R u80 Z2480 80)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z1021,(R (R Z4846 u8 8) u124 124),Z1021,Z1021⟩,⟨(R u107 Z1828 107),Z5709,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2648,(R Z7733 u94 94),Z2648,Z2648⟩,Z3575⟩⟩,⟨⟨⟨Z187,Z3863,Z187,Z187⟩,⟨Z1214,Z5007,Z1214,Z1214⟩,⟨(R Z2072 u8 8),Z6406,(R Z2072 u8 8),(R Z2072 u8 8)⟩,Z2846⟩,⟨⟨(R u65 Z446 65),(R (R Z4445 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1432,(R Z5308 u126 126),Z1432,Z1432⟩,⟨(R u43 Z2248 43),(R (R Z7261 u74 74) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z905 u26 26),(R Z4768 u8 8),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1625,(R (R Z5602 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u113 Z2514 113),Z7575,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3357⟩,⟨⟨Z1037,(R (R Z4865 u8 8) u124 124),Z1037,Z1037⟩,⟨Z1869,(R Z5747 u124 124),Z1869,Z1869⟩,⟨(R Z2678 u124 124),(R Z7780 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1106,(R (R Z4895 u8 8) u124 124),Z1106,Z1106⟩,⟨(R u109 Z1918 109),(R Z5830 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2736,Z7834,Z2736,Z2736⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z3988 u8 8),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1254,(R Z5052 u126 126),Z1254,Z1254⟩,⟨Z2099,(R Z6572 u94 94),Z2099,Z2099⟩,Z2879⟩,⟨⟨Z559,Z4556,Z559,Z559⟩,⟨Z1489,(R Z5379 u124 124),Z1489,Z1489⟩,⟨(R u45 Z2311 45),Z7429,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u87 Z980 87),(R Z4794 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5627 u26 26) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2551 113),Z7648,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3773,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1175 87),Z4936,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1990 u110 110),(R Z6182 u74 74),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R Z2781 u126 126)⟩,⟨⟨Z335,(R (R Z4070 u26 26) u90 90),Z335,Z335⟩,⟨Z1378,(R (R Z5239 u26 26) u90 90),Z1378,Z1378⟩,⟨(R Z2202 u110 110),(R Z6698 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z748 u16 16),Z4636,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1573,(R (R Z5433 u26 26) u90 90),Z1573,Z1573⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7460 u64 64) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3238⟩,⟨⟨Z1003,(R (R (R Z4831 u8 8) u26 26) u90 90),Z1003,Z1003⟩,⟨Z1778,(R (R Z5649 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u113 Z2603 113),Z7676,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1191 87),(R (R Z4984 u26 26) u90 90),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2048,Z6342,Z2048,Z2048⟩,(R u87 Z2820 87)⟩,⟨⟨(R u70 Z391 70),Z4368,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1410,Z5270,Z1410,Z1410⟩,⟨(R u107 Z2233 107),(R Z6852 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u80 Z828 80),(R (R Z4724 u124 124) u126 126),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u87 Z1607 87),Z5499,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2491 49),(R Z7530 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3315 u124 124)⟩,⟨⟨Z1025,(R Z4851 u8 8),Z1025,Z1025⟩,⟨Z1841,(R Z5715 u126 126),Z1841,Z1841⟩,⟨Z2653,(R Z7739 u94 94),Z2653,Z2653⟩,Z3589⟩⟩,⟨⟨⟨Z191,Z3873,Z191,Z191⟩,⟨(R Z1223 u23 23),Z5013,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2077,Z6418,Z2077,Z2077⟩,Z2853⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4449 u26 26) u90 90),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1444,(R (R Z5340 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u107 Z2269 107),(R (R Z7291 u64 64) u74 74),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3061⟩,⟨⟨Z922,(R Z4774 u8 8),Z922,Z922⟩,⟨Z1636,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1636,Z1636⟩,⟨(R u113 Z2518 113),(R Z7588 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3385⟩,⟨⟨Z1042,(R Z4869 u8 8),Z1042,Z1042⟩,⟨Z1876,Z5764,Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R Z7784 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1119 u6 6),(R (R Z4899 u8 8) u126 126),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1939,(R Z5845 u126 126),Z1939,Z1939⟩,⟨Z2750,(R Z7839 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R (R (R Z3999 u8 8) u26 26) u90 90),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1293,Z5199,Z1293,Z1293⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6587 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2883⟩,⟨⟨(R Z588 u16 16),Z4576,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z5387 u124 124),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u109 Z2323 109),(R Z7433 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3176⟩,⟨⟨Z991,(R Z4798 u8 8),Z991,Z991⟩,⟨Z1731,(R (R Z5631 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R Z7654 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3795,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1179 87),Z4943,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2018,Z6302,Z2018,Z2018⟩,(R Z2785 u126 126)⟩,⟨⟨(R u87 Z346 87),(R (R Z4202 u26 26) u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1387,(R (R Z5243 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u43 Z2213 43),Z6789,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4676,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1579,(R (R Z5438 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7478 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3258⟩,⟨⟨Z1007,(R (R (R (R Z4835 u8 8) u26 26) u90 90) u124 124),Z1007,Z1007⟩,⟨Z1782,Z5653,Z1782,Z1782⟩,⟨(R u113 Z2616 113),Z7682,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3550⟩⟩,⟨⟨⟨Z161,Z3843,Z161,Z161⟩,⟨(R u87 Z1195 87),(R (R (R Z4988 u26 26) u90 90) u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2052,Z6364,Z2052,Z2052⟩,(R u87 Z2828 87)⟩,⟨⟨(R u70 Z395 70),(R (R Z4424 u26 26) u90 90),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1418,Z5276,Z1418,Z1418⟩,⟨(R u107 Z2239 107),(R Z6883 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4738 u8 8) u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1612 87),(R (R Z5592 u26 26) u90 90),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2506 113),Z7553,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3324⟩,⟨⟨Z1029,(R Z4855 u8 8),Z1029,Z1029⟩,⟨Z1850,Z5727,Z1850,Z1850⟩,⟨Z2664,Z7759,Z2664,Z2664⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3878,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1229 87),Z5032,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2082,Z6434,Z2082,Z2082⟩,Z2867⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5346 u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2275 107),Z7413,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z933 u90 90),(R Z4779 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5611 u26 26) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2522,(R Z7601 u94 94),Z2522,Z2522⟩,Z3417⟩,⟨⟨(R Z1068 u23 23),(R (R Z4873 u8 8) u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1881,Z5773,Z1881,Z1881⟩,⟨(R u49 Z2700 49),(R Z7789 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1127 70),Z4921,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1964,(R Z5870 u124 124),Z1964,Z1964⟩,⟨Z2756,(R Z7845 u64 64),Z2756,Z2756⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z4012 u8 8),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1360,(R Z5206 u126 126),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6599 u64 64) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2887⟩,⟨⟨Z611,Z4592,Z611,Z611⟩,⟨(R Z1518 u77 77),Z5393,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u45 Z2331 45),Z7449,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z995,(R Z4806 u8 8),Z995,Z995⟩,⟨Z1754,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R Z7658 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1183 87),Z4957,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2025,(R Z6316 u94 94),Z2025,Z2025⟩,Z2795⟩,⟨⟨(R u70 Z382 70),Z4236,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨(R u43 Z2222 43),(R Z6805 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2957⟩,⟨⟨(R u80 Z811 80),Z4692,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1591,(R (R Z5442 u26 26) u90 90),Z1591,Z1591⟩,⟨(R (R Z2458 u16 16) u64 64),Z7484,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3263⟩,⟨⟨Z1017,(R Z4839 u8 8),Z1017,Z1017⟩,⟨(R u107 Z1815 107),(R Z5699 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2633,(R Z7688 u94 94),Z2633,Z2633⟩,Z3557⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3858,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1199 87),Z4997,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2060,Z6386,Z2060,Z2060⟩,Z2840⟩,⟨⟨(R u80 Z399 80),(R (R Z4432 u26 26) u90 90),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1422,Z5291,Z1422,Z1422⟩,⟨(R u43 Z2244 43),(R Z7169 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4743 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1616 87),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2510 113),(R Z7569 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3339⟩,⟨⟨Z1033,(R Z4859 u8 8),Z1033,Z1033⟩,⟨Z1856,(R Z5736 u126 126),Z1856,Z1856⟩,⟨Z2673,(R Z7770 u94 94),Z2673,Z2673⟩,Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3882,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1234 87),Z5042,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2086,(R Z6448 u64 64),Z2086,Z2086⟩,Z2871⟩,⟨⟨(R u43 Z531 43),(R (R Z4466 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5351 u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2299 45),Z7419,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z958 u23 23),(R Z4783 u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u80 Z1659 80),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2526 49),Z7608,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3437⟩,⟨⟨Z1093,(R Z4878 u8 8),Z1093,Z1093⟩,⟨Z1885,Z5785,Z1885,Z1885⟩,⟨(R u113 Z2714 113),(R (R Z7793 u64 64) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3712,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1100,(R Z4885 u8 8),Z1100,Z1100⟩,⟨(R u45 Z1892 45),(R Z5812 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),(R Z7829 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3976 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1246,(R Z5049 u126 126),Z1246,Z1246⟩,⟨Z2094,Z6480,Z2094,Z2094⟩,Z2876⟩,⟨⟨(R u107 Z556 107),Z4532,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1471,Z5372,Z1471,Z1471⟩,⟨(R u45 Z2308 45),Z7426,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u87 Z968 87),(R Z4791 u8 8),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u80 Z1671 80),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u49 Z2532 49),(R Z7632 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u70 Z1137 70),Z4932,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1982 70),Z6118,(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2764⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z4040 u8 8) u124 124),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1369,(R (R Z5236 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2176,Z6674,Z2176,Z2176⟩,Z2892⟩,⟨⟨Z724,(R Z4616 u126 126),Z724,Z724⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5412 u124 124),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7456 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1000,(R (R (R Z4828 u8 8) u26 26) u90 90),Z1000,Z1000⟩,⟨Z1771,(R (R Z5646 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u49 Z2590 49),Z7673,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1188 87),(R (R Z4981 u26 26) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2044,Z6334,Z2044,Z2044⟩,Z2816⟩,⟨⟨(R u80 Z388 80),Z4340,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1407,(R Z5266 u126 126),Z1407,Z1407⟩,⟨(R u107 Z2229 107),Z6844,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4712 u124 124),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1602,Z5484,Z1602,Z1602⟩,⟨(R u80 Z2481 80),Z7508,(R u80 Z2481 80),(R u80 Z2481 80)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z1022,(R Z4848 u8 8),Z1022,Z1022⟩,⟨Z1837,Z5710,Z1837,Z1837⟩,⟨Z2650,(R Z7734 u94 94),Z2650,Z2650⟩,Z3578⟩⟩,⟨⟨⟨Z188,Z3864,Z188,Z188⟩,⟨Z1216,(R Z5009 u124 124),Z1216,Z1216⟩,⟨(R Z2074 u8 8),Z6410,(R Z2074 u8 8),(R Z2074 u8 8)⟩,Z2847⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z4446 u26 26) u90 90),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1433,Z5309,Z1433,Z1433⟩,⟨(R u43 Z2249 43),(R (R (R Z7264 u64 64) u74 74) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z906,(R (R (R Z4771 u8 8) u26 26) u90 90),Z906,Z906⟩,⟨Z1626,(R (R Z5603 u26 26) u90 90),Z1626,Z1626⟩,⟨(R u113 Z2515 113),Z7576,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3359⟩,⟨⟨Z1038,(R (R Z4866 u8 8) u126 126),Z1038,Z1038⟩,⟨Z1870,(R Z5748 u126 126),Z1870,Z1870⟩,⟨(R Z2679 u124 124),(R (R Z7781 u64 64) u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R (R Z4896 u8 8) u126 126),Z1108,Z1108⟩,⟨(R u109 Z1924 109),Z5831,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2742,Z7835,Z2742,Z2742⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z3992 u8 8),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1278 u26 26),Z5053,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2100,(R Z6582 u94 94),Z2100,Z2100⟩,Z2880⟩,⟨⟨Z565,Z4560,Z565,Z565⟩,⟨Z1490,Z5381,Z1490,Z1490⟩,⟨(R u45 Z2312 45),Z7430,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z986,(R Z4795 u8 8),Z986,Z986⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5628 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7651 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1176 87),(R (R Z4939 u26 26) u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1996,Z6296,Z1996,Z1996⟩,(R Z2782 u126 126)⟩,⟨⟨(R u87 Z336 87),(R (R Z4072 u26 26) u90 90),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1383,(R (R Z5240 u26 26) u90 90),Z1383,Z1383⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z6700 u64 64),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z749 u16 16),(R Z4640 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1575,(R (R Z5434 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7464,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3239⟩,⟨⟨Z1004,(R (R (R Z4832 u8 8) u26 26) u90 90),Z1004,Z1004⟩,⟨Z1779,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2604 113),Z7678,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1192 87),(R (R Z4985 u26 26) u90 90),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2049,(R Z6346 u64 64),Z2049,Z2049⟩,Z2821⟩,⟨⟨(R u70 Z392 70),(R (R Z4421 u26 26) u90 90),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1411,Z5272,Z1411,Z1411⟩,⟨(R u107 Z2234 107),(R (R Z6855 u64 64) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨Z830,(R Z4732 u126 126),Z830,Z830⟩,⟨(R u87 Z1609 87),(R Z5503 u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2495 49),(R Z7534 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z1026,(R Z4852 u8 8),Z1026,Z1026⟩,⟨Z1843,Z5716,Z1843,Z1843⟩,⟨Z2654,(R (R Z7740 u64 64) u94 94),Z2654,Z2654⟩,Z3591⟩⟩,⟨⟨⟨Z192,Z3874,Z192,Z192⟩,⟨(R (R Z1224 u8 8) u23 23),(R Z5018 u124 124),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2078,Z6422,Z2078,Z2078⟩,Z2856⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4450 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1447,(R (R Z5341 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u107 Z2270 107),(R Z7402 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3067⟩,⟨⟨(R Z930 u90 90),(R Z4775 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1647 u64 64),(R (R Z5607 u26 26) u90 90),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2519 113),Z7593,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3388⟩,⟨⟨(R Z1063 u23 23),(R Z4870 u8 8),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1877,(R Z5766 u126 126),Z1877,Z1877⟩,⟨(R u49 Z2687 49),(R (R Z7786 u64 64) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1122,(R Z4900 u8 8),Z1122,Z1122⟩,⟨Z1943,(R Z5864 u126 126),Z1943,Z1943⟩,⟨Z2751,(R Z7842 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (R (R Z4000 u8 8) u26 26) u90 90),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R Z1304 u90 90),Z5200,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6588 u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2884⟩,⟨⟨(R Z590 u16 16),(R Z4580 u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z5388 u126 126),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u109 Z2325 109),(R Z7435 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z992,(R (R (R Z4800 u8 8) u26 26) u90 90),Z992,Z992⟩,⟨Z1742,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1742,Z1742⟩,⟨(R u113 Z2556 113),(R Z7655 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1180 87),Z4944,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2020,Z6304,Z2020,Z2020⟩,(R Z2786 u126 126)⟩,⟨⟨Z348,(R (R Z4204 u26 26) u90 90),Z348,Z348⟩,⟨Z1388,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1388,Z1388⟩,⟨(R u43 Z2214 43),(R Z6792 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2946⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4680,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1582,(R (R Z5439 u26 26) u90 90),Z1582,Z1582⟩,⟨Z2435,Z7479,Z2435,Z2435⟩,Z3260⟩,⟨⟨Z1008,(R (R (R (R Z4836 u8 8) u26 26) u90 90) u126 126),Z1008,Z1008⟩,⟨Z1784,Z5655,Z1784,Z1784⟩,⟨(R u113 Z2617 113),Z7683,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3551⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3848,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1196 87),(R (R (R Z4989 u26 26) u90 90) u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2054,(R Z6366 u94 94),Z2054,Z2054⟩,(R u87 Z2831 87)⟩,⟨⟨(R u80 Z396 80),(R (R Z4426 u26 26) u90 90),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1419,Z5285,Z1419,Z1419⟩,⟨(R u107 Z2240 107),Z7114,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4739 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1613 87),(R (R Z5593 u26 26) u90 90),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2507 113),Z7557,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3325⟩,⟨⟨Z1030,(R (R Z4856 u8 8) u124 124),Z1030,Z1030⟩,⟨Z1851,Z5728,Z1851,Z1851⟩,⟨Z2666,(R Z7762 u64 64),Z2666,Z2666⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3879,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1230 87),(R Z5033 u124 124),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2083,Z6438,Z2083,Z2083⟩,Z2868⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5347 u26 26) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2277 107),(R Z7414 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z934 u90 90),(R Z4780 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5612 u26 26) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7602 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3418⟩,⟨⟨(R u87 Z1070 87),(R (R Z4874 u8 8) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1882,(R Z5780 u124 124),Z1882,Z1882⟩,⟨(R u113 Z2708 113),(R (R Z7790 u64 64) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨Z1128,(R (R Z4924 u26 26) u90 90),Z1128,Z1128⟩,⟨(R Z1967 u6 6),(R Z5871 u126 126),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2757,(R Z7848 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R Z4016 u8 8),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1361,(R (R Z5209 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6600 u64 64) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2888⟩,⟨⟨(R Z615 u74 74),Z4600,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1521,(R Z5395 u126 126),Z1521,Z1521⟩,⟨(R u45 Z2332 45),Z7451,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3184 u64 64)⟩,⟨⟨Z996,(R Z4809 u8 8),Z996,Z996⟩,⟨Z1755,(R (R Z5642 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u49 Z2577 49),(R (R Z7659 u64 64) u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1184 87),Z4958,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2026,Z6318,Z2026,Z2026⟩,(R Z2809 u23 23)⟩,⟨⟨(R u70 Z383 70),Z4240,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1395,(R Z5255 u124 124),Z1395,Z1395⟩,⟨(R u43 Z2224 43),(R Z6820 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2958⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4696,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨(R Z1593 u23 23),Z5460,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7485 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3298⟩,⟨⟨Z1018,(R Z4841 u8 8),Z1018,Z1018⟩,⟨(R u107 Z1818 107),(R Z5700 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2636,(R Z7701 u94 94),Z2636,Z2636⟩,Z3559⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3859,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1200 87),(R Z4999 u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2061,Z6394,Z2061,Z2061⟩,Z2841⟩,⟨⟨(R u1 Z408 1),(R (R Z4436 u26 26) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1423,Z5297,Z1423,Z1423⟩,⟨(R u43 Z2245 43),(R Z7234 u74 74),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4745 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1617,(R (R Z5598 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u113 Z2511 113),Z7572,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3351⟩,⟨⟨Z1034,(R Z4860 u8 8),Z1034,Z1034⟩,⟨Z1858,Z5737,Z1858,Z1858⟩,⟨(R Z2675 u124 124),(R Z7772 u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3883,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1236 87),Z5043,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2087,(R Z6458 u94 94),Z2087,Z2087⟩,Z2872⟩,⟨⟨(R u107 Z542 107),Z4480,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1466,Z5353,Z1466,Z1466⟩,⟨(R u45 Z2300 45),Z7420,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z959 u23 23),(R (R (R Z4786 u8 8) u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u80 Z1661 80),(R (R Z5616 u26 26) u90 90),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u49 Z2528 49),Z7619,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3439⟩,⟨⟨Z1095,(R Z4879 u8 8),Z1095,Z1095⟩,⟨Z1886,(R (R Z5786 u124 124) u126 126),Z1886,Z1886⟩,⟨(R u113 Z2718 113),(R (R Z7795 u64 64) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24916 ok24916)
