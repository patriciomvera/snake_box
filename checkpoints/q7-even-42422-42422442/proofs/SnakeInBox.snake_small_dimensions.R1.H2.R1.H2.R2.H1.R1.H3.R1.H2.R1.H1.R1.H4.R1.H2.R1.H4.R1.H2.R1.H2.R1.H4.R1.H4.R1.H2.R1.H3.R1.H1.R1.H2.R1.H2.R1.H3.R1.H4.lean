import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s36982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248919741) (lf 96766553096206) (lf 57349)) (node (lf 1466531) (lf 109964249595950) (lf 1153025969620500522) (lf 1466531)) (node (lf 855786745484361882) (lf 6715389548831227346974) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385289) (lf 8265060189303468556360) (lf 5973385289) (lf 5973385289))) (node (node (lf 92919001325703) (lf 3490079) (lf 6493992585651732906004) (lf 92919001325703)) (node (lf 90068884478223274941366282) (lf 1080976073842098252) (lf 8707908141265799938108) (lf 90068884478223274941366282)) (node (lf 112713432342661) (lf 819747494782418984) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 950362886608748582) (lf 1925315) (lf 1925315))) (node (node (lf 87420906365067) (lf 3391835) (lf 104465416306736) (lf 87420906365067)) (node (lf 61026049810447) (lf 7822239221555506102288) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 8265006130714777223212) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579047833768) (lf 6494001586253917896712) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14295408773) (lf 878304192119652376) (lf 8781442902787499622436) (lf 14295408773)) (node (lf 499749) (lf 7600833261072361553944) (lf 499749) (lf 499749)) (node (lf 123709085573325) (lf 7527136373262611120182) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419363565) (lf 6125057699778824273932) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1335443) (lf 2105593) (lf 8781388847497343172622) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1008906383028650038) (lf 8707664940288851722288) (lf 88859811120682653817520134)) (node (lf 35738356244535) (lf 7084369466302363254814) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885001) (lf 8855392030659290234956) (lf 16711885001) (lf 16711885001))) (node (node (lf 7379454317793767399558) (lf 3326251) (lf 7674638249566820237332) (lf 7379454317793767399558)) (node (lf 59926403964965) (lf 5829855753602429288464) (lf 1153055658179723332) (lf 59926403964965)) (node (lf 13490512007) (lf 7379535391378320605224) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 140751649865788) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898509) (lf 3309933) (lf 107764756545596) (lf 44531361898509)) (node (lf 62125695672361) (lf 7527172381168909221904) (lf 62125695672361) (lf 62125695672361)) (node (lf 130305886822541) (lf 9150593961442522431532) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148749317144652) (lf 1153018270757289992) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1253401) (lf 878296495940796446) (lf 1153024869706203172) (lf 1253401)) (node (lf 135802505322675) (lf 7084369463003828371480) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085524113) (lf 8855364996966898057270) (lf 123709085524113) (lf 123709085524113)) (node (lf 132506789224625) (lf 6567806579146423091212) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 10000375941) (lf 141303956119745) (lf 7674692289463813898254) (lf 10000375941)) (node (lf 2751782921) (lf 1080966176089964602) (lf 8781587024572645507120) (lf 2751782921)) (node (lf 105015911309471) (lf 8265006123018195828766) (lf 105015911309471) (lf 105015911309471)) (node (lf 14094516378) (lf 950356287794053132) (lf 14094516378) (lf 14094516378))) (node (node (lf 1155085) (lf 3506497) (lf 93469494558756) (lf 1155085)) (node (lf 97318390292621) (lf 7379409277394614468624) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 8265069178910537269288) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1152998479547695112) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697059465) (lf 3506553) (lf 129756331606096) (lf 114908697059465)) (node (lf 132503030833297) (lf 9150539902853831098384) (lf 132503030833297) (lf 132503030833297)) (node (lf 131405666967751) (lf 900825483422728238) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906676941) (lf 1153049057083326472) (lf 15906676941) (lf 15906676941))) (node (node (lf 1532059) (lf 1080953531370700830) (lf 8781713118765142343716) (lf 1532059)) (node (lf 3691323417) (lf 7527136356769936703512) (lf 3691323417) (lf 3691323417)) (node (lf 1744981) (lf 9150485882748046737466) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 7010609501709550452748) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 13355835527) (lf 3293453) (lf 1153049057485979662) (lf 13355835527)) (node (lf 97318121824393) (lf 1116998271643877440) (lf 1153025970157371442) (lf 97318121824393)) (node (lf 140750441922748) (lf 8855392005370522796062) (lf 140750441922748) (lf 140750441922748)) (node (lf 17181712600) (lf 14161362986) (lf 17181712600) (lf 17181712600))) (node (node (lf 11610988677) (lf 3490125) (lf 127554489745446) (lf 11610988677)) (node (lf 8707709976289488486564) (lf 7600833256674315042832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443753096) (lf 6863008545114027376684) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803303) (lf 103363220307976) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403094675) (lf 918823943845543952) (lf 6494019616045590200356) (lf 10403094675)) (node (lf 133602945163411) (lf 756688303369289752) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523123217) (lf 1080977167783411758) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946281) (lf 7674512144379207122956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960965571011592206) (lf 837764099630121004) (lf 8560081977201117233194) (lf 10551960965571011592206)) (node (lf 33539064487979) (lf 7822347312344609701912) (lf 33539064487979) (lf 33539064487979)) (node (lf 974919) (lf 7822338327135587500096) (lf 974919) (lf 974919)) (node (lf 2039929) (lf 8707908114877520871436) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1106053) (lf 17181802684) (lf 114358739402766) (lf 1106053)) (node (lf 95119098552453) (lf 123156241842222) (lf 9002893906963499352106) (lf 95119098552453)) (node (lf 4094124077) (lf 7527046288075924013086) (lf 4094124077) (lf 4094124077)) (node (lf 8120967257) (lf 8265069196502723313736) (lf 8120967257) (lf 8120967257))) (node (node (lf 92918464454789) (lf 3227941) (lf 9002749779680795328532) (lf 92918464454789)) (node (lf 837764100167843978) (lf 1080977173353726030) (lf 1153051259596275772) (lf 837764100167843978)) (node (lf 125908377247941) (lf 954855485616799784) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 950367285326413872) (lf 1597603) (lf 1597603))) (node (node (lf 113810124972175) (lf 3440993) (lf 129754184122416) (lf 113810124972175)) (node (lf 91277957943850287122169870) (lf 7379535378184181071888) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 7600959372857044434988) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742795) (lf 6494019600652427411464) (lf 7315742795) (lf 7315742795))) (node (node (lf 3691192343) (lf 918823944382414872) (lf 7674647265562168016932) (lf 3691192343)) (node (lf 958501) (lf 9150359763266782461976) (lf 958501) (lf 958501)) (node (lf 132505178595529) (lf 8855301946572114755638) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 6936714439023520940044) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 872488965) (lf 17249018097) (lf 1153014972625010702) (lf 872488965)) (node (lf 1035927981128999074) (lf 1116992774085738550) (lf 7674692308155511570480) (lf 1035927981128999074)) (node (lf 35738356211743) (lf 8855256897381701435422) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007709) (lf 9150666036628746534988) (lf 1007709) (lf 1007709))) (node (node (lf 2885787659) (lf 3506479) (lf 6936777493816350752788) (lf 2885787659)) (node (lf 33538393350181) (lf 6862873421732043227152) (lf 8781713142954398154832) (lf 33538393350181)) (node (lf 1646665) (lf 7600923341861002149928) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1062965524495695952) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175837705) (lf 3342703) (lf 130854501072956) (lf 26939175837705)) (node (lf 35737416572945) (lf 9150485859658302554128) (lf 35737416572945) (lf 35737416572945)) (node (lf 1062962225558880396) (lf 900819985864507438) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177963) (lf 8707709954294892953608) (lf 16175177963) (lf 16175177963))) (node (node (lf 119307280490633) (lf 878304192522305566) (lf 7674728330355460833316) (lf 119307280490633)) (node (lf 1107989974220161190) (lf 8264961083723387158552) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8265082710607389065360) (lf 9150593966940080570422) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8892402629997261095088) (lf 8707628891700623392780) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 1153024868229808142) (lf 13221666949)) (node (lf 26940786647049) (lf 900825489529700416) (lf 8781695110963702595632) (lf 26940786647049)) (node (lf 864796144299327646) (lf 7600959365160463040542) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 794719) (lf 1062965519932293132) (lf 794719) (lf 794719))) (node (node (lf 9887797121270329483274) (lf 3195205) (lf 104464611000356) (lf 9887797121270329483274)) (node (lf 130303739125925) (lf 9150296708473952649232) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 9150593959243499175976) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 6936615357632695353352) (lf 16577781927) (lf 16577781927))) (node (node (lf 114910844559501) (lf 3383707) (lf 129757942218856) (lf 114910844559501)) (node (lf 132504104607889) (lf 6346391613663047041048) (lf 132504104607889) (lf 132504104607889)) (node (lf 1071971074416656582) (lf 1008911876090232878) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1957999) (lf 6051171644292049518604) (lf 1957999) (lf 1957999))) (node (node (lf 12550627475) (lf 774711505823563816) (lf 7010555472807673069606) (lf 12550627475)) (node (lf 532505) (lf 8855301930079440338968) (lf 532505) (lf 532505)) (node (lf 102762974726248130400632852) (lf 8855392020763685584954) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 8707709956493916209164) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1122313) (lf 3375377) (lf 91269397528596) (lf 1122313)) (node (lf 128104984289445) (lf 927851487487967304) (lf 1153055656971763762) (lf 128104984289445)) (node (lf 581699) (lf 9150666011339979096094) (lf 581699) (lf 581699)) (node (lf 876647) (lf 14161674320) (lf 876647) (lf 876647))) (node (node (lf 1171471) (lf 3440975) (lf 96768432144426) (lf 1171471)) (node (lf 26941189349415) (lf 9150359758868735950864) (lf 26941189349415) (lf 26941189349415)) (node (lf 5167996939) (lf 8264961094718503436332) (lf 5167996939) (lf 5167996939)) (node (lf 136904835915945) (lf 129751499767816) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013756563) (lf 954870333050617872) (lf 7674611236765148987428) (lf 12013756563)) (node (lf 1089973376418857106) (lf 7379454317788934766616) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750395977) (lf 1117009263874179118) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 91268860657676) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86441664369572064459407374) (lf 864785690951942188) (lf 1153018273038991402) (lf 86441664369572064459407374)) (node (lf 94905178124558541550600218) (lf 8855392002071987912728) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777863) (lf 7822347334334842257472) (lf 1777863) (lf 1777863)) (node (lf 141303956300009) (lf 1153051256375050252) (lf 141303956300009) (lf 141303956300009))))) (node (node (node (node (lf 1597573) (lf 17249001663) (lf 134149948997646) (lf 1597573)) (node (lf 8412490009117514285188) (lf 136350381572142) (lf 1153035865225297962) (lf 8412490009117514285188)) (node (lf 12953559227) (lf 819741997224280094) (lf 12953559227) (lf 12953559227)) (node (lf 8120901657) (lf 9150539933640156676168) (lf 8120901657) (lf 8120901657))) (node (node (lf 92919001391241) (lf 3162407) (lf 6494019607249497178132) (lf 92919001391241)) (node (lf 1053944578863022218) (lf 1117009266760155220) (lf 1153035866567475262) (lf 1053944578863022218)) (node (lf 8412634141899923931268) (lf 6863008542915004121128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1071972721602969648) (lf 7852597349) (lf 7852597349))) (node (node (lf 7600770206283894702214) (lf 3539297) (lf 103366038880306) (lf 7600770206283894702214)) (node (lf 26941189365777) (lf 9150422809263519252496) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323595) (lf 7600977387255553949740) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 8560054936911655288840) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268893319) (lf 1008895936929988632) (lf 1153019372147982372) (lf 10268893319)) (node (lf 7852236821) (lf 900803493190025240) (lf 7852236821) (lf 7852236821)) (node (lf 132505178595473) (lf 7822320307239519846454) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419347177) (lf 8707601870102859120652) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 2483134469) (lf 17248821441) (lf 7674638246268285353998) (lf 2483134469)) (node (lf 1384489) (lf 900822190994817082) (lf 8707718983484380266544) (lf 1384489)) (node (lf 34638576082975) (lf 7527109338470707314718) (lf 34638576082975) (lf 34638576082975)) (node (lf 679963) (lf 9150666037728258162766) (lf 679963) (lf 679963))) (node (node (lf 11476770955) (lf 3309873) (lf 7674692292762348781588) (lf 11476770955)) (node (lf 59927477755949) (lf 7600743184681767469072) (lf 1153055660595642472) (lf 59927477755949)) (node (lf 57729259970569) (lf 9150449844055423057960) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 5239505895649074839560) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389073414974177288) (lf 3457393) (lf 129755123646526) (lf 10035389073414974177288)) (node (lf 91880723694654925561987088) (lf 8855355968876922372112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 61028197556295) (lf 1080963973643681838) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726061) (lf 8560145008904202862600) (lf 15906726061) (lf 15906726061))) (node (node (lf 972861642219094152) (lf 900827138461597726) (lf 8560226089090658467876) (lf 972861642219094152)) (node (lf 9076653868811560468630) (lf 7379535382582227583000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855446076609772716176) (lf 7600923351756606799930) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16443662515) (lf 6936768482219049484300) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 8781532962685419290638) (lf 2617319431)) (node (lf 57727112224777) (lf 927847087293972544) (lf 1153051258790969392) (lf 57727112224777)) (node (lf 4362592305) (lf 9150485867354883948574) (lf 4362592305) (lf 4362592305)) (node (lf 12986944728738600517712) (lf 950363984509779982) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743115) (lf 3293511) (lf 129753378816036) (lf 95117487743115)) (node (lf 97318390243469) (lf 8264898028930557345808) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668971721) (lf 864785690750468140) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642281) (lf 1152999579059339272) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674638247921714299016) (lf 878288798419763216) (lf 130857722298476) (lf 7674638247921714299016)) (node (lf 1080969475564863632) (lf 7379409281792660979736) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1071970524325265550) (lf 927851479636181038) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194347) (lf 7674485122781442850828) (lf 16175194347) (lf 16175194347))) (node (node (lf 12684845197) (lf 819747502097350696) (lf 1153024869840420902) (lf 12684845197)) (node (lf 991257) (lf 7822320290746845429784) (lf 991257) (lf 991257)) (node (lf 1098997070630109380) (lf 9150666026733141884986) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2040055) (lf 1153025967607234572) (lf 2040055) (lf 2040055)))) (node (node (node (lf 40134926082057) (lf 3490065) (lf 103364025614356) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 1008916280780783688) (lf 1153025970828460092) (lf 8560081976655523119240)) (node (lf 1613893) (lf 7084324435803647606824) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 16376291444) (lf 1990885) (lf 1990885))) (node (node (lf 43432789811215) (lf 3244369) (lf 107763548586026) (lf 43432789811215)) (node (lf 61026184060967) (lf 918813493921431568) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772278987) (lf 7822257251347178405932) (lf 15772278987) (lf 15772278987)) (node (lf 128108474212521) (lf 6272631650169745866760) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5704425491) (lf 1116999919636250640) (lf 1153014974101405732) (lf 5704425491)) (node (lf 417813) (lf 8855193843688383250456) (lf 417813) (lf 417813)) (node (lf 53331750395921) (lf 7084387493895012302902) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722499121) (lf 104463000387596) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 104464276177038) (lf 1008913530458210348) (lf 1153019372550635562) (lf 104464276177038)) (node (lf 103916399583387) (lf 9150666008041444212760) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023635) (lf 8265096213702441074752) (lf 2023635) (lf 2023635)) (node (lf 1153058410315284712) (lf 6493920524759159963662) (lf 1153058410315284712) (lf 1153058410315284712))))) (node (node (node (node (lf 1597575) (lf 17181884606) (lf 7010501416418004992014) (lf 1597575)) (node (lf 30239724216359) (lf 864791194952532022) (lf 1153051258388316202) (lf 30239724216359)) (node (lf 12953559213) (lf 918821190502826014) (lf 12953559213) (lf 12953559213)) (node (lf 14564368537) (lf 7822347340931912024140) (lf 14564368537) (lf 14564368537))) (node (node (lf 6198790635083801870468) (lf 3162411) (lf 9002776801278559600660) (lf 6198790635083801870468)) (node (lf 26941055131661) (lf 1117015863829921888) (lf 1153035866970128452) (lf 26941055131661)) (node (lf 5302198343) (lf 8264961092519480180776) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 950367286131720252) (lf 7315693605) (lf 7315693605))) (node (node (lf 927828394254614662) (lf 3309929) (lf 129754318340146) (lf 927828394254614662)) (node (lf 62126769446959) (lf 7822284257551779889168) (lf 62126769446959) (lf 62126769446959)) (node (lf 130305886871693) (lf 8265069181109560524844) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 7674638242969750470664) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546503) (lf 1116982327987077144) (lf 8560136017098110894116) (lf 10671546503)) (node (lf 4228309015) (lf 1008889885857529880) (lf 4228309015) (lf 4228309015)) (node (lf 132506252353741) (lf 7822338321638029361206) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347121) (lf 6936723446222775697420) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 9463472261) (lf 17248952545) (lf 7674647253467540111374) (lf 9463472261)) (node (lf 57727112241189) (lf 927848738104918074) (lf 9002893910262034235440) (lf 57727112241189)) (node (lf 12953575611) (lf 7379562407478526738462) (lf 12953575611) (lf 12953575611)) (node (lf 104576584825608356753915930) (lf 950362884595482632) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13624270987) (lf 3473723) (lf 1153049057888632852) (lf 13624270987)) (node (lf 59926403915789) (lf 9150269686876188377104) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877768) (lf 9150485872852442087464) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 6493884492663606050824) (lf 7449927719) (lf 7449927719))) (node (node (lf 79724190736521) (lf 3252619) (lf 129755526299716) (lf 79724190736521)) (node (lf 106114751766697) (lf 8855364976076177129488) (lf 106114751766697) (lf 106114751766697)) (node (lf 100949364644900102929432590) (lf 954865381221548078) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 8707745983091911983112) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3959676955) (lf 1008893184392323102) (lf 8707908128071660404772) (lf 3959676955)) (node (lf 991287) (lf 8264979098121896673304) (lf 991287) (lf 991287)) (node (lf 1745107) (lf 9150449853951027707962) (lf 1745107) (lf 1745107)) (node (lf 8121131093) (lf 9002803818478277361676) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 11208302727) (lf 3326217) (lf 8781587005880947834894) (lf 11208302727)) (node (lf 7046766601) (lf 1008911880586788928) (lf 7674692309255023198258) (lf 7046766601)) (node (lf 141300197744829) (lf 9150503881753393463326) (lf 141300197744829) (lf 141300197744829)) (node (lf 1585320401457315920) (lf 950357387842568212) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9731940485) (lf 3457353) (lf 93469628776486) (lf 9731940485)) (node (lf 103915460010125) (lf 6715389541134645952528) (lf 103915460010125) (lf 103915460010125)) (node (lf 7969930299079227113608) (lf 954857684640055340) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807456308923179341512744) (lf 90169080578056) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1204243) (lf 878304191582781456) (lf 17181868148) (lf 1204243)) (node (lf 3959873587) (lf 8264852997332330070040) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434573) (lf 927853678659469358) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943823) (lf 6051198665889813790732) (lf 16040943823) (lf 16040943823))) (node (node (lf 12617728140) (lf 1008913530189774888) (lf 6936768498711723900970) (lf 12617728140)) (node (lf 8120508441) (lf 7822338305145354944536) (lf 8120508441) (lf 8120508441)) (node (lf 729159) (lf 8265042170506912530496) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 8560226075896518934540) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 79791760605869319544422404) (lf 3359007) (lf 129752305074196) (lf 79791760605869319544422404)) (node (lf 32438747504683) (lf 954875282128011340) (lf 1153029269363392572) (lf 32438747504683)) (node (lf 97926681115941660810297348) (lf 7822194198753371848744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 950373881590972452) (lf 1990887) (lf 1990887))) (node (node (lf 43433863667727) (lf 3473749) (lf 134151828045866) (lf 43433863667727)) (node (lf 25841409253391) (lf 1116971880478523408) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 7379562415175108132908) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 8560027915313891016712) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14295408787) (lf 89620398587928) (lf 7231916400593078714404) (lf 14295408787)) (node (lf 7852236851) (lf 6862963498122637312024) (lf 7852236851) (lf 7852236851)) (node (lf 62127843385361) (lf 8264979114614571089974) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510795824) (lf 129751768203276) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 352291) (lf 102265520603182) (lf 8707709972986590625834) (lf 352291)) (node (lf 855787295844221098) (lf 7084306415907579953182) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 2023575) (lf 9150593972437638709312) (lf 2023575) (lf 2023575)) (node (lf 1153058410180968664) (lf 9002677718788222386190) (lf 1153058410180968664) (lf 1153058410180968664)))))) (node (node (node (node (node (lf 90117) (lf 16443613373) (lf 97866064740366) (lf 90117)) (node (lf 1351717) (lf 112163272884270) (lf 7674728333653995716650) (lf 1351717)) (node (lf 1548349) (lf 6862963501421172195358) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 8855355999663247949896) (lf 8120901717) (lf 8120901717))) (node (node (lf 110511187370119) (lf 3522847) (lf 6567779561946705330196) (lf 110511187370119)) (node (lf 102815948431499) (lf 1117004870861127756) (lf 1153049060572987452) (lf 102815948431499)) (node (lf 125908377215173) (lf 837761893560336424) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 140751649718314) (lf 1925283) (lf 1925283))) (node (node (lf 113809185431691) (lf 3318163) (lf 107763951239216) (lf 113809185431691)) (node (lf 34637770711055) (lf 8855256889685120040976) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132458639373) (lf 8855301941074556616748) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150666052578913616040) (lf 6936723444023752441864) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 954846693886673028) (lf 864780748853870616) (lf 9002803831672416895012) (lf 954846693886673028)) (node (lf 499733) (lf 7822194189957278826520) (lf 499733) (lf 499733)) (node (lf 132505178595533) (lf 7600923349557583544374) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107217) (lf 6272631652368769122316) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1597587) (lf 2105585) (lf 1153011674090078222) (lf 1597587)) (node (lf 100616656707719) (lf 1008913531129298998) (lf 1153019372953288752) (lf 100616656707719)) (node (lf 35738356244527) (lf 7379517371482252951582) (lf 35738356244527) (lf 35738356244527)) (node (lf 14564270233) (lf 9150539935839179931724) (lf 14564270233) (lf 14564270233))) (node (node (lf 7379454317793767399556) (lf 3391789) (lf 8707655917696434176020) (lf 7379454317793767399556)) (node (lf 33538124898317) (lf 6346364587667236257808) (lf 8707908152260916215888) (lf 33538124898317)) (node (lf 15503843527) (lf 7822257249148155150376) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 950373883335802942) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175854089) (lf 3342701) (lf 114361826410556) (lf 26939175854089)) (node (lf 35737416605713) (lf 7822320286348798918672) (lf 35737416605713) (lf 35737416605713)) (node (lf 1062963875027697860) (lf 9150666019036560490540) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429734148749317144620) (lf 7231970428395444469768) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1677910025) (lf 107212987285534) (lf 8707718976887310499876) (lf 1677910025)) (node (lf 105015642742935) (lf 7379517368183718068248) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178546321) (lf 8855392018564662329398) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419117745) (lf 6936741460621285212172) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 11074117765) (lf 141303419248833) (lf 8560136005003482988558) (lf 11074117765)) (node (lf 7046766631) (lf 1080971125435793466) (lf 9002947953457562779696) (lf 7046766631)) (node (lf 12819325111) (lf 8855301933377975222302) (lf 12819325111) (lf 12819325111)) (node (lf 6510321749) (lf 950357387305697292) (lf 6510321749) (lf 6510321749))) (node (node (lf 42334217707533) (lf 3522881) (lf 96768029491236) (lf 42334217707533)) (node (lf 130304007577771) (lf 7822131135164449013776) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614601) (lf 8265096200508301541416) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 78074452492296) (lf 16577847527) (lf 16577847527))) (node (node (lf 114910844559503) (lf 3187075) (lf 130855843250256) (lf 114910844559503)) (node (lf 106114751733905) (lf 8855446040869469945872) (lf 106114751733905) (lf 106114751733905)) (node (lf 131405666967695) (lf 918839882200645678) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676909) (lf 1153051256106614792) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671579283) (lf 1080971123556745246) (lf 9003074047650059616292) (lf 10671579283)) (node (lf 8120623145) (lf 7600923333064909127704) (lf 8120623145) (lf 8120623145)) (node (lf 64327135043605) (lf 7822338323837052616762) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 7231970430594467725324) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 11208417415) (lf 3162383) (lf 1153051256509267982) (lf 11208417415)) (node (lf 128104984289447) (lf 1116999922857476160) (lf 1153035865762168882) (lf 128104984289447)) (node (lf 1153027620231151792) (lf 9150539910550412492830) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17181712592) (lf 14161412144) (lf 17181712592) (lf 17181712592))) (node (node (lf 13758472325) (lf 3539277) (lf 129753513033766) (lf 13758472325)) (node (lf 8707709976289488486540) (lf 7822194185559232315408) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 7084369473998944649260) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 104462731952136) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013707411) (lf 918841536031588368) (lf 6567806592340562624548) (lf 12013707411)) (node (lf 837769598262853778) (lf 6715371531134182948888) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62128917192783) (lf 1117005965339246638) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 8707529812508821061644) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551960982613777399830) (lf 878304193461829676) (lf 8707655929791062081578) (lf 10551960982613777399830)) (node (lf 34638576115755) (lf 8265069170114444247064) (lf 34638576115755) (lf 34638576115755)) (node (lf 581655) (lf 8265060184905422045248) (lf 581655) (lf 581655)) (node (lf 8121131113) (lf 1153049057351761932) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 1138821) (lf 16376496316) (lf 127552879132686) (lf 1138821)) (node (lf 125905692598437) (lf 123158389325870) (lf 1153029268155433002) (lf 125905692598437)) (node (lf 4362575917) (lf 8264916051025648255006) (lf 4362575917) (lf 4362575917)) (node (lf 6510288921) (lf 8855365006862502707272) (lf 6510288921) (lf 6510288921))) (node (node (lf 110510650499205) (lf 3260709) (lf 1153011674492731412) (lf 110510650499205)) (node (lf 1053944578930204834) (lf 1117005970372755534) (lf 1153052359107919932) (lf 1053944578930204834)) (node (lf 117111747289221) (lf 1008898681950552104) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 950373882396278832) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113810124955787) (lf 3473761) (lf 130853695766576) (lf 113810124955787)) (node (lf 1450033) (lf 7822257235954015617040) (lf 1450033) (lf 1450033)) (node (lf 100344827885064449117683724) (lf 8265042159511796252716) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742763) (lf 6936741458422261956616) (lf 7315742763) (lf 7315742763))) (node (node (lf 3691241495) (lf 918841536568459288) (lf 8707664933691781955620) (lf 3691241495)) (node (lf 958485) (lf 819738698689396760) (lf 958485) (lf 958485)) (node (lf 114912858284177) (lf 9150449851752004452406) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192074417) (lf 7231862344203410636812) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1409359877) (lf 17249018081) (lf 6567833601843698991118) (lf 1409359877)) (node (lf 1035920284480454790) (lf 1116999922186387510) (lf 8707709976285125509168) (lf 1035920284480454790)) (node (lf 35738356146207) (lf 9150404802561591132190) (lf 35738356146207) (lf 35738356146207)) (node (lf 761883) (lf 8855392031758801862734) (lf 761883) (lf 761883))) (node (node (lf 2885804043) (lf 3522863) (lf 7674647256766074994708) (lf 2885804043)) (node (lf 26941055082509) (lf 7084234350616960499728) (lf 8781713156148537688168) (lf 26941055082509)) (node (lf 40136939708425) (lf 7822284270745919422504) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 140751650029648) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361882121) (lf 3375473) (lf 134153036005436) (lf 44531361882121)) (node (lf 62126769446953) (lf 7600977371862391160848) (lf 62126769446953) (lf 62126769446953)) (node (lf 1062963875027648652) (lf 918834384642424878) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057873101) (lf 8781496930589865377800) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84122707067016) (lf 864780749256523806) (lf 8560172045895129923620) (lf 84122707067016)) (node (lf 1107989974220161174) (lf 8855256894083166552088) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8855378520966094717072) (lf 9150666024534118629430) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818464107209818288) (lf 9002776796880513089548) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 13221798021) (lf 3293443) (lf 7674701296663068655630) (lf 13221798021)) (node (lf 57727649128485) (lf 900827140743299136) (lf 1153049059767681072) (lf 57727649128485)) (node (lf 1581121) (lf 7822320294045380313118) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 1098994316951322636) (lf 778319) (lf 778319))) (node (node (lf 9887797121270128132100) (lf 3227973) (lf 107763145932836) (lf 9887797121270128132100)) (node (lf 130304812884139) (lf 6715371526736136437776) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912455598217) (lf 9150666016837537234984) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 7674485120582419595272) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559497) (lf 734170311808974864) (lf 130857453863016) (lf 114910844559497)) (node (lf 864788446778294416) (lf 711652307095502872) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 936862535504150670) (lf 1080969471201902638) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856700463) (lf 6124958620587021942796) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12550627467) (lf 878296496611885096) (lf 8560081975002093977638) (lf 12550627467)) (node (lf 991297) (lf 9150449835259330035736) (lf 991297) (lf 991297)) (node (lf 134704738771141) (lf 9150539925943575281722) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147447) (lf 8781496932788888633356) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 22541666230281) (lf 3408145) (lf 93468420816916) (lf 22541666230281)) (node (lf 128104447385737) (lf 954873083104755784) (lf 7231979464182001549372) (lf 128104447385737)) (node (lf 1614019) (lf 774711497971826728) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 15570985064) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43431850270731) (lf 3457359) (lf 97867943788586) (lf 43431850270731)) (node (lf 61026184060971) (lf 819734300642885648) (lf 61026184060971) (lf 61026184060971)) (node (lf 13893214411) (lf 8855256905078282829868) (lf 13893214411) (lf 13893214411)) (node (lf 128108608430249) (lf 134149546344456) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7748434236364146507923) (lf 1008913528579162128) (lf 8560054952304818077732) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 7527028270378879615000) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843418185) (lf 1080987063388209198) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 93467883945996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 87421510402190) (lf 878307491996762156) (lf 6936777505910978658346) (lf 87421510402190)) (node (lf 105016045559987) (lf 9150539907251877609496) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023641) (lf 8265069192104676802624) (lf 2023641) (lf 2023641)) (node (lf 141303956283625) (lf 9003083041655174840332) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 1138823) (lf 17248936127) (lf 17181032462) (lf 1138823)) (node (lf 1026913085091496068) (lf 136352529055790) (lf 8707908131370195288106) (lf 1026913085091496068)) (node (lf 12685107373) (lf 837756396002197534) (lf 12685107373) (lf 12685107373)) (node (lf 15101272277) (lf 8855446071655795523656) (lf 15101272277) (lf 15101272277))) (node (node (lf 110511187435657) (lf 3211559) (lf 6567806583544469602324) (lf 110511187435657)) (node (lf 1417261) (lf 1117009268907638868) (lf 1153049060707205182) (lf 1417261)) (node (lf 8412670170696942895236) (lf 7084369471799921393704) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1098994319367241776) (lf 7047258181) (lf 7047258181))) (node (node (lf 927820697673220230) (lf 3162467) (lf 104465550524466) (lf 927820697673220230)) (node (lf 62125695688749) (lf 7379562399781945344016) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724082829) (lf 7822338316140471222316) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 8707628889501600137224) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282175639) (lf 1008913529116033048) (lf 7010609514903689986084) (lf 12282175639)) (node (lf 7852040213) (lf 918817891967942680) (lf 7852040213) (lf 7852040213)) (node (lf 123709085556937) (lf 8265042165009354391606) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 8781388846397831544844) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4630618117) (lf 17249018097) (lf 8707655914397899292686) (lf 4630618117)) (node (lf 26940786663461) (lf 900827140340645946) (lf 7674728336952530599984) (lf 26940786663461)) (node (lf 34638307647519) (lf 7822257243650597011486) (lf 34638307647519) (lf 34638307647519)) (node (lf 1007691) (lf 9150593983432754987092) (lf 1007691) (lf 1007691))) (node (node (lf 13624254603) (lf 3359035) (lf 9002857866071852417044) (lf 13624254603)) (node (lf 59926672416781) (lf 7822104113566684741648) (lf 9003083094431732973676) (lf 59926672416781)) (node (lf 57729796874249) (lf 7527172394363048755240) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090457605750796) (lf 3482023) (lf 17181425726) (lf 10035389090457605750796)) (node (lf 91882494649641645491191848) (lf 9150503874056812068880) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 100949364644900102929465414) (lf 864793387331960878) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307900154029) (lf 1153025967338799112) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118757524684936) (lf 918841536971112478) (lf 8707800041680603316260) (lf 118757524684936)) (node (lf 532535) (lf 7527109335172172431384) (lf 532535) (lf 532535)) (node (lf 696403) (lf 7822284280641524072506) (lf 696403) (lf 696403)) (node (lf 16577880243) (lf 7674638245168773726220) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2617368583) (lf 3211529) (lf 9002893891570336563214) (lf 2617368583)) (node (lf 3288670217) (lf 927848738507571264) (lf 1153052358302613552) (lf 3288670217)) (node (lf 4362575921) (lf 7600977379558972555294) (lf 4362575921) (lf 4362575921)) (node (lf 12986944728738600517712) (lf 950373880114577422) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787531) (lf 3375433) (lf 130852890460196) (lf 112709673787531)) (node (lf 130304007577765) (lf 8855193839290336739344) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311039013001) (lf 900814488306303020) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129453998121) (lf 81372987424776) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 936845489248256140) (lf 878296495001272336) (lf 134156257230956) (lf 936845489248256140)) (node (lf 1080969475564830864) (lf 7526983234382605828120) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1712209) (lf 1008916274136809518) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 8781289767206029213708) (lf 16175194343) (lf 16175194343))) (node (node (lf 12684796045) (lf 864783498371137576) (lf 1153049059096592422) (lf 12684796045)) (node (lf 4362412057) (lf 8265042148516679974936) (lf 4362412057) (lf 4362412057)) (node (lf 972894631594852500) (lf 7527172407557188288576) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130791) (lf 7674728317161321299980) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 79790579942186610048679940) (lf 3522833) (lf 107762072190996) (lf 79790579942186610048679940)) (node (lf 1044928033423917192) (lf 1080973874818842696) (lf 7674728343549600366652) (lf 1044928033423917192)) (node (lf 46734412161093) (lf 7379472340983537303592) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 2097363) (lf 1876163) (lf 1876163))) (node (node (lf 43433863553039) (lf 3375445) (lf 114360618450986) (lf 43433863553039)) (node (lf 34637904994319) (lf 954842291477266448) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893197963) (lf 8264979109117012951084) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803273) (lf 6493992579054663139336) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5704458261) (lf 878288798956634136) (lf 6567833613938326896676) (lf 5704458261)) (node (lf 958515) (lf 9150341748868272947224) (lf 958515) (lf 958515)) (node (lf 62127843418129) (lf 7379535399074901999670) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 107761535320076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 855771350710796430) (lf 1116987276527599660) (lf 7231970447087142141994) (lf 855771350710796430)) (node (lf 105015911276715) (lf 6346436652957855711262) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728663) (lf 8855392024062220468288) (lf 1728663) (lf 1728663)) (node (lf 1153058410315284696) (lf 6567707501054132387854) (lf 1153058410315284696) (lf 1153058410315284696))))) (node (node (node (node (lf 1204363) (lf 17181819070) (lf 7231862345302922264590) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 878307492667850806) (lf 1153055656434892842) (lf 88858040197222780681601030)) (node (lf 1581245) (lf 954849988058660894) (lf 1581245) (lf 1581245)) (node (lf 15101272265) (lf 8265069198701746569292) (lf 15101272265) (lf 15101272265))) (node (node (lf 7379382255801213173892) (lf 3195179) (lf 1153014973027663892) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 1117015865977405536) (lf 8707908145663846449220) (lf 59926672416811)) (node (lf 98531217785703672605851654) (lf 8855256902879259574312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 950373883201585212) (lf 7852564549) (lf 7852564549))) (node (node (lf 1187857) (lf 3342697) (lf 134152364916786) (lf 1187857)) (node (lf 62125695688721) (lf 8265006115321614434320) (lf 62125695688721) (lf 62125695688721)) (node (lf 130306155323589) (lf 8855392013067104190508) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071986469458493610) (lf 8560081958509419560968) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12282224791) (lf 1116999920173121560) (lf 8707709969688055742500) (lf 12282224791)) (node (lf 34638307680295) (lf 1080947480969199640) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556881) (lf 8265060179407863906358) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 8707610877302113878028) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 10000343173) (lf 17248952513) (lf 9002812826777043746830) (lf 10000343173)) (node (lf 3288670247) (lf 954865386523361338) (lf 1153029268558086192) (lf 3288670247)) (node (lf 106115691372703) (lf 7527136360068471586846) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 950340894631034892) (lf 1728715) (lf 1728715))) (node (node (lf 11476885643) (lf 3277117) (lf 8781713109969049321492) (lf 11476885643)) (node (lf 59927477723149) (lf 6346391609265000529936) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135754527527676485861384) (lf 7600977385056530694184) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 6936606350433440595976) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316511015053) (lf 3408249) (lf 134153572876356) (lf 97316511015053)) (node (lf 97318390276241) (lf 9150512881256066826256) (lf 97318390276241) (lf 97318390276241)) (node (lf 100949364644899552838074382) (lf 1008908577555300398) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177933) (lf 1153029265873731592) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302683) (lf 1008895937332641822) (lf 8781695104366632828964) (lf 1302683)) (node (lf 4362526761) (lf 8855274908481676066840) (lf 4362526761) (lf 4362526761)) (node (lf 1728707) (lf 7600959380553625829434) (lf 1728707) (lf 1728707)) (node (lf 16712114419) (lf 1153018271025725452) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 9002947934765865107470) (lf 13355786375)) (node (lf 97318121824421) (lf 1008913531800387648) (lf 8781496953679609561138) (lf 97318121824421)) (node (lf 141300197744817) (lf 8265069173412979130398) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 950362885400789012) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11611021453) (lf 3375437) (lf 96768163708966) (lf 11611021453)) (node (lf 130304812884133) (lf 6862963493724590800912) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 1008900880973807660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751456828358694338600) (lf 91268592222216) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3422724115) (lf 864780748316999696) (lf 6494001601647080685604) (lf 3422724115)) (node (lf 63225610002451) (lf 8855148807692109463576) (lf 63225610002451) (lf 63225610002451)) (node (lf 44535523155985) (lf 954875276826345518) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 6272559594774731063308) (lf 16040911055) (lf 16040911055))) (node (node (lf 103364428988556) (lf 107213926809644) (lf 7010555475006696325162) (lf 103364428988556)) (node (lf 1531963) (lf 8265060162915189489688) (lf 1531963) (lf 1531963)) (node (lf 729111) (lf 8855337980866691924032) (lf 729111) (lf 729111)) (node (lf 2023655) (lf 8707800028486463782924) (lf 2023655) (lf 2023655)))) (node (node (node (lf 84122371432583) (lf 3408159) (lf 134150351650836) (lf 84122371432583)) (node (lf 25841543503883) (lf 954875284275494988) (lf 8560226102284798001212) (lf 25841543503883)) (node (lf 97926681115943859833552900) (lf 8264916056523206393896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1044951123033391140) (lf 1892547) (lf 1892547))) (node (node (lf 81605370723237347941498886) (lf 3490133) (lf 17181261866) (lf 81605370723237347941498886)) (node (lf 61026049810471) (lf 6863008529720864587792) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 7527136367765052981292) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063176) (lf 8707601867903835865096) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10268876933) (lf 107212584632344) (lf 7674638258362913259556) (lf 10268876933)) (node (lf 3422855189) (lf 7084324427007554584600) (lf 3422855189) (lf 3422855189)) (node (lf 62128917192721) (lf 8855274924974350483510) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488242360368) (lf 130851279847436) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1351843) (lf 107214866432046) (lf 8781496949281563050026) (lf 1351843)) (node (lf 855787295844221082) (lf 7379454321087469649950) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1108004269683425430) (lf 9150666030031676768320) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 8255266875) (lf 90169483231246) (lf 8255266875) (lf 8255266875)))))) (node (node (node (node (node (lf 90119) (lf 17181868268) (lf 103363622961166) (lf 90119)) (node (lf 3020234789) (lf 116559171977262) (lf 8560172049193664806954) (lf 3020234789)) (node (lf 4362575931) (lf 7084324430306089467934) (lf 4362575931) (lf 4362575931)) (node (lf 5973385241) (lf 9150503904843137646664) (lf 5973385241) (lf 5973385241))) (node (node (lf 110512261111943) (lf 3178789) (lf 6936714443421567451156) (lf 110512261111943)) (node (lf 129205167038635) (lf 954876383787122766) (lf 8781713131959281877052) (lf 129205167038635)) (node (lf 117111478853765) (lf 864783491727212584) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 950362887279837232) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365063) (lf 3375457) (lf 114361021104176) (lf 87420906365063)) (node (lf 61026049777679) (lf 9150404794865009737744) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 9150449846254446313516) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 8560036922513145774088) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 878307490654584856) (lf 1153018272636338212) (lf 1237015)) (node (lf 958525) (lf 8264916047727113371672) (lf 958525) (lf 958525)) (node (lf 114912858316945) (lf 7822284278442500816950) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192107185) (lf 6493992581253686394892) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 7158066364012550996100) (lf 2105569) (lf 6936723447322287325198) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 1080963977066709046) (lf 7010609521500759752752) (lf 127005875314855)) (node (lf 35738356244511) (lf 7527091324072197799966) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711884953) (lf 8855446073854818779212) (lf 16711884953) (lf 16711884953))) (node (node (lf 1138699) (lf 3408175) (lf 9002803822876323872788) (lf 1138699)) (node (lf 59927477723179) (lf 684626311284719632) (lf 8781695128555888640080) (lf 59927477723179)) (node (lf 13893165191) (lf 7379562412976084877352) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 950373883738456132) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898505) (lf 3162479) (lf 127555966140476) (lf 44531361898505)) (node (lf 62126769446957) (lf 8265042144118633463824) (lf 62126769446957) (lf 62126769446957)) (node (lf 936861435992506508) (lf 837769590141796398) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110016382146554406048989228) (lf 7674692286165279014920) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1677893641) (lf 819744752982736926) (lf 9002866882067200196644) (lf 1677893641)) (node (lf 135802505322663) (lf 7527091320773662916632) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506252353681) (lf 9150539923744552026166) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107210014928) (lf 7674611223571009454092) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 13221601413) (lf 3162371) (lf 8781496933888400261134) (lf 13221601413)) (node (lf 57727112241161) (lf 1116994973108994106) (lf 1153035865627951152) (lf 57727112241161)) (node (lf 12819325087) (lf 9150449838557864919070) (lf 12819325087) (lf 12819325087)) (node (lf 6510321741) (lf 950362884863918092) (lf 6510321741) (lf 6510321741))) (node (node (lf 9887652990688889487364) (lf 3547567) (lf 97867541135396) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 8264852992934283558928) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595147913) (lf 9150539916047970631720) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 6051171642093026263048) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316510998665) (lf 3219847) (lf 134154378182736) (lf 97316510998665)) (node (lf 132504104607913) (lf 9150593946049359642640) (lf 132504104607913) (lf 132504104607913)) (node (lf 131405532717199) (lf 927847081589604398) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906480301) (lf 5460875833932270125068) (lf 15906480301) (lf 15906480301))) (node (node (lf 10671579275) (lf 1116982328389730334) (lf 1153051257985663012) (lf 10671579275)) (node (lf 8120623129) (lf 7822284261949826400280) (lf 8120623129) (lf 8120623129)) (node (lf 102762974726248130400632900) (lf 9150503897146556252218) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 7674692288364302270476) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13356032135) (lf 3244303) (lf 1153052356020912142) (lf 13356032135)) (node (lf 128104447402121) (lf 918844288233209928) (lf 1153051258925187122) (lf 128104447402121)) (node (lf 140750441906352) (lf 8855446048566051340318) (lf 140750441906352) (lf 140750441906352)) (node (lf 140752589619408) (lf 14161510460) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 13758734477) (lf 3359055) (lf 134151559610406) (lf 13758734477)) (node (lf 8707709974640019669132) (lf 8264916043329066860560) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 7527091331768779194412) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 114358336749576) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403111059) (lf 927848735286345744) (lf 6936741473815424745508) (lf 10403111059)) (node (lf 1089973376620322978) (lf 6862945483724127797272) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53331750412305) (lf 1008922871206674478) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946225) (lf 1153002877862707212) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10551960982613777399822) (lf 864785690750451747) (lf 8781442906086034505770) (lf 10551960982613777399822)) (node (lf 94902964506261946789871642) (lf 8855364980474223640600) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 103367511432038938879508502) (lf 8855355995265201438784) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496543863466164312) (lf 8781713105571002810380) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1204357) (lf 140753864851644) (lf 129751902421006) (lf 1204357)) (node (lf 774711505958748292) (lf 131952334995502) (lf 8560226092389193351210) (lf 774711505958748292)) (node (lf 1423172670715281452) (lf 8855211861385427648542) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 8120901705) (lf 9150512912042392404040) (lf 8120901705) (lf 8120901705))) (node (node (lf 92919001325701) (lf 3309861) (lf 6567788569145960087572) (lf 92919001325701)) (node (lf 1053936882281627786) (lf 1008922877850550356) (lf 1153055657642852412) (lf 1053936882281627786)) (node (lf 8412670172896167502018) (lf 1080956277062221864) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 1044951123838697520) (lf 1876069) (lf 1876069))) (node (node (lf 113810124955783) (lf 3490145) (lf 134152230699056) (lf 113810124955783)) (node (lf 26941189365801) (lf 8264979093723850162192) (lf 26941189365801) (lf 26941189365801)) (node (lf 100344827939109294114947084) (lf 8855337969871575646252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 7231889363602151653384) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893331) (lf 927848735823216664) (lf 8781451909986754379812) (lf 10268893331)) (node (lf 4093943829) (lf 837753097467314200) (lf 4093943829) (lf 4093943829)) (node (lf 132506252353743) (lf 7527172402059630149686) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363505) (lf 7674584201973245181964) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 2483101701) (lf 17249018049) (lf 6936768483318561112078) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 864793393975787578) (lf 9002857881465015205936) (lf 8486322021408760414342)) (node (lf 34638576148527) (lf 7084387480700872769566) (lf 34638576148527) (lf 34638576148527)) (node (lf 778267) (lf 8855446074954330406990) (lf 778267) (lf 778267))) (node (node (lf 9597722763) (lf 3178801) (lf 9002812830075578630164) (lf 9597722763)) (node (lf 59926672416805) (lf 7379382255796850196496) (lf 1153051262549065832) (lf 59926672416805)) (node (lf 57729796874309) (lf 8265006128515753967656) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 1099008065611399276) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398541) (lf 3408241) (lf 17181409340) (lf 44533509398541)) (node (lf 62125695639569) (lf 7822338300747308433424) (lf 62125695639569) (lf 62125695639569)) (node (lf 1695823) (lf 954863182198259758) (lf 1695823) (lf 1695823)) (node (lf 132507057873069) (lf 1153024867827154952) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 972861642219094152) (lf 878307491057238046) (lf 8707745998485074772004) (lf 972861642219094152)) (node (lf 1107986125593821334) (lf 9150404799263056248856) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8855446076609906966672) (lf 7379562422871689527354) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9445818463007429755056) (lf 1153014972490792972) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 1153025967741452302) (lf 7231862348606289805445)) (node (lf 2751766537) (lf 918839888039215168) (lf 8781713125362212110384) (lf 2751766537)) (node (lf 4362592317) (lf 8265042151815214858270) (lf 4362592317) (lf 4362592317)) (node (lf 778271) (lf 14161133582) (lf 778271) (lf 778271))) (node (node (lf 9887797121270329483268) (lf 3293509) (lf 114360215797796) (lf 9887797121270329483268)) (node (lf 130303739125901) (lf 7084306408210998558736) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906181) (lf 819749693805674540) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 8781289765007005958152) (lf 1908841) (lf 1908841))) (node (node (lf 792713258540826760) (lf 878285499884830736) (lf 134155988795496) (lf 792713258540826760)) (node (lf 1080969475564863656) (lf 6862900447727854010392) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1071971074416656526) (lf 1116998268757737518) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13503521126143666995278) (lf 6493893502061884063756) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10403094669) (lf 92369915854888) (lf 1153018272770555942) (lf 10403094669)) (node (lf 335897) (lf 7527172385566955733016) (lf 335897) (lf 335897)) (node (lf 134704738771093) (lf 8855446063959214129210) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986896951) (lf 9002857861673805905932) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 40133852274697) (lf 3440913) (lf 96766955749396) (lf 40133852274697)) (node (lf 128104984289417) (lf 954873085252239432) (lf 8707718990081450033212) (lf 128104984289417)) (node (lf 1630403) (lf 6715389554328785485864) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 15839420524) (lf 1892581) (lf 1892581))) (node (node (lf 43431850270727) (lf 3490127) (lf 103365502009386) (lf 43431850270727)) (node (lf 34637904994343) (lf 864770297587679248) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772262603) (lf 9150404810258172526636) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803301) (lf 17180983304) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1220629) (lf 1080971122617221136) (lf 8707628904894762926116) (lf 1220629)) (node (lf 499763) (lf 7822176175558769311768) (lf 499763) (lf 499763)) (node (lf 44535388905489) (lf 1117015860944044078) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695761) (lf 96766418878476) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 104464276209814) (lf 954870334929666092) (lf 8707664936990316838954) (lf 104464276209814)) (node (lf 103916399648939) (lf 8855446045267516456984) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777815) (lf 8855365002464456196160) (lf 1777815) (lf 1777815)) (node (lf 141303956283609) (lf 1153052355886694412) (lf 141303956283609) (lf 141303956283609))))) (node (node (node (node (lf 1204359) (lf 16577847487) (lf 6125057700878335901710) (lf 1204359)) (node (lf 1026915284114751620) (lf 837769597188259894) (lf 8781713122063677227050) (lf 1026915284114751620)) (node (lf 1548475) (lf 864777994169073694) (lf 1548475) (lf 1548475)) (node (lf 14564368585) (lf 9150593976835685220424) (lf 14564368585) (lf 14564368585))) (node (node (lf 110512261177481) (lf 3227943) (lf 6936741465019331723284) (lf 110512261177481)) (node (lf 26941055131685) (lf 1080987066810892384) (lf 1153051259730493502) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 7379517376979811090472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 140751649767472) (lf 7047258149) (lf 7047258149))) (node (node (lf 927828394321764490) (lf 3178857) (lf 107764085456946) (lf 927828394321764490)) (node (lf 62125695688745) (lf 7527136352371890192400) (lf 62125695688745) (lf 62125695688745)) (node (lf 130305886871749) (lf 8265060173910305767468) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 6936768480020026228744) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546515) (lf 1080953530968047640) (lf 7231970443788607258660) (lf 10671546515)) (node (lf 1499191) (lf 927825091356901400) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 8855337975369133785142) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856689) (lf 9002749775282748817420) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 4630683653) (lf 17249018081) (lf 1153018271159943182) (lf 4630683653)) (node (lf 2751782949) (lf 918836589504331834) (lf 8560172052492199690288) (lf 2751782949)) (node (lf 106115691405495) (lf 8855274911780210950174) (lf 106115691405495) (lf 106115691405495)) (node (lf 614427) (lf 9150666041026793046100) (lf 614427) (lf 614427))) (node (node (lf 10403045515) (lf 3391803) (lf 1153024868632461332) (lf 10403045515)) (node (lf 33538124849165) (lf 8264825971336519286800) (lf 1153052362329145452) (lf 33538124849165)) (node (lf 99135754527527676485877828) (lf 8265042157312772997160) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 76974940848136) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389090457605750792) (lf 3506545) (lf 114362363281476) (lf 10035389090457605750792)) (node (lf 91882494649641645491191824) (lf 7822347307946563190800) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 100948774286038799349235726) (lf 900822184887795758) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177957) (lf 7674728314962298044424) (lf 16175177957) (lf 16175177957))) (node (node (lf 118757524668552) (lf 927848736225869854) (lf 8781587017975575740452) (lf 118757524668552)) (node (lf 450601) (lf 7600896311467144855576) (lf 450601) (lf 450601)) (node (lf 942163) (lf 8265006138411358617658) (lf 942163) (lf 942163)) (node (lf 1108019665060905138) (lf 8707655913298387664908) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 9597689991) (lf 3227913) (lf 1153029266276384782) (lf 9597689991)) (node (lf 7046832169) (lf 954868685058244672) (lf 1153055656837546032) (lf 7046832169)) (node (lf 1441187619047702576) (lf 7822338308443889827870) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348696) (lf 1098994317085540366) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11610988683) (lf 3408201) (lf 134151425392676) (lf 11610988683)) (node (lf 103915728511117) (lf 9150341744470226436112) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035209) (lf 918828887084220460) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 7674512142180183867400) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 936845489248256136) (lf 107212047761424) (lf 17181802604) (lf 936845489248256136)) (node (lf 8855301943827363070096) (lf 7600770210677578252312) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 44535523156041) (lf 1080973869248479278) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192058063) (lf 1152999579327774732) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10335977612) (lf 878307491728326696) (lf 1153052357631524902) (lf 10335977612)) (node (lf 8120705065) (lf 8855337958876459368472) (lf 8120705065) (lf 8120705065)) (node (lf 1098997070630109332) (lf 7600959383852160712768) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712130743) (lf 9002893890470824935436) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 79791760533807327459983364) (lf 3358995) (lf 114359142055956) (lf 79791760533807327459983364)) (node (lf 1044931881915957384) (lf 1117002671837872200) (lf 8560172059089269456956) (lf 1044931881915957384)) (node (lf 46734143692805) (lf 7527046293573482151976) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876131) (lf 950356289404665892) (lf 1876131) (lf 1876131))) (node (node (lf 43432789794827) (lf 3391829) (lf 127554758180906) (lf 43432789794827)) (node (lf 61026184060943) (lf 1008885487811018768) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772246155) (lf 8855274919476792344620) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803241) (lf 6936714436824497684488) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10268876947) (lf 774708756306296856) (lf 6936768495413189017636) (lf 10268876947)) (node (lf 4094058533) (lf 774702701878804504) (lf 4094058533) (lf 4094058533)) (node (lf 62128917192777) (lf 7527109351664846848054) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 114358605185036) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 303139) (lf 1116999921515298860) (lf 7674692304856976687146) (lf 303139)) (node (lf 105015911211163) (lf 6715371534432717832222) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 9150539929242110165056) (lf 2023623) (lf 2023623)) (node (lf 1121531563521933528) (lf 6936642382528994508814) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1335435) (lf 140753999085758) (lf 7674584203072756809742) (lf 1335435)) (node (lf 88859811120685952419553314) (lf 900819991971561526) (lf 6936777509209513541680) (lf 88859811120685952419553314)) (node (lf 1548461) (lf 1116979577059917854) (lf 1548461) (lf 1548461)) (node (lf 16711950553) (lf 8855365009061525962828) (lf 16711950553) (lf 16711950553))) (node (node (lf 7379454313395251101828) (lf 3244331) (lf 6567833605142233874452) (lf 7379454313395251101828)) (node (lf 33538124898341) (lf 1117024659922944112) (lf 1153049061109858372) (lf 33538124898341)) (node (lf 13893181639) (lf 9150404808059149271080) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 1062965523153518652) (lf 6778560549) (lf 6778560549))) (node (node (lf 9346855575561) (lf 3195245) (lf 17181327410) (lf 9346855575561)) (node (lf 35737416605737) (lf 8855301925681393827856) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724033677) (lf 9150539918246993887276) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 8707655911099364409352) (lf 1941613) (lf 1941613))) (node (node (lf 12282159239) (lf 878294296917508126) (lf 8781496945983028166692) (lf 12282159239)) (node (lf 105015642841255) (lf 1116976278525034520) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178579089) (lf 8855355989767643299894) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314385) (lf 1153012773467504652) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 11074084997) (lf 17248821441) (lf 7010609502809062080526) (lf 11074084997)) (node (lf 26940786663433) (lf 954870335869190202) (lf 8560226095687728234544) (lf 26940786663433)) (node (lf 12953575607) (lf 7600923336363444011038) (lf 12953575607) (lf 12953575607)) (node (lf 1728667) (lf 14161117196) (lf 1728667) (lf 1728667))) (node (node (lf 13624500363) (lf 3350935) (lf 1153051256911921172) (lf 13624500363)) (node (lf 90673421238059478307602444) (lf 711647909048991760) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614661) (lf 8265060171711282511912) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 7231754255613330292744) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697059469) (lf 3424633) (lf 17181474884) (lf 114908697059469)) (node (lf 132503030833321) (lf 8265096187314162008080) (lf 132503030833321) (lf 132503030833321)) (node (lf 131405666967755) (lf 1080966172666970158) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177901) (lf 8707800026287440527368) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269907) (lf 1008893184392585246) (lf 9003056033251550101540) (lf 1269907)) (node (lf 4362526745) (lf 9150422813661565763608) (lf 4362526745) (lf 4362526745)) (node (lf 1990867) (lf 8265042167208377647162) (lf 1990867) (lf 1990867)) (node (lf 16443662549) (lf 8707664920497642422284) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10134610055) (lf 3195149) (lf 1153035863346249742) (lf 10134610055)) (node (lf 92919941079177) (lf 1080969474624847936) (lf 9002857882564526833714) (lf 92919941079177)) (node (lf 141300197728433) (lf 9150512888952648220702) (lf 141300197728433) (lf 141300197728433)) (node (lf 140752589619408) (lf 1062965520469164052) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 13758505101) (lf 3391821) (lf 103365233573926) (lf 13758505101)) (node (lf 130303739076749) (lf 7084324422609508073488) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 1080958476085477420) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487591464) (lf 93467615510536) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 82814444134824463330082835) (lf 878307490117713936) (lf 8560036937906308562980) (lf 82814444134824463330082835)) (node (lf 102816619585683) (lf 9150296712871999160344) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412361) (lf 1117004865827602478) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913796814) (lf 6493920523659648335884) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12617678988) (lf 819749701120606252) (lf 7231916403891613597738) (lf 12617678988)) (node (lf 34638710399027) (lf 8855355973274968883224) (lf 34638710399027) (lf 34638710399027)) (node (lf 680007) (lf 9150485886046581620800) (lf 680007) (lf 680007)) (node (lf 2023607) (lf 9002947933666353479692) (lf 2023607) (lf 2023607)))) (node (node (node (lf 92918464454791) (lf 3440927) (lf 17181081620) (lf 92918464454791)) (node (lf 90067113590792198824411146) (lf 1008918477656555596) (lf 8707800054874742849596) (lf 90067113590792198824411146)) (node (lf 117111747322053) (lf 8855211866882985787432) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 1062965521542905892) (lf 1892515) (lf 1892515))) (node (node (lf 81605370723245044590043146) (lf 3424599) (lf 97868346441776) (lf 81605370723245044590043146)) (node (lf 34637770743823) (lf 7084369458605781860368) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928820162629) (lf 7600923344060025405484) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063144) (lf 8781388844198808289288) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14295441557) (lf 878301993096364056) (lf 8560081973902582349860) (lf 14295441557)) (node (lf 7852154917) (lf 7379472332187444281368) (lf 7852154917) (lf 7852154917)) (node (lf 101553901283135817486237712) (lf 9150422830154240180278) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312604388730732592) (lf 134149814779916) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1368227) (lf 105564055535662) (lf 9002857878166480322602) (lf 1368227)) (node (lf 855787295844155546) (lf 8264898036627138740254) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1777753) (lf 7600977402648716738632) (lf 1777753) (lf 1777753)) (node (lf 17248985325) (lf 91268994875406) (lf 17248985325) (lf 17248985325)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17181868220) (lf 104463134605326) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 116561319460910) (lf 8707746001783609655338) (lf 88255274378863047984037892)) (node (lf 35738222026797) (lf 7379472335485979164702) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510288969) (lf 7822347338732888768584) (lf 6510288969) (lf 6510288969))) (node (node (lf 84122371432581) (lf 3195173) (lf 7674584206371291693076) (lf 84122371432581)) (node (lf 129204227498123) (lf 1008919579315667022) (lf 9003074060844199149628) (lf 129204227498123)) (node (lf 125907571875973) (lf 918826688060964904) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 950363986791481392) (lf 1990819) (lf 1990819))) (node (node (lf 113809185431687) (lf 3408225) (lf 127555160834096) (lf 113809185431687)) (node (lf 91276186993368266130636814) (lf 7084387473004291375120) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947140) (lf 7527172396562072010796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 1153012773199069192) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080579607) (lf 900827138058944536) (lf 6936777502612443775012) (lf 2080579607)) (node (lf 303125) (lf 8855211858086892765208) (lf 303125) (lf 303125)) (node (lf 123709085573321) (lf 8265006136212335362102) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363561) (lf 6567779557548658819084) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1089541) (lf 2105537) (lf 6936741461720796839950) (lf 1089541)) (node (lf 819747502366670982) (lf 1080971125167358006) (lf 7231970450385677025328) (lf 819747502366670982)) (node (lf 35738356211759) (lf 8264961087021922041886) (lf 35738356211759) (lf 35738356211759)) (node (lf 761931) (lf 9150593979034708475980) (lf 761931) (lf 761931))) (node (node (lf 1006739467) (lf 3457327) (lf 1153018271562596372) (lf 1006739467)) (node (lf 59926403964941) (lf 6715299469142098378768) (lf 1153049061915164752) (lf 59926403964941)) (node (lf 8486430125394151096454) (lf 7527136365566029725736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 1062965523690389572) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398543) (lf 3285391) (lf 129754989428796) (lf 44533509398543)) (node (lf 62125695672337) (lf 8855337954478412857360) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062963875027697804) (lf 864791188308672558) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13429720636300764741676) (lf 8560136001704948105224) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10330573011789929414664) (lf 878301993499017246) (lf 1153025969217847332) (lf 10330573011789929414664)) (node (lf 855784546461073558) (lf 7822239225953552613400) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8855446076609906966728) (lf 8855446061760190873654) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9445818464107210014896) (lf 8560054939110678544396) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 11074183301) (lf 3195139) (lf 9002857862773317533710) (lf 11074183301)) (node (lf 3288670245) (lf 1116999922454822970) (lf 8707908134668730171440) (lf 3288670245)) (node (lf 12819292319) (lf 7527172388865490616350) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 1044951121422778380) (lf 6241820749) (lf 6241820749))) (node (node (lf 9887797105876965343236) (lf 3178821) (lf 103365099356196) (lf 9887797105876965343236)) (node (lf 95119232770189) (lf 8855148803294062952464) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013061) (lf 8855446054063609479208) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 6493893499862860808200) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697043081) (lf 3416479) (lf 17181573200) (lf 114908697043081)) (node (lf 132503030800529) (lf 9150666003643397701648) (lf 132503030800529) (lf 132503030800529)) (node (lf 131405532684431) (lf 954868679756480558) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855504637150434525356) (lf 78074720927756) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12550660251) (lf 1116999920575774750) (lf 1153055656032239652) (lf 12550660251)) (node (lf 532521) (lf 8265006119719660945432) (lf 532521) (lf 532521)) (node (lf 102762089264516544363790356) (lf 7822347331036307374138) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117027414004498644) (lf 8560136003903971360780) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 7305658333200028598407) (lf 3293455) (lf 90169885884436) (lf 7305658333200028598407)) (node (lf 97318121808009) (lf 927851485340483656) (lf 1153052358436831282) (lf 97318121808009)) (node (lf 565315) (lf 9150593953745941037086) (lf 565315) (lf 565315)) (node (lf 843877) (lf 14161576004) (lf 843877) (lf 843877))) (node (node (lf 7527046280383705464964) (lf 3408207) (lf 17181229094) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 8855211853688846254096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7181279307) (lf 7822239236948668891180) (lf 7181279307) (lf 7181279307)) (node (lf 136904835915977) (lf 127552476479496) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013723795) (lf 954852740864573456) (lf 7231889378995314442276) (lf 12013723795)) (node (lf 1089971177395601554) (lf 7084306412609045069848) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843434513) (lf 1080980466318344238) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913489) (lf 90169349013516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551960982613777367054) (lf 864785697394393132) (lf 9002803834970951778346) (lf 10551960982613777367054)) (node (lf 94905178124558541550665770) (lf 9150512885654113337368) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777875) (lf 9150503900445091135552) (lf 1777875) (lf 1777875)) (node (lf 141303956300021) (lf 9003074034455920082956) (lf 141303956300021) (lf 141303956300021))))) (node (node (node (node (lf 1335429) (lf 17249001711) (lf 130851414065166) (lf 1335429)) (node (lf 1026915284316102818) (lf 131954482479150) (lf 8707800044979138199594) (lf 1026915284316102818)) (node (lf 12953559227) (lf 9150359766565317345310) (lf 12953559227) (lf 12953559227)) (node (lf 5973286937) (lf 8855392028460266979400) (lf 5973286937) (lf 5973286937))) (node (node (lf 110511187370117) (lf 3326245) (lf 1153012774004375572) (lf 110511187370117)) (node (lf 8633913990596238000266) (lf 1080980471888609364) (lf 8560172060188781084734) (lf 8633913990596238000266)) (node (lf 7822338331541218279556) (lf 1116985074618056744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 1062965522348212272) (lf 7315726437) (lf 7315726437))) (node (node (lf 711647915559436422) (lf 3514795) (lf 17181311024) (lf 711647915559436422)) (node (lf 35737416622125) (lf 8855274904083629555728) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114897932) (lf 9150485875051465343020) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 7674611221371986198536) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671562903) (lf 954870333587488792) (lf 9002812838871671652388) (lf 10671562903)) (node (lf 7852236837) (lf 864774695634190360) (lf 7852236837) (lf 7852236837)) (node (lf 123709085573265) (lf 7600959378354602573878) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507191877809) (lf 8560027917512914272268) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 4630585349) (lf 17248952545) (lf 7010555459613533536270) (lf 4630585349)) (node (lf 1035927981061849222) (lf 878307492936286266) (lf 1153024870511509552) (lf 1035927981061849222)) (node (lf 34638576148511) (lf 7379535385880762466334) (lf 34638576148511) (lf 34638576148511)) (node (lf 680011) (lf 9150593980134220103758) (lf 680011) (lf 680011))) (node (node (lf 10403029131) (lf 3211569) (lf 1153019371074240532) (lf 10403029131)) (node (lf 33538393350157) (lf 7526956208386795044880) (lf 1153052362060709992) (lf 33538393350157)) (node (lf 44535120437257) (lf 8855301938875533361192) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 140753327775852) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398537) (lf 3441009) (lf 114361960628286) (lf 44533509398537)) (node (lf 62126769446929) (lf 8265060158517142978576) (lf 62126769446929) (lf 62126769446929)) (node (lf 61028331806735) (lf 1008906378532012078) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726093) (lf 7231979435594699227144) (lf 15906726093) (lf 15906726093))) (node (node (lf 118757524684948) (lf 900809546275553310) (lf 8781532974780047196196) (lf 118757524684948)) (node (lf 1107989974220062870) (lf 7084387477402337886232) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8855446076609906933904) (lf 7527136375461634375738) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577896691) (lf 6567833600744187363340) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 7674728318260832927758) (lf 1006706695)) (node (lf 7046766629) (lf 918841539252813888) (lf 9003074054247129382960) (lf 7046766629)) (node (lf 35738356260913) (lf 8855337962174994251806) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843297) (lf 950362884998135822) (lf 1843297) (lf 1843297))) (node (node (lf 9731940491) (lf 3342661) (lf 127554355527716) (lf 9731940491)) (node (lf 103915728511141) (lf 7527028265980833103888) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 837764092583591980) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 9002650693891923230728) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 936828446616682632) (lf 734173610343907344) (lf 17181769832) (lf 936828446616682632)) (node (lf 1080961228892078224) (lf 7084261376612771282968) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1071971074416623758) (lf 918844280247222318) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 110620845065368920025317422) (lf 6936615359831718608908) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12684845205) (lf 107213658374184) (lf 7231970444888118886438) (lf 12684845205)) (node (lf 991273) (lf 7600959361861928157208) (lf 991273) (lf 991273)) (node (lf 134704470204565) (lf 9150593969139103825978) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130803) (lf 1153024868095590412) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 40134926016521) (lf 3457297) (lf 97866467393556) (lf 40134926016521)) (node (lf 792726454291169416) (lf 1008916278633300040) (lf 9002866895261339729980) (lf 792726454291169416)) (node (lf 1663171) (lf 6862963506918730334248) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 15973638254) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3539279) (lf 104465013653546) (lf 25840603766799)) (node (lf 26941189316623) (lf 900799095143514128) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 7084387488397454164012) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 6125057697579801018376) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46730922074131) (lf 1116982327450206224) (lf 9002776810074652622884) (lf 46730922074131)) (node (lf 417829) (lf 8264898033328603856920) (lf 417829) (lf 417829)) (node (lf 62128917192781) (lf 1117024657037197358) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 103363488743436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 104464276209806) (lf 1008900885470511148) (lf 9002812842170206535722) (lf 104464276209806)) (node (lf 103916399648923) (lf 9150593950447406153752) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728711) (lf 9150512907644345892928) (lf 1728711) (lf 1728711)) (node (lf 9445854497302812360920) (lf 1153055654421626892) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 1335431) (lf 17181884654) (lf 6936714440123032567822) (lf 1335431)) (node (lf 1368103) (lf 878304194132918326) (lf 9003074050948594499626) (lf 1368103)) (node (lf 12953559213) (lf 900806791724908574) (lf 12953559213) (lf 12953559213)) (node (lf 16711885013) (lf 9150666034429723279432) (lf 16711885013) (lf 16711885013))) (node (node (lf 110512261243017) (lf 3326247) (lf 8707628896098669903892) (lf 110512261243017)) (node (lf 33538393350187) (lf 1080987068958376032) (lf 8707800059272789360708) (lf 33538393350187)) (node (lf 1630279) (lf 7822239234749645635624) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 140751649783858) (lf 7315693637) (lf 7315693637))) (node (node (lf 927828394321764486) (lf 3211625) (lf 114361155321906) (lf 927828394321764486)) (node (lf 35737416622097) (lf 7600923328666862616592) (lf 35737416622097) (lf 35737416622097)) (node (lf 112713566560397) (lf 9150503889449974857772) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 7231916385199915925512) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 1080971123154092056) (lf 7674692301558441803812) (lf 12282159251)) (node (lf 4228309031) (lf 954846689523777560) (lf 4228309031) (lf 4228309031)) (node (lf 114912724066449) (lf 9150485880549023481910) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419347153) (lf 1153011673955860492) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 4630814725) (lf 17249018049) (lf 6936777490517815869454) (lf 4630814725)) (node (lf 22542605918217) (lf 918841538850160698) (lf 8707746005082144538672) (lf 22542605918217)) (node (lf 106115691405471) (lf 9150422816960100646942) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007643) (lf 9150666047623862812768) (lf 1007643) (lf 1007643))) (node (node (lf 11476787339) (lf 3440955) (lf 1153029266679037972) (lf 11476787339)) (node (lf 59927477723173) (lf 8855121781696298680336) (lf 1153055660864077932) (lf 59927477723173)) (node (lf 99135164195684672269221896) (lf 8855337967672552390696) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 6051162634893771505672) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389090457605734408) (lf 3539313) (lf 127556503011396) (lf 10035389090457605734408)) (node (lf 91882494649641645491159056) (lf 8265069165716397735952) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 100949364644900102929465358) (lf 918836583665713198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 8560172030501967134728) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269787) (lf 954870333990141982) (lf 1153035864822644772) (lf 1269787)) (node (lf 450585) (lf 7822257240352062128152) (lf 450585) (lf 450585)) (node (lf 679955) (lf 8855301948771138011194) (lf 679955) (lf 679955)) (node (lf 2007157) (lf 8781442889593360089100) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134560903) (lf 3293449) (lf 8560226076996030562318) (lf 10134560903)) (node (lf 57727649128457) (lf 954870336271843392) (lf 7010609522600271380530) (lf 57727649128457)) (node (lf 106115691421873) (lf 8855355976573503766558) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457348688) (lf 950356288330924052) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13758472331) (lf 3424585) (lf 17181212708) (lf 13758472331)) (node (lf 130304007577741) (lf 774698303832293392) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769540) (lf 927836086473179180) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820840) (lf 1153002877594271752) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 936845489248239752) (lf 878301992559493136) (lf 17181818990) (lf 936845489248239752)) (node (lf 1466419) (lf 7822131139562495524888) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 1117002666804314158) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 81373255860236) (lf 16175194319) (lf 16175194319))) (node (node (lf 12617728148) (lf 918841537642201128) (lf 6567833617236861780010) (lf 12617728148)) (node (lf 8120705049) (lf 9150485864056349065240) (lf 8120705049) (lf 8120705049)) (node (lf 1098995421161226388) (lf 7822320312737077985344) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023667) (lf 1153029266142167052) (lf 2023667) (lf 2023667)))) (node (node (node (lf 79791760605864921497911300) (lf 3424537) (lf 127553281785876) (lf 79791760605864921497911300)) (node (lf 1044931881915941000) (lf 927853686511222860) (lf 8781532987974186729532) (lf 1044931881915941000)) (node (lf 97926681079912863791333380) (lf 7600833269868454576168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 950362886474530852) (lf 1925351) (lf 1925351))) (node (node (lf 43432789794823) (lf 3424597) (lf 129753781469226) (lf 43432789794823)) (node (lf 34637770743847) (lf 1080943082922688528) (lf 34637770743847) (lf 34637770743847)) (node (lf 8634004080183119200394) (lf 9150422824656682041388) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789159081) (lf 7231862342004387381256) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108257235091) (lf 878296495538143256) (lf 7010555471708161441828) (lf 117108257235091)) (node (lf 4094058517) (lf 6715389545532692463640) (lf 4094058517) (lf 4094058517)) (node (lf 53331750363153) (lf 7822257256844736544822) (lf 53331750363153) (lf 53331750363153)) (node (lf 111225344864161882050265136) (lf 127552744914956) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 319523) (lf 107214597963822) (lf 8560136020396645777450) (lf 319523)) (node (lf 102816351084699) (lf 6862945487022662680606) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 8855446067257749012544) (lf 1630359) (lf 1630359)) (node (lf 1153058410315186392) (lf 7674512145478718750734) (lf 1153058410315186392) (lf 1153058410315186392))))) (node (node (node (node (lf 1597579) (lf 16510730430) (lf 8560027918612425900046) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 927848737836482614) (lf 7674647272159237783600) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 6863008537417445982238) (lf 1564735) (lf 1564735)) (node (lf 15101272217) (lf 8265096220299510841420) (lf 15101272217) (lf 15101272217))) (node (node (lf 7379454317793297612932) (lf 3309867) (lf 6936768486617095995412) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 1117024662070427760) (lf 8781713136357328388164) (lf 24741897609229)) (node (lf 15503794375) (lf 7084387486198430908456) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 1098994320172548156) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175854093) (lf 3244397) (lf 104466221613116) (lf 26939175854093)) (node (lf 26941055115281) (lf 9150449830861283524624) (lf 26941055115281) (lf 26941055115281)) (node (lf 130306155323533) (lf 8855446056262632734764) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 8781442887394336833544) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6715326495144419672198) (lf 774708756708950046) (lf 9002857874867945439268) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 6863008534118911098904) (lf 105015642841239) (lf 105015642841239)) (node (lf 132506252353737) (lf 9150503894947532996662) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314353) (lf 6494019602851450667020) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 13221568645) (lf 141303956250849) (lf 7231970431693979353102) (lf 13221568645)) (node (lf 57727649128487) (lf 1008913531397734458) (lf 8707800048277673082928) (lf 57727649128487)) (node (lf 12953575583) (lf 7822284265248361283614) (lf 12953575583) (lf 12953575583)) (node (lf 1663131) (lf 950349690724188172) (lf 1663131) (lf 1663131))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 91270471270436) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 7084261372214724771856) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 8855355982071061905448) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 7674476113383164837896) (lf 15638257863) (lf 15638257863))) (node (node (lf 97316511015049) (lf 3449251) (lf 127557308317776) (lf 97316511015049)) (node (lf 106114751766673) (lf 8855391997673941401616) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858300559) (lf 1116994970222805038) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057627309) (lf 8707908112678497615880) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269899) (lf 1008913529518686238) (lf 1153049058962374692) (lf 1269899)) (node (lf 8120705079) (lf 7379562404179991855128) (lf 8120705079) (lf 8120705079)) (node (lf 1728659) (lf 8855337977568157040698) (lf 1728659) (lf 1728659)) (node (lf 16712114405) (lf 1153019370537369612) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 8781695092272004923406) (lf 11208351879)) (node (lf 128104447402149) (lf 1080971125838446656) (lf 1153024870645727282) (lf 128104447402149)) (node (lf 106115624304816) (lf 8265096195010743402526) (lf 106115624304816) (lf 106115624304816)) (node (lf 15101264080) (lf 14161313828) (lf 15101264080) (lf 15101264080))) (node (node (lf 112711552868493) (lf 3457357) (lf 114360350015526) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 7379472327789397770256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443769480) (lf 1116987273641312300) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205353373736) (lf 96766150443016) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10134659219) (lf 900827137522073616) (lf 1153012775078117412) (lf 10134659219)) (node (lf 133603213631667) (lf 6346436649659320827928) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434569) (lf 1008919572671741998) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 6936642381429482881036) (lf 1974385) (lf 1974385))) (node (node (lf 1302559) (lf 878301994438541356) (lf 7674638261661448142890) (lf 1302559)) (node (lf 34638710399019) (lf 9150503878454858579992) (lf 34638710399019) (lf 34638710399019)) (node (lf 778311) (lf 7600977398250670227520) (lf 778311) (lf 778311)) (node (lf 16577781943) (lf 1153035863212032012) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 110510650499207) (lf 3473695) (lf 6272631656766815633428) (lf 110510650499207)) (node (lf 90068884532267570048622626) (lf 1008918479804039244) (lf 1153035866433257532) (lf 90068884532267570048622626)) (node (lf 125907840344261) (lf 9150359772062875484200) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 140751649669156) (lf 1990891) (lf 1990891))) (node (node (lf 81605370723245044590043142) (lf 3473751) (lf 103365904662576) (lf 81605370723245044590043142)) (node (lf 61027123585067) (lf 7379517363785671557136) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388872717) (lf 7822284272944942678060) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 1153011673687425032) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 117108257235077) (lf 837759151089598488) (lf 8707655926492527198244) (lf 117108257235077)) (node (lf 7852154901) (lf 7527046284777389129752) (lf 7852154901) (lf 7852154901)) (node (lf 114912858317001) (lf 7379562420672666271798) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107241) (lf 17181016076) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1400995) (lf 107215269134382) (lf 1153024870108856362) (lf 1400995)) (node (lf 846779546229620890) (lf 774706000413687838) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510288981) (lf 7822338331533634011208) (lf 6510288981) (lf 6510288981)) (node (lf 17248985277) (lf 93468018163726) (lf 17248985277) (lf 17248985277)))))))
set_option maxRecDepth 524288 in
private def p36982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fac5f953fd8fa220b49efc43f1031495e1ac925693974edc63893cd18de06e441686490fa24eec3db89c913961f0463c881727be4ff45af86250fee1aec9df870f1011500e40b94018ea21d4c34553ff8c4a06ba9dbc44b0fa24eec4e489cb1042202440b870f277e1d4c9db8c6aa7fb17fc2d9818702e6078c9e585c8a7d71f0463c87b727be4eec0dd93eaa7f706cc056805527c14fe64a48904a7ef21e40f1443b8876066c0f653c3810e4bca0e2c625278504160cc81048203071408081eaa7eb24349f9c90f11814fc63db93d0a7df188437987f69083187442053ed8e7620229f5d3b918f64f4c9f4c16d03ad4f9e0e392d107f606540cd8366a7cb05f40eb53e38882066c96853bba7761f0463c53bba7be4eea9f0c17b02ea00929efc64327b94eee2d987b727be251c47a93e10b9205cc5af86250ffe4eec3308c7aa77716cc9ef894711ea1edc20d93e10b9205cc5af862502da4f2420a8c7127762fca9f0c5ff27b94f7e48392cb27bb4ee463d53db893a137a9e8c6050b66190c9e853d98dbe17229ebc64d084a06e40f153d182e64f42420c8410cc14f5625d88d591ea251c46a48f7927e23da9e9c5b30bfe4f462e493cf8dbe4b2a9e6c7d1105a10e440c53cb91ea251c43d53b98c3a4ee29e4c18f035d4f1e35d8816a78b1f44370868b0ea2205a9e1c193035d4f060788134a77f1eec3df868aa77b243c44053bb98de18949dd81af03260ecc63653bb83721934312816d02fa31e42d986430bfe4b2c48289071292251c43c88f5259a172463687b70faa20843f953b9906a19824a0c90d121e25029dbcc7d069a0c6488744f589ea1902103c037040d4ed630a85d2a76711f42e953b181624cc2448c0771122250c42846cb8d961b242fd53af8fba20620b4c67f0d0605a41b453ad8d0619dc02c822aa7571a7c37e53a98d3e1d1a9d3c71301620b3414753a5817619029d1c7130515248e1008922a7431c3418080ab05014e7e360826326e9249e02e85fa9177249c45d539d81560be4140539b8faa188437c87f4a73302dc1465397913222129cac009021d4e4e10087b106cd233648188cca7231464320538f893e137a9c6c0a901894e2e28b8640a7130b040588288a5fb1d8497e5387894200929c2c0a901954e0e23385c308f14bf63838722923f029c08f80c4915b18542fd47f980924bf23f8c7f10bd61fe20e4c1cb0392009242ec94510b9227644e8849265521164228006908f211c003469b9272247a19bc8ad066d12562358521092911ee233869b0b8611ea95dc1fb25754e0628a8640842707ec3528212a6ff1aac9bec1fb04254dee03085faa6f311ac24a537780ca17ea9b9c6bb0df924769b9891c841b07ec02182d904194dd602f822aa6e7251445753718d5e083e0fd820ea66b07ec99a532f83f64cba491c163268121364268922a6df250c448536d83f6012c3588212912b1aec3f586fc9093212444a536b8a8a19022a3c46d00c2151c36284a684ff1c2c13f53698e2219029b3c333115b22444a188aca6cb11bc3205363833a0eba10ac1fb0d5e1ec410a800d06cd226e449894511354d4e12d81fb26c60844336866f26a54d8e004800b045619dc14653618e260a329afc1fb001608529aec1c107f54d6e0fd8214a6b311ac02586b109214d5e235804b0d62124a9aac1fb0d4a083a44cc94311314d4e115801305194d462358495004a4d3e2778526a69b005425081830c46137a9a5d2f303b54d2639380cb124221864818860a68f18542ea534590be4d0e49c88caa6831ec41b4533f83f6083299ec1fb00961ac4108533b923e222649c8888a6731c6405e828ea66f058c3d883ed06d14cd635787b106d2003410a5333816e4cc638b828ca65f0d8c1b2800d0ce20852996c6130cbd4cae0fc805305f2087a994c869264f252443c41178d52201208ac1150026045a992c7b10f8d4c8e10081bd03820da2990c0510d6e087a98fcddd263b0f245eb531b8bce4c660df9317817a190298ac0b90c814c4e387846f0a321a2c3ad84f6a62302dc3898290a61f2dd40b98cd891b324cc46c530d8c36168432f530b96a22d6c3678b5c820b041497f47038f3a1c06381866d0e014c26197831717354c1e18d83111a054c162dc86130bf54c0e11f82331df120fe30e883f0cc14c06275854aa5ff06ec0f544cd899a12fc2fd44e18e2e1d720e1c1c303e6071401244db89c217a426d52fd88d6173c3568494a5f707ec3588214a5f31c5432052f789e2190297ac62303614bce0de81bf00494bc631181b28dbf241c36ec94711e9199e36f86670db923b62728508909f213c47652ef893a13ac2bf854aa5db12742a752eb893a161c2a552e98b261972973c4eb0a454b9638b8290a5c710740ee52e18c4a06ca96fc289051a06d60e087190c8106ae0da85ed03550fc61f880bb051d4b7635a870d0e9d070e0ca81c303e54b6e35086faa5b319dc33692d781ba036c3a352d58e5e1d0434552d38e621d0c34552d1838e07b2967c09709b94b3621492c4a59719242ff86430ca94b260dd81eca58f4b1c1e483b71b154b1e5e583b317594b160c581e2a58719242bd860b0cb14b0632286490ae24afe3058650815f02bc0598640a57b1a0c33792bb808e085295cc16306cd3e2e0fa82069d7b3e2c018802d1d793e2e7c580291ded) (ReplayFast.packedGroup 6 0x8041b5436784020d9a1b1c20106c50d961008364a573080495c54cb83264b82a36c61b29951106220946caa1b1f5c3da53a783fe4e9a9cfc1fd273d4ce60ff9338a6a70afc9a952e98c364ba2a85c0d9019e542601293e12a0f06340d65505812603741a68156a94f15b4a5345a58b4a540e41c8662aa0300fc29254ff807e0262376c7f30fe21b843e786eca9fb05b40ea54fb81ba0762a7ccb7b079a2722a7bc187031230146388ce2a9eb00940ca92fea9e703740ea54f183c218d429a54ef893a162c26f48f5920e251c47a85b30b8a1edc41487eea9db00540c154eba8f21242a74c4eb0a4d539e31088330de61fba9eec60b0f6e1f0467f85b30c864f72a72c1010049538e4108806a9c319e437e54778b721f14a3b53c78fb64f1aa6fc7c50f7a5002a6ec0d903020752a6dc1d703b206040bc94d6a9b31ca4a2d54d7819e0092a6ac49d0bf5534e3db87f4a9a3159467e54cf835e06cc0bb9346898b13142fd54cd8b863a4aa65c5930cbd232e392869b8d36232a470c90f11c153263db87f0a98f064c0d854c591aa12d2a61c18f25a119563248654a983168c04981ad297f17dc26f54bd8c9a061c0f154bb8e92205aa5cc5750ef5235e49f88d6a96b1cd4a5a54b7a94212d2a5ac7290d1552ce212842317fd52c60c78093035952be2aa8d14a95b20e4330548b8faa1fda43cc949295621e4a458cfca8331dd4299871d2831522e326948b19c61f7440c841f290e0792a55c757102e206c3ee8448a953100c38e8808a94f1b54037847309754ebe22393aea94b030428654a38eae042440b85f52865528647288d28b8f16cc2e345d18c3e1982241c5d12842120c3a35481a90221e2a4fc4732539527624c84b8a93703c467e45d58c2e1752a4cc821292f1f443f952c58c9a4b14a4ac41f28e9524e4108c7ea92315bc2ba856319f633e4425d2ef19f9001e003890310954cc60ff9330a91f096477f548d81de3342a45d48519a152260c98ce2a90f03e466854858c9a10cc96248fb8bee06b2462c90f11f521ce462887291cb2524472548386560ca45735481929224aa9b0c1ff26c151fe3f987f10be21f4c3e7869f0c821c44345547d907219729e2c7ef0f6a4f122eac5b90ba950862dc9420a76716e49d9547b8daa183403784990ac212e2498c933126151e639d8804a8171904402940b0e7613da370c7d30dc21fbaa3bc4830ba151d641094738fa22062999c7dd266650922eac7c10ba922ae46288aa914f24cc453541d8c9a0c5c077941d08a951c62219469904a4eba999c443038e4ccca36443d887a51a2a37c16d034d51b60cd946b838e07caa33c6cf0971272e275864087530374275873b0a4d0e9e1d385f9075127264e589c928ce51a63ee9462a8cb05f4a325467939610f44e45465832618640d75463904e2062a30c8250cc531fe22193ae98e3066c22392c8939731c44e583cb18fd517e2a18114a8bb024c97854479086511aa26d2f303a94fee06e8156a68f021c03d802498f720ec1a4846498f316e49a348b5928e22d2637c5b308e61712636c03901cd2d7e0dd818f0c3e4b2497f866108b207649fd81d6939351344e58c7f18da272463d94450c3e2d7a4e4d44d083631b44e58c7f104e44b440389c918f22d7e1e28b5e939327240e081bf037a31bc14490fb07c244743d8836a98f3513420d81d702da272c63f860927ca31e49ecc5b30c864b2c3dc93d8a8b71f5c3ed868aa8b31c3c3538746a8af10541fd54558b7205f430c85d48cbb167c30d865ca8a705b4a28c6430f724f4a461c8c51185513e30f9442a89b272c63f8c6d077e31c2475c93311d5512e06e94498e76167429354478b4a198a999d33307f9511641e8660a5a311149685443904a1982a20c435081e117a21dc1bb0875194630385750ca150fe2de8640a82316e4a08543d80da3b92a1dc0af004950e601d807b25e64f84a1bc0cf03b150d630e8660a86716442a746ed8dda502c34554318822201aa17c5e3034d50b603681a6a85711cc89a540b8e522012a03c6070aee194a21bc43725a1243645f88c11292243c43c890d280e078a441c8c511054ede8958389218d4afe2cd865e98fb106c4034c77871e464263ac90910ef24fc43b4c738fa61f3c3454c6b882a201a5f9c4152259272e4e587d1281631c441693cd18de31ac63a87f30bd2189430b861d0c422d7c63c8c7b18e6190c63b864927be4edc5f981b9030e078c9fc92be98ef154c2ba855d18fa31dc27594278eae15229dbd3df276e2fca635d40b18e24f34637882d0fa2272c4208c7b0c8a31ac3f987f10bda17f4312942716be50ac9fbc6490372194c4828949030e10c49fb542b97e650a621f92c8a84f15bc2b48c7d0de631ca9fcd3f910f14fce2a1875c8f6b16f43da488191024fcc22a5425888a207aa11c5b90ba9502e410940aa84311f42e8541f81ba16142758524a83b23049de81e4a837114c880541989c614a2a0bc5b90ba1502e3e889cb28161fcaa0ac90f1219504e3f788170efe2012a08c17d0ba9503e387877f275150360b18362a81718941e48b5ea813061c9eb40a3894217ea050c0a10012028a9e2c6ed2789501e2ed8654a80b1b343fb54038b664f760b985c8a77720a43e887bb0f7e500a9dbc43118d5272e9ee89cb083e4eec9db8c7127d720b423049cb9396)) (q (ReplayFast.packedGroup 6 0x1b742555545a64e241432a43a981ea3404aa28cf90aba33f4aa0855307515516a7c9541068e03d42a986f70e76208c3d646df8dbe1712aa1c0dd283e075424092f2aa83340407a8d032922158c67e856f19f613ac2ba8cf90206041c4f389eb283e120401292f30b7e1902a9fc0950c421be4a77553d8dba241c32a450788e6171c283953b91be23e2a90c6432a5553d6082813d019e0364a7a54e58b8e531636e89070ca503d607a93a39a0a0f445bd538d8c8e11cca6285c6a6a314cc3ba8847909e24d2325c0d903b903d69dc8b7b07a203d20d1c195004903d66808d052a762dec07a94f7121221dc30581a300d20504a4381a683474e345bd860b13ce27ac3258cff030205e4a7b890910ee0edc67194e5180a068c0c381a6834727ac4f3818102f22dec07a94f7076e338ca728c0529f2241447293270c2e068c9a888470f824e8ca0b48478c2e162c37c939b19fa173c26e8497108d4d462cb858526a15396082819b29c953de30586588c972dec30580f529f2190c3298905120e242448588e50dba21dc49885c90b8e1edc238953d19f211cc67d85850b3a037467e8d03093253dc0d384b119a21d2c325544d8bda4bfa9c6c0f529f2279c4f5938d00fa02240a3944ca71b54845bd860b29f2190c32989070dba17242e387b708e254f467c847319f64e34a79553d8c421be4a5384dcaa7734140b680f72a43175467f5487830a061c97f8c04a71b07040dd8cef2a42301207ac0f516f64ee43e140f596f603d43e1c3d11a0903d6a43907501ea33fc08d87c2a66f058c88b47c3a9f208c45bd89e713ca06041db8ce30faa54ec3e185cf26b644d4866836f0702081c01b91172246223499b81d310c243cc9c68f74aa77185c8a294170fea0e24351935b2199521e5bd83d129f22dec0d2816d1dca0254044807d01ea33fc4f389eb1a0a185c97985d3284653cca15c6ad092103d65bd83d11a0203d4a15864316f6182ca7c89e713d63b94329907500fa02244848877034e06140c4818719c63014080802502c2520e22381ec81eb3414680864316f6182c32994f900d250ac48386dd0b8e520c67d890511ca4c9ca4380f5180950ae2e094f916f6279c4f5816d034a3b9403e8089012a4bcc67c94f3285554e62758548aa6f1d2c29c542b99f6123ca1555358c3a197aa99c4e50a6954c631a8534aa5f1a547c5552d838210540eb552b8ca6241c36e94aaaa53194c36f85c891ab235425b55278d8e08baa92d2f90eb9521e482890711ca1b742e384712906506467d8cf901ba507c2929487029e33f427180e90a69548e3518490a6c7088c9b144b5896a1f929a8ccf926a233f2a90c93f19a14bee02592fa896b178425a551f92121962a8ed3272a37241432c55198382515aa78c757102d533ea6f8816a983139429954ab8f721722a53c5f50fe9528e0248490a90f125c24c8cfd02124c02a41c47108e633e4a0cc6f909b5501e3e09416a7ef11c425553d38d4612329d1c61729f22dec3e085d503020edc2488ce30dde4e763ea87f4a6a3126442344ab82e6171a07acb7b01ea33e40c380f70b8e11c4255941f19fa211ea43930281ef05cc5bd40f580d22dec0c3811b29f208c44f489e50952188437c94ef09be136c67e849708e24c0c2e380f501ee00ac0b78077108e214a9a6c49d09ad4c8601d803f0ba54c4e0ce805b80b617ea0cbc1970049236e283853311ca236a325c64b28314c1e0249350a607192ca7852fd8c32533a241c5b909054b7ea5194aa921b192448640b381664c4a4a4c0092699251e0ff92de928b188ca6049438c02529a49fc60b27ed24f632193d29273010c97d4933863a520a494c649280d081e34e8206924b1a3c97e491b83fe4e8a489c1f72739243e11e930292070c5c9834901848a4c8213fc1f904fd079632681e4843707dc10d46598c92196210fc1f7043d08760fb821c850307e4140427d83f209f223bc46708ed11e623384788a6b192c29a45c98b6617222e2c5b30b89195e324865683d319340f441e18c9a07820f3c64d03cd14ee325853a8a73192c29c45338c9614ca29bc64b0a6d21c6487887090ab24e442a4847928a211a464c9451191221e4a2888691bf24cc46f486f926621ba43ac93f10e923fe49f893c8c73251c31c48dd928e2372451c947114505764a4815c9167252445948bd917a24a247ec8bd1235233e45e88ce8937240c24d48679206219a42bc90310ad19ae4a1866a908b250c42248d192862492431c94310c519ae489866a8c73240431c45e591fe179243ac8fd0bc9126e468849a82bb21d40ae422183ee0882328c6490ca1545e0c581e38c9a078aa8ac60b0ca71924329551387e60a2c33f828900360da2a10c615284154460dd818f03d94b3632692cca9171894a4554b18c4652c2a06c20128194ed62dc93b488f700d423d53a183f24e829ccc1ff27314dd60fe9374a76307fc9d8531183fe4c42992c6af26494d061009340aa1f1b1c27052e583fe4b92246c46b0919124e235849287e307fc1f8416b8b7e05aa108c1fb042108b60fe822c845f07f4117428983fe0a22115c1fd045508a60fe8228844f07f411345d78b72175a2e9c5b90ba513de23784f6891f11ac247449188d61242253c46d094d0a460ff8290851707fc145428f83fe0a3a146c1ff05190da6100836886d7) (q (ReplayFast.packedGroup 6 0x5ac6808cff0c8617fc07a89e713d60ccc047809301062b747458d0510f205b49f087b90b921b7448384f528ff1cec2ca80d7269d21e64f389eb25e62b7407a81d52a5a51fc67d80e70ae202b49838cef0c8617fc60281b90ca624144118878a8ff279c4f592f303aa03d431180d7004a06340d75307831e4bfa745c9e713d62516379883327761fc227accfb0ae2194a24bd13f21be08e4866433399fe190c2ff80f509ea1bdc199816d092e154ca3f862310664fbc47ac5f90365125e4f589e701ea13d437b8cff0666125c67d8623260e137c682849d19fa155c5bd44978e76165424b433381ea188c0d689450bee063c56e84df180a16541998cfa8f3b23ac48544f599fe190c2ff89c911ea3a2c0b6879d0aa613d4a3fd52b1a0913d62a980f502da188c32185ff13ce27ac37984f509ba11c4a72542f8bc614d227ac17b0bea17bc250849f29ce4f8497984f5277d1e7607a8623260e1e72a0cc55729814c1e37984df09b617d43fc94e69d1706ac07a48f5939203d44f389eb0e7616540d584970de61e761e78d04892f05d426d894908fe4c1c06b93e0866715c42ff86430ca624144728497120e237499380f50c460ccc2c48cfd09ca03c429a85e303c206dc0dc8cef082a076c06088ed0a1a11c438e84dd0f3a2022199c5710bfe190c329890511ca125c48380f50c46136419984712ab63412199c0f50c46190c2ff86f30666137c329849d29a1125e24e949b092d0cce07a86230de6137c26d85f508e223d20b5cd0301ea188c6808cff0c8617fc1998add0af605ac682865316f62414993952d19de06bc07a8193031e338c602884b885e130e0dc951682d73404681833315ba15ec07a89e713d605ac425808f012e020c97989c906aa0cb42618c05031e07ac74585ad02164f8407381d49d17279c4f592f301ea3a2ca4393d5a62a4f82261c33309862b72425cd0106662b7407a94190987340c2bd86430bfe194c482932727a905ae681833315ba15ec07a862313ce27ac4258c050376063c0f5942f00aa023c04b89c906aa0cb4a4684cb098605ac9f080d709de07642948801100651fa0b5c1c52a5a075406b80250b7e05ac2fd87cf06c9523607a89e713d63a2ca4393e109de1902a43c0f5038a54b48508ce319de4cfc1ac917b243e0e4c1b287bb248550be07a833310965066602818f25e1212e6818add0af6190c2ff8653120a4c9c42553f7832254229ead48d27a9212e56e884b27a94f7631a81e0a7ab51d420f81e503ce06e40c58cef2926338a46ac49d0b590cce68180f50c46024c46a83331a0a2dec0d6819327470ee46714b7b8bfe05b4a904333866603d468188d50c46190c2ff8653120e1b749d1816d0b921edc5bd53a381ea334604981aa96f720843e888050fde205c34f89038e1e1d1a199cd0311aa03d432185ff298a0cca46ac0f513ce27ac2b194910ade33f467d810702064f84aa143338126165ca8286f9283103de41293ae81eb03d456e8b7b12060ccc07b93b928fa20e46828cf90cc2198c03686130aa6166467f8cfb0c8e1ee446a40f7a74603dc481833329f220cc37a87c10c2e1f443f740f79a0233fc07a8add12060ccc07b85530ae24fdc67d40f781ee190c4818653120e242436e85c919a24e6e3dc8d0499a3240c19994f910661bd4a64490396f6182c3088d0127723412199cd0306664ee468283a919f21b3c5bd80f515ba01b4a7c88251dda453c136890319a11f0e239864727aa171a1d4c61b28850cce5bd8d011a060ccc3e180f515ba2deca4387c1075233e4036951f11ae21dcaa643a996f653e49cd83b719c50cce67f833316f603d456e93dd0c4233e40368d011a06521c3218653122221cc484887701ee0ea29eecd0101ea2b745bd8d03290e190c329890910ee235c47f89070dba55dc67c806d2a9234149ee80f70b92069ca1781890d9a4e7467155779a063404a4386430ca6241c36e957706672dec681948706663402abbcb7b29f24f7437c88210fe155d60228490a9fb0304a7e54878aa603d456e857b0af23404ab78cf88753069c1d49486aae7043497f5571815a039a46ac5990b1a33ec67e8473093223542e2556f8c36197a481c903221d55b624c80f111d2235c25c542f897612e42e1942eaad7066c3ee8447075522c63ee8447103d0cceaae8d0481db04c409b80ed01d603cc1998007116153265bd860511ee53242e4556983821054aaf5567830e03c49815565888a2062ab1c819102e107c3a481e70a6e5586475887e81470174051555f9012201c32086a70e221d1aaaec60b02e65482aadc6dd0f721712aacc4ed0d15555e05780e6909703a4078884aaaab184c33255538076026aaa3c0d72a8d554605b933091d321f44749302aa9f516c40b554d8c2e17543e0816d282e069c238954b8bc612daaa4c60b0d9e12ec25c85e30bc2069c2e187e4a7ef190c39d8b7b0c1603d456e856519fa13ac2918655120e1b749fb4545a5f2151427b5541893a152a82cc74b01e6416224bc497093a5502aa3c4ef0a49534e24c8534a8331884a0c84df08e217d4a6985c4aa8354cc67e54ef807e123a1d4c0e9026a0c6c6684197833a065a07ac3a901ea12ae2a99460875303d468083a919f615a467c855329f20254aa086f70aae33f45bd860b09b611c4a77861519fe33ec3228655120e) (ReplayFast.packedGroup 6 0x18549d9564f8e2213dab26c61509bd592e14687170e261eaab24c6770df5591e02080450ba559160c0864aac8706ec0ec54cfa826533aa6dd2f329b559060df81bd2c7f022403e8024abbb010caee563d815a044a9fdc59727f558ee3ab84eb0a9217d440b56398c161952b1bc09502a958d636c963391fa223ab18c1c703dd58be2f685f709b9565eacb9516ac5b19fc3e355fb812a57ea971c0db25c5580eb16960306f60ddc863562da0de44441c690c4abc7010caf1539b8c864e6aa6bc0d929ad58aea9e8476832b065496456298836589e0dd81d6ac4b1d1440456238db2588603b88571231587e2a185acac3b139429b561b8e7a20220d1c199034558662c78662ac2f180c3068bd0a7bf20c433085eb27bd585630d85a10cc9584e367914eac23166c331560f9012201cb06c6a70f8e582e33f8746ac1306f427b8640ab4356840f45607837a075ab02c1c1081e075a67cc64708e633e2b01d07106ea419ab00c0db05cd40460919010abff0a24afa55fd85be4c4417355fb8dee168c26d55f5abea57f4afd91d9056a3e7aafec29505560aa47d155fb853a0a7c7d855f5abea45d47c282a322c157d6afa8f83055e4592afcc295055a0aa48fc55f7853a0a8491555f585320a5c7c455f38cf21f1aa76c00929d957c602395ef8d5e4d6aaf6c00b0036060aaf5c73d05c157a60249378abcf062c0c48b5c8d7f191c2e446bd8d7e1af42fd55e58c861722af1d5dd1011569e35095a6abc315fc29255c3853a0aa48f44c77ab86578463b925eabc30de41be91a0ab87471cae1928cab9f5724ae755cd8e761cf407355c9ab920de4ae655dd8d565772aefc31b243d577616e935aabb70dd486b55cfa256573c88d55d9830601040ec55d788e6171aaeac7b12571574e005828caba32024ae383feab9f0dd486a55cd871e4312ae4d5c92221572e2c68662ab930df486355c7859a4d82ae2c28d07fd570e1ba9268ab830a1434555bf8b32198aadec61b0cc156ee7a38ec302524002adcc49d0b12137aadbc57b0cad56d604b819325e14ed62428181276956ce39d92e6ab634fe4acc55af8e76148aad6c6210de6135aad5c00b0135141e3008506ab5302dc01255a78d3e2032ad2c3c11391568e18d8134ab43558429c559f81620a32a31d57f0836209c40486a7038210e440d83fd28c61c3c0ff85f126ca516aacec4710a49566e4888873026956663218652ab2f4fe49655595863603bc09a559388e649caac8c4332b1f03bc0f3558d885e562e0dc8905264e545aac4c719017a0a32ac3c43103c95616355958380864d6a378c6eb0de21a2aac0c7b72aff209c63e557d905a525aabdd34508ed4f7607893dd0a6d55e637c87f6aaef03c4098554981e20782aa1c211001208aaa9ec8cf111d54ee37a87f0aa571d6c3ac868aaa3f1aa424849eb902e20643a4841f13d614e2a17c4a70bf54e8e3a587789a0b03c4a694cf98b8a54ec28740f58c8e23b4a9d85c481db03d4a2780ec93d723bc44181e493cf50bc0f046eda64e0792076c9eb13ce03d40768cf90dda3414a3293a2a983505432a46ed8f821bb2a44c5f509bd33e607a80ed02fa33e2681c1930365340624e854899f303d40768d030c3234042ea85d32846341423887b70c12522467c85750d9e5304a8f5505810253660c881aca91303b42ea8d0501ea0f3c4e4809701ea0ee4a4492f4a98323fc46b84b4a8271cd4a6c4cff8bd617e40d64cfd808a123a67dc5f9035d2b7631f85268ddb189437648fb8d5a124a23ac499298105ae31286f50fed03b647d816b19f2340467f86430bfe03d4076816d08ea3414a7c8cfb2a0a172436e89070ca6154c2bb855d15ba504c67e55058f7233faa7cc6430bfe15a423994e4a9a3041c012447582da33e467f86430bfe11d43db87bf0b921b7448386530aba15a467e8cfb0e764b9ca43c0490925504e275817b01ba507c293873709254e6ea9e85c893d30374a0f84eb13cb124c35485268ddb20cc37640ed82d633e46808cff0c8617fc0768cfb0ad211cc32989070dba17149cd8cff02d633e40768cfb08e6340432185ff0ad2194c48386dd0b8a1edc47d847581ea18940b8c8330fa2504a076c8fb02d633e4680873b01da154c2bb855d15ba33f427580dd0a4d03b647d873b0ebe05ac67c8d0119fe190c2ff80f50ca6241c48486dd11ae53442e285c908e211d49738cfd093253e468281ab00d2521c25c86d5139202340408add19fa17fc3218653122221cc4f489e713ca27ac97981d5018205c407654f993ce27aca64d3bb2991534667f88fb0f6e4e6ca64c73b10662012a62d2f303ad521e0b58cf91a0233fc2ff80f50122272436a9486a5cf160c973549ba7762012a48c443103d52363e887f691f705ac67c8d0119fe340c2ba88fb1a0a2dec6808cff02d633e468188fb1a0a190c328890911ae23fc36785750bfe03d40d58069097217843dc87e4a90f03d44f389eb00d2021c03d84bb25e611cca798cfaa58b4fe43294e8b812206aa47dcd0102d633e467f88fb01ea17fc68186430ca2241c36e816d0b921edc31294988203063c080810527c133be3a48ce3904230163e8881691f7340c67f86430ca2241499380f50c4a23ec9e48c0491f703d40e28ce3258a06e4a968cee90f30d7c3da46ef8bd223ea27ac6ef0d150cce358937882d7)))) (q (q (ReplayFast.packedGroup 6 0x20dc404974d2ef1557e0e6955eaf075e0c1c29784ac030cfcb005785a50e0e248cd5783a3860e04943578181820772bbfc613282d5df63e8882d2dbd5dee2cb9758aef31f444169750aafb1894abe52a5a54648f43b292a4aa431824a9057778b2e1492bbad67706de4222b4ac26704213c16339801126b619ec37d80190046007cb9a8997130225dc78284092d2a46fa96bc6810ce64b5aba8d65b102d3c164cd86cf130d243e7809751121e45741248f04ad4311ac236862309b958beb1792f0ad3f5a84b4f49d98d0a008c1b489d914451bd61a286f504e95dce20c833f08c95dc62ce95aeaedf0d14232576d84065a2c15b926c87eb0fd4320576b8c4611ac23686f7259d5da62dd846d2e931f74ba4576788de16ecbb2c1c10c815d8e2c195aeaec3154cad695af2ebf5d7c2ab856914d15d7e53b855d14c956be235846f2b5d5abe30c96aeaebb11bc2dd975b83761902bacc46b08da024c31184d8aeaf1644ba9575588d611bc39d8528ab271554ac9575388de11b4a1357519e023c6c8be8237239556b6235846d2b595d3e134972eae9b507c232833f0e8d5d2e31285bb08da1f54ba4c1930bf556c6ad881e2a00703c4801525b85861d1a8c6d18d06de0db48ce49d9947e0044011801f00320d644ec973513e210248f582791415276619c83b513b146368c6838124b55d1e9ad833926f95d1618991e2ae87293c2398a56ae83040c279854aae7b20a460243e78b9e124a1f2c3e70c6e0f9227ac6e909e92b86b9e8cd701de2b82b9ec0f92e795cfe07c81e4ae7b03c456b573b8012004c0734495808a1aa424a57399636378c2b68dd8aa871b0412d86a52a85571e10081ff07fd240605895c683ef07dc480573787fe02c4ae8573583fe0a3c3408024ad3b010cb4e57338cde0842b98c0b105115cbe352972d80860842b95c059029d5ca63608228ae4f06e4a5e57258d4a09ac01e8210ae4701dcb90c85711195c7e33b8746ae3b1b04b8dc79127555c6661f847318715c5e3858280ae2b1b1c114571381b60762b88c05f044d5c3e6a280f115d95c363838724ae170164115570980b2089ab83c0592e0b1b041155703809e01dab80c11d01895bfe25485a6adfb181c6eb56fb911a218406256eb80a25baab7cc66f05215bde13080590d8e08aa110c05104415bd608d8114ade71da4b78c6b50db15bbe02983052dd55bb602c8024add71ae410f56e9816e4b92b73c9052b3317fcacc4cb389fa32cab72c6d911fa225ab71c6c726e94e5e9cb8280adc302dc02f8118ad9b10c40dc96ccadbf18943fb56dd87060e1c8cf56db806611dc9a280c6adb300b47c556d78e260b0c9cc56d58d325b4c99d8724ac6b1ad434a96352da54fce38786c70f064fcab69c0311f155b462659358ad9f036c0ee52bf8c3e4afab66c0f10aca54740f256cb8932157429a56c9882a5952b63c74b0ac614da705ce0b1c06157470e5173870e0dc48b94dfd8ade37f2b62c5590abe38026fec5630aea37f2705c5570ad2382aa03d07d070e435a3aac617280d128e3aa84a30a9155de2ad957699f3180467c56c38d3e1a9c3f7416182c202d401256c18c0e1962b5fc5d90bc6194c9fc81e2ad7b03940ed56bb8c32021c0bf81aca9bb05f430c85d328461ab4a6e81d529e6033c24880932d734fdc0d656b79f6245d415c922aad6b0a2c14880b105cd133e01f86a3099e1242b59c7130d560b243a34cb58da21b3c65a5151a2a2442c3b7914aad630ee41e88ba8ad5f05f42e956578c12595c32c56ad9262242ab2bd6571215118e20d88270692118ab55c4a90df559ee35486ad10193c06780824b047e095c7774f01acf6094411c8f00ad4f5a9cb55922eacf759ec77956aba30a0ad47dd56a9a3060ad47dc56a7ad4e46841558fcead4f0aa41578f968e831d0440456a59dce438411b90cead475a8c8b88fad056a47fab51d6a305460a747cb56a3ad2a4682b50d6a1232e0a7c7e256a185460a747c6569fa3ea3e9415a9168ad175a7cb458fa305423e22b45c2a72d155a7e7e4919b053e47e2936d26d05460ad48b6526d9f520a747c85231854e49f2912c13b0292152a8d1c77f275545de8bb922523460ac48c9522585520ab49365177a2ee48c415b9224ad3b1aac108520187c24802b4dc5750ad22a02a94c5ff2a515a664398910ab6317fcad856978b021992b4acfcf053e47fab49c82708361182b48c41b03b9569ead386fcad1f3dac14e8f66ad1b465c7e282ab24515a2e15c9164ad13010c99f568786b233dab42d22306e60dc41b79255214e57c48c241178f8a045ca0b5683a30a3e5c15991c4ad0309e487d567f8e2e0a2ab3ec2a120f159ee122915aa317099c99f4f87acf63e1c150829f1f793e1e8c582a71f0d59ee8f6916305723e82b3cc6ab257559deb3b918f0716420ab3bc389070e42b2b3ac827223959ce355820eace3184c330566facde15c42bd8bdcacdf2adc2b78aaea99f533c404566d8e6a1f14402566b8a6e59a63138652ab731bdcadc56678c8a194ab32c6452cc715bc329410d821a042c01256618246404ab2fc9190db15976023804b0ba5596e33d86810eb95966337875cac77160cb1d47aba9be533c3d5565792621de243ec6152b7118be43f88eb10fa1934078849910ea18bc29a565583820762b29d2d3101159462798024a767) (q (ReplayFast.packedGroup 6 0x59ec2465029883620f42324e83a78e569a697c66f0cee1bf25b7cd2f3096077c20d84f928c6209c21e8bb910125e5c5cc8b6f06860ce455a8b85018603bc13c90291d063eb405693952aad34bec25841b28c60f14413843d1012606cc0a8d2f2f2e0ce487d827919d15f769c497dd128d613e26a8700b09b06f41b5584b88365712ba2c2790e3e5d12c24c0ad021d611e0b18368b08b1f7c3ec92d2ad6319d434187469e0b3c14b585843844e08a403186cab083132c9908490b07f073432056b1887a5ac2c1ec0bd052160ee25088acac1719c4b055839a6721902c1bc2a9238960d6389828eb05b07ec0ff82de8a1f09dc378982c8a17142c313850eb067106cbc258318d9e4a9ac17c5eb0bda0eb2c16c27704de1b0496d43c387860f641e28c96aa471324a91582b83820ff2c14c0ef063604cab30d35d2fe60804012560181b60cfcb0082df174f1c4c1484b6d9dda598488743c396da0f0c5d357ff8bda17ac1d697a92ffd609e250808509b960960788534b047015404c572d8d5e0b44b965821a0f20694774581f8582602ac0cc56b3031607602293788743061caa4439f87420e7c2fd581b97720f146bc58198ae62c925b7d81517520f0c5b758178d4e1aa42eb5815878a0f6464c58138942137ac08c5572ccd603e1ff89012d916036355935ab01702c407354d182065342c04c28307f9601e336937c844b089413a58058d5e4df2bf7cc792fdd600e8ff91e9055245c2c00c4a50aa15ffe1118024acbf09dc0ab95dd0f5911a6234965ead8b182432296c4afef10c4b934c7b883631eabddd7bb2425563e3ab881728262022a14c1872b1d2c3e58797f72852544422397faa853063ca1454b1820252c2bfbcb0f2fee2f24bff83c51b115ffe6388b0eaffb155c6f656c58f721b7a964c1bb2d8a4b22bfbc43b2fb15b160f780ad2d895f5e5128a2700492c3e5878df72fee5fecbff97d70f6e5ff45878df72fee5fecbff87b92faf18243228ddb032613e436f97d71be55ffebfb8b0f2ff6064cc00817d2ffd60065878df30f725fdc5878df72ff6064c30486450caa241c36e86bf02da5ffa46ac4dd11aa136abffc623079e06c404b8caeaffb51546f957fb87723622bebc6192fad5fe607889eaafef2c3c1e88bc8afeb1aa4af446df8ad211cc36f8652ae831274a6a9741032d5fce98b83fc996f2b4c0368cb6afe3016411757efa6b2175abf6c0930c460774bf5d79d2a155fa62b89666afbb06fc0ec57ab8ad22c9a587c43d161e0ee46144b0fafba106c32286090caa24149939463104e5a4c20f8b0f225a1194bb983432f5634f61c090d6961f5fa40c5884b03ce34f40778b0eafd335ec6988b0303725f9e07781e4afcb1284bd257e384f20fa2bf0c07f09bd5f7e0b6952c8907185424157dd8772369abedc6452c715f661e883b917555f5e0be97b12fab4c840d657d38382036c20981d8afa30c641928b74af9f1d2cbe688470ef15f363a5961caf9724cc19189c8af93139407881e12f8f558429a432b86560c944e457c582f2060401257c383721094203978e91c315cc061871f0a1e1df44708934af83209440c55d9abb2075abdfd17f0b6e478abdec1bf01aa0762bddc7e3242d5ee6147866f26b55ede23685bb0bf5582600d85bf2c115ed638f8778af67191432855078b7202ba0bbc61902ee541a9d5d3ab0d3e5c7abd8d6af0c3250aca0853f78bda4fdabd7c4a50b4d5eb62f385f3035d33ee2f58cfaaf5759cc10786af10094a7623986d5253902fe0df84f3017d5ea610081fd07595e9e2f885bd06d20eb2bd2c4df09b25e8e3519378af371864bcd57a180aa00e404e5263a422498c1f0927e966f15cc2b78559166d5e7eb0e88470ef55aeeb5794112d7650aa4d3c193012206ca4d2c9a5134e0092bcec191010606b2bcdd6af02fa504435681d52c8e1242b16c66f2c5955062c59540af33107440356dd8c36161c32f56378b4658dab6ac6472bad5b160cc815f00492da636886cf16d1585e15c96d48f8718043e1538d8c024e32a0ec42b2839496e389925a9c1737f470555f78ac65b1244ac6a1112954a63219528ab230e2cb6e45b7852a57da24dc18b2b2105762db815c88d311a424d43e78d5a0f9a8d1c6bb2345462e01e918a8c231844b0b5483816e0a22103c19b290507d60fa8206a71307fc9c457978586246abcac1730c16190c2e488f3264e52f2bc9c7b30cfe19e43ae881ea9cb17fc32194e4886f063c21b57918c3e5112a3bc61528ed5e3e44081e4aca3153c2a684a52ca15e363288575121624c43be48ad8b7222b2bc5c55d093214cabc4c6410a8b02e42a248db89ca236aad1c06d2b455b2e27296caaf0f16ec236974d8c4a5c4e3e885faa883506c4ff842d1435506e211842113ed4b5e226941aa31b1074b8949d988364b5c0ee97790022008c0c189d91e0b20f4b3849d988d6106c96b81dd00225de401181830eaa1a14a20836903b206dcb218c7b08de1a0433d8673104e10f4b49977308ca2024ba689d9083e4d6c3a3875d0a4a154c2cb8f052f0e270c4da89a30e964632bc3d4bd0c16547296bc41b18f64b5cbc2c827101157164138464a883106c63d81c12d92036c96b880928821a0400f845b051a0ff2a20c1c10d021a14011801f28820d9cae25779883631ec23596af0d021a14339957f0f8e) (ReplayFast.packedGroup 6 0xf2c19f54118c06191c2e24e559ad61d5c6af4d3b9f763c8408e90349a0b0cbc6b5493b81e2139449d4b6f858e602a376c3170652322a19fcb6f067e341437684151a76045c27c97970c4650440e08a5b14b2046c3ee844307f6207c1fe835d06be1c5c1e78cad30ce025c378817b26c6352446a93e12cc203bc3fc80b71ca934ee52d8a590236077c41197371a762024ac78d49022a03b4a098311206a623e3c28816b11b0a4caab54c78ff231aa69dc0ef1a911bb619f86ed1be25e5c08b817d1a0a0cfcc33987c8ddb0cfcbcb8603067e045c6828623282236d40dc8b6f298e619c0b68d3b1a921afc07786ed11e5531e19f987ca8231edc3dc94111be1341619f8b6f1bb215b430694c71be2191c23987b9096a171436788f31bee239441183b91a0a361c6f587dd29e1531e19f811709f2531cbcb588b8826076aa48c7dd2921531e30c817d2f624c84a6358898d5212325b7cb6f067e0f2c58d44b58c1a12d2c43c62302fa4ed4bce9350b10b207c9d883fca6a35abc2359350afff1074b9b55d790464b7a5b7c3cb16dd482e411986c96df045c19f8b6f067e296c52c811709f23764306988502da05d40be817b1be2123c1dc83cf0c8e1ee42398d87195a575c3ee8091134e23cc2f388b32ffe03b490581c1082a110c9b19660a417352452d8db51a76482abffc41d01b60cecb9b97bd02ae583c2d3520b881209e41f283572ffe06fc067931b03b2482690487ff24156216745987d879e32b2c36c44910315e9624e858b2f49619e0c9809725e9556e0e0841503b54d4697994dc96df0ee4a2e81931b0d045e19f8b6f022e4d425f4c0ef17d1045e1e5811697d303c45ca48e181de2e422c6c8250cc9045e1e88825022e2efc30d947d0b1a199208bc3d1022e2f143238603104a11cc47095cb2ab62f0a470cbc508e612a432384f90fc22f2436788e101da10744038809272a1a9cc368be8822f0f444129555022e2efca3e858d8b0e2f245e1986730f9045e1e888252aaa154c4c18985023613e42548117178616ac0788499299e2ebc0dc83b913d61f745d0411789520f443f0858d17921b3c08b987987722e82c36d3c70df5045e4128613022e55543ee8b8f102e03bc3ad85430df64182aadd55b1a09163627c947d107216345df95550ada2f142399299272a33f420e986d1fbd4d461e59350b0c703e455248499092217ac2fc5a52fa661e2c2cc3252f6952ee20a880aa6a30cfc5b783d109f22aac98685a5177e2f24367856b26a22f0cc2c858f30be2f129a8d30d177e16945e4856b0d9e139424c88252886619c2f594bb26a1238e2b980c311c6618ac3dc61b0b0e1992a52c2e105be1c74a52493b83ce5584c3d44b58b8a23e436e88d9127612d2c41d7f307fa620638c84f691db156c476587f862e04cac2fc47330bd61f6078986f171d61ee2ad85349a0b15b42728d04b0f32094c3bcc6b082a202435387472ad21c3cc3ac5f1102d61ce3099422a70f11b49c358718ada04da471c13310e6238ac37c57306365f3ac36c0c301d961ae38e850ab0d34c5c1ff58678e3a1c7c404841d01d9619642e8852b0c715cc061871f0a1961869948132b0bf44d49e9913eab9720bcae5585d8fba205ac2dc4f30c8161662c7932cb0af0a548d05317a62e251ac2ac69f0df522460fb80511121347e68f8319064a336a68fcd6b061e347ab07d60f0049614e31f81dab0a34ae41ff54cf882a208ca678c6ab097208c635581988163a12beec7c50e86202abd6c82318fd5e5e1dc8d86ae6f208cb0d56818ab203e4be64b6f867e2dbab07c197044601f408384a500cd58062ac80f903d25584be655a79012201c3de92d2a93f4b94c1e81bf0c814a7604a84dea05323ac47c4d3ba05210ac2128d3aa05336d4782c4311a91372602198049a37065cc1d4b6f87960f445e3433f867e5e445b74d0d8ce619ec37d4cb788de13cc9f04cb5837e18f40c997a92f6e4c4c9f04b6f88360cfc413843d16de05d465a81c128625b249c99736996b0cfc5b7817b02fa209c20d844b09f21f846868b0f2afe202435387c70cf21a1c2de867f0d0a1ebcb058817196e5ef48d1875d300a4f842529601032217ec3118cb50b6260649534d0d867e2dbc0be882708361f84abf88090d4e1f1c3d788170f0a11925b7c827067e13e420d846503ba06acbd68039028a555c16b880896d319d433e86fc925f002407347d9815a01540874775875e0e9c3ec8368878705f4b5781ab012e00fcbd8433f89f21f847828b6f067e1d7c1e8841b288a20f42f585fd0c36198c9ca8553087a55fc3db8809102e1c74353870f0e921d1c65b8b690e021dd449788ff0fca0f0c3e58be9174532de19c846491c30c9c470433380960cca5f4c6cf293d0d262478cfd0092077219fc4f90fc240a419f841b288a20f42f3861b272a0d245f48bd508e64a7420d8339170e55a45cd97dd30962eea1a4c41b107a0d2219fd02909f2106ca22883d0bce186c9ca8d0d067e02841a48d1b2f2e32dc7764d1b967e2c9cad38ad28693198c3cd8808867f20f427c841b0fc20d2419f960e9a1b13e420d9395068a0ce4ab497dd1a3636fc68696811aa9346e89e90fb08e637246b382791a35612e13c920ab0371e0c40b581588e62edaaadd55b11cd4a765b8870125395e5e0358eecab4f11cc0388f3aa72b))) (q (ReplayFast.packedGroup 6 0xf2ca008dd3253a543496f963b8772360294ec4b503be4a74a86c3cb079e329aa00c4b507965004a8692df2c760f2cc81856f2a7205b41dc95211b0958eea8684b502fa54e674584b4a5bf56d44d38e8b1bb618640b692df2a42375aa86d40107964fb465283cb32061824322856f0ca6241447284b5035605b4a9084b50c460f2c0bd97a52c75537e2b797fca803182425a83cb03be537ca00929d077235faa00c8230fba56d4bd688172bae1d24a0054df9046182425a83cb0fc206ac45588170e921d5ca0086230b4651742fb84df09b2468c3fc8804a80319146a094011ba9504641186451b0a1f74bd688172bae351c3a48de9280303e42ab961d0f3a194a9f6c4b5270f05f40d548f5904659b4a6f950d280122ae2f588f48f57208c9f644b5b1fe1eaca0898eb07965044c7a80ed01ba5b241e8898513062f1c5d78609096a2efc2cb809527f6053c5c7830b01d210c413c83b917421f749c38bc50f7223145e185630e96566418488ab12212316321849d09d654e4462874911520c229c3c5970b7218540519386896b03741e598f501da1b3c2ba98ab178a190c3dc95212b3212d40b6890b08e253cc498863f0a521c74b2058ab8d9e0f2cc7a80ed315616145e19741171d62ae4c1898501ba4e1c03e814f02ae2e3c083830b318e2f0ac2fcd492e830c4cc6354118796617c1e598fb0c120f445e0856f2cce2414483890b11ca1b7449898ab177e0254ba08bc52a421ee40b6941125c611c4076871f2c821b34c835641ac821df2ba0cbc107722e84c5e87dd276a18542dc8bc1130626145c796812e822f0ac55c3cb31f60f445e0856f0c12599c48288e51306261436796c5178a0ee45d098bb178662ac076918d25c606fc0de81812c1d62ae322871f2f1a59061898b8eac7737a4b408d46a5bf15d42b78dd28f5763fc1e581df317e4b7c06e98ab07a2260c5e4834710461674a25963b2c821eac0a984ef31891eae1a388230f5562aebb88a5ea70f16e406e938729e662ac320565f8aba37b296fc3cb320663ec1e88bc125be597c5df52df9306261430488230ad25b14b338bc5120a533c47292df17860ee423a8ba10e926172c2fc64f261a2094a2196eb30be045c33196190bd6107c6d78bc11ba6154c6ef88170372061c24c874931825682c83d8bd09b564163549378b2072c3c6f259018382571ac7fc3cb07a20f3c5b3459ba61a166ac7ec2a121d963ee08b8de2b1eb63d42cb98deb17f0f2c32785a5104a5844c5f58f98aae451ac7bd0d70466439ac2ad3c725b7615496d88048b3703742cd94fb0c7e2792c7ac0dd231a4b8c20e87450c7e202c29498f380920f9ac78c22300cd63be203832508a963b615c9108afa35f445cd830f170d63ae4129610b1d315d432c58e7880e43faa3cd10f08a644b23d5c59d0f5651e2c72c59d01ba5672c71c6b1092562ae27797c4917b22f444b54b98d9e52e22e9c5d32856508aa0cc4992d8224144729418a983530446040df81be1d14c5558e1808e4cfac0ac0dd231a4b8c20e87450c7e05ec40583e70a5127a62c289e8ac6f60545d955079dda435c11b90e6a53b4a74a8355b9831610a40f355078b46208cafd86f7068e055c24a87aca53b168c2dc8623012658dc94e95b92b3a028ca838118b10b5b2420a97d30382110c3ee98849a4b10a469258df81ba46343a28adca90f0374411944b0e761674a3c863f0a561ab4a4394f2817f033c98d80beb1bb18640be96bb29e618fca2558dbad5a1dea5e6c11717995baea2185eb2f8121e63de887888a308f4b75444d889a114487f565f812a168c41183470dee597ac6cd7c518f158de1a39636b1af451cc6ac813225d4b5e96b911eb1a708040ff83f8b1a3011cc0258cf883a5ef2c66cb9101f22f3ac65c82328f112de24c8555096d63260b68e8ab18f126407c8846b18b53b408c48478e96211ac61c8ef11060782c58c55f093203e4c5858c181f2350ac5fc1171bc94a762fa85eb0dee4a72980c585260162f62c58bc331775a045c758b98aae03e4b0e58b78d9e1b5465758b5838262daacec09131692316a0a88c50ca617142a9959cb16f103ca7d58b5868e055aa80c63f2a024bcac59c63f03b162c6218874b2b415f869b68528aa6f1264a9b53878c7e4bcc2458524924f01844934307a70e5f8210bc87b10fe22d445383e5060e0d5c10b83ac87d322d436e83e90c5217224f2c9e50a4962be2cd932cae67010c05882c72e660a32c30d86103c934962158d24b15b112489958ab89d6161429357cb91861152499c9332f960cac56958a986461152b20c0dd068e53ccb208156b14f03c408a9012b14b03c4be1578f865e03c4212978eb147017c087502988e640a423a48819102078a23ac55508e94c2621580f906325e3a55bd309154a0c6455b58a188fa5abaaa3c41331394ecea6e861902fa5abc0df81bd091600949a394d89a3711f49d995471a35627e486831908a9346e9da8d1b2f89627607281d8908f1dec4238538b13720bcadf5899b132159c2bc8bceb1332ab42af8ab0b12f1f740c9881f0a8217eac4ac18703c12bae1978aeaacc315acb3055338aae54cac49c75729216246b5797b102fa00fc0d54ca5879e3292814d02928210cfe1dc8afc822f0cfca278116acc3191c23986cf0969328620981d68da332843688dbe867f) (q (ReplayFast.packedGroup 6 0x202440883fd07f64c5c95c98bcb04b1594c6296e6aac303c42b298bf0cb218ac31385d903ca5584c1259038bb6630ac7dc17d0ba963d631586569ca310ac0778e50b18703c4c618536b1cb206420f80f10aca4e1c2ed85d92ac618d4ad058df8bfe0e0c1c2939aaf975f2c48858dd89324feac63c73f0a5163162b29530b18315dcb6058bf8aca195ca988904b17b070420996bcb177127c26b58b781f24e1a981c1732a5124a62b280f10c0e24a424c890527f6239498158ab85c64dfc16f4f8985663e22c54c7d30fed624624d93f90cad622e01180110305620e008868a84ef13d413b587f8d4a4aea63acc75034d61f6af89679101561e61f583ae9ea311bc235852899733d44094903095ab2b540368cb8b0d716fc2de8366b0d317bc2a55863882a1eaac2fc7b712791e763ce8534a897158c07c874b096a079a97ed44b25fa376aa25c5752895614e37984daac8317fcb2058158032007c236810f0a9554c6472932701e2079c0f285e32a615fce2bd9814a99f0c5c58143e783821054ae397671046533c1f353d98c124f6243cc1c10b72190420a95c72ece110c3ee949107fa5fccc4188792a565f744a3581b87a261e2c0ad3f50cb15ff60b6955aaf5b0304c35579781de61fa5b7c04316dd3cce08e8f32af1b10c46b8574183820ff498b93b10be2207aaa2c6452a8a1222b9bc74505c9535631194d4acd7101cb3553658b764d92b52c2a323d159ae1878454acd30c8c099565f8af61962b20c7b72bc958ee20e9624ac1f4bcc320550daa1a2c4c2bd8ddaabaf14a429584eb0b5d561e8b891c5054e3e5a943d28723fa0a6c91655398f2e606aa8ac6730d0a1f1aa86c5770aea2c72a55c73b0b2a148a9ecc64329554b9e29585cf101546f60e0988a9a4b18249ec8da293cf190c2e24737884a3492395c40731510ca61918329139118dec318ab08b07239499386370c66279a251c4eb0b06128c97387370e5646f2a79c7451015521e0b694e4a8931b6423b943f9192245a9eec0f127ba178c29c542781de568a244c1b909115046275857f1a0150060368134a7f721fc99388eb120a59a429a4cd1886233429f6c1e50612229c43f5387902e20643a4841f096a079431586350ca61e7429b51bda87e1a2a6f4c62b0ca5360e07889e699a30c4413c830883c307849ee862b11ca2414a8a44b590fe4c9c47589052cd5122e2758583284d1226077958687cf31acb9b83e70b7a1ec4c3443e79012201c39a87c6862b614c2924177abba556a081c6e309b502fe25a8177079602fc0488103257e61f2081c315096a05dc03d8087020602fc1e593fb07ce1224048816d0952021c4f492fd2a420f3c65544898952167439d94492b5e14ac27784930cea4f821f3d3fb062a12d40bb809100f6021c08180bf07960f9cc5b84a90fc21c04c0a94f301da4cfc24492f3079e2752244d1bd13a50f9ea1d9448862b12d40be83cb096a02fc08183150c3212a40d7818d09110c5625a8177012201ec0438103017e0f2c0c984a90fc26374b57945502fa0374c0a93510e0262dc9b681dd01da274c3ff8205237d05de1f383cb096a02fc95f817727da040c18a8df70d9e3a2c95f84a9302a05ec07689e919a10f9e1e584b5017e4afc0bb987c862b4fb405f81030952521a0bbc31502da05dc6f483e7020612a405f84b5079660540bd848b01da27a46c14315aa720c52245c5752ff505de6f48103095202fc25a83cb02ee1226b57945502fa0374b64981508d61224245934103ba03b49d9935b100607fc50c8a2d06b23e1a6f4c315096a3a2c0b683e7020612a44d38619017e0f2cc0a817b01da27a497e8d839b061b3ca908df29b074bf4a908df31bd2360c6a352fd8aea597a18ac4b5270e0f2c25a92fd0aa60c54655952102da06aa8dec7e10cea1a1c52a87c70f7208148de4315817e4bf42c285530796040c1f398b7280205b4a908df31a8e37a418a98c6a80306ac25a52fd87ce02fc06e950d02ad0f9e25a80bf31ca02fc2ce95af0e76040c25484b50796077c0d5816d01ba055c0a7852b0a4e4db402483e70c7618fc27584ef281604643cf80170322017c97e9401195632a42ae9520a8031b54b5253fb81ba02fa6c1c55f2e8133466f5855f30bd3296367978c820712d405f92bf0796575c0819796918b0374b6441038c12575c05f8ca50b2e12d4049941128020f2c9fd80dd31be0c2cb64814f01da03a4668816d02065feca9087b90ac60ee46b88d271b0610c413c88c4abaf12d465280bf2822024cada859727f65436c6f834c994b0f2ca088ddb2802375c25a80bf257e3764652816d02f654844f4944b8ac63752652ce8b1949504605f84b503be504431180930b3a512ca3f80dd0c7613ac0a788ab01460462a1dc63f03a9504605f9487280312d405f98a1096a02fc1e58a4b14924eca96fc7b92cc14a762f98191287502fe05f84b507964a74a278de2a53b045c05fc3cb017e58ec05f92df0c9e4a741e596c502070ee46c240bfa5be193c94e84b5079602fc6f083cf194e3a2cc42816d2a4215d42ae8de52bae377a05fc6090c8a193c94e85690ca6241447292df079612d4b628a5514ae0e54a088df3079e32ac4d38e8b02f605d46a396811bd2583c08180bea5bf193c94e84b50952624294ec3cb31f612d41e5929d0122024c652529d896a) (ReplayFast.packedGroup 6 0x2b8cb645325906e4c8692f836f234147960c8808325e12b8e9c8992a8f5f4a248d082a123fd11064b4896708822d0441094c92c762b8c5799321161609e43d7967f23ca2c64187844116822084c9a532188822d0441091e5163210540e0986318fe64ac6358b3f06a260649c887bb262e61440ed4441a3ca2c6457987af31962c04220932526664c8420a81c130c6110cc8b8b3f06a26062990cac315e62c64571830f0e922c2cb3f82790372605ccbe875726422cd2cbecaf316322b8c187993586a247a2c0bc82310260d448ed533395e62c649928ae3061e06ec2ee844703360d440f9975b2aa2645cc0b91daa64b259c211842b16162b0c20a93328883632c58091e516322bcc3d7841d0e8a642c072880910264c94211842b16162b0c0e08441317a64d4a8895ed29da044a992c0e503b21f840e081bf16164b9417290ad264a444ac65d1e5077e2c62c0bc27916155d6e74388131d29479657987af0836518cabf843d2f0a2c043a28ae32cfe4794ae3c3b9168147965808b0b0f760d948f547af92d2259c3d78741904e106c3a0872f10111ebe3d78b192b8e605c8f2554f877e2c028f2c817103617c43ee975b08911ebe579896912ce13b4277874116324794ae388230f56632c5858291102e10743ee87af15c62c041b2827906b247c23a0c82708361d04aa751e59632571c8f28b0aab8f5244ae39817102d479658c84eb166a2bcc59f874b09de13b41ed829123ca10743a28809302f20849f6c3cb1681479659f8b1915e60c64571835104f24792990c0f927d9174e99085d2a5af1a7c3f8444d889a4b5a44ec89d122520763e8881c8baf605c2eb94230a421854aba597b8d824dd2cbcd97920e20e2c895597987060e1483d581d89fa12bc23b525d8c3e19928c7c2930e8d15f63b1857ca30f3fec86482fd218115f6297857ca1df0dec1bf90d4a15b420c88f83dd07c643b2854c6a33039420e1ee83e121dd0de61bc925d21520e3c1ba90ac86f30de4841919f06fe461a841c3770722463a1bcd083210a0de484450a9a4ba42a41be90b2a4bb0e4c1c6837b24b95a2e0908f6ca4db5a2c93682bb054a3e0ab86c7632e19657e017995f00ed219e05593a101f6219c44f5977912e2284140c21f000a0a02899d12d2266115c88759758316079ac57c41701ca590a2cdd8af0b3565ce21f9692af8f0154b1e450991ba1b7428456bf81f210ac0f296bf2f8d5aee30c988727665aeacb8c17d2c0965be3ca8700b2db5e2440b596ba0fa0dec88e50b5b2c623542d850afa16a42bc8458377232142be1c68375215d42d68d090b506f6497acb4cf2d096249e2cb3c01f0022039acb2c6ad2ae9658e310861d0b6113c62788550b2c30d8ca0681670359657eb9081f4b2bb4db49be86a509b9656e4959699ad3204cac9ac9cb09d617c42938543103d64cec99993484fb09f444d821cb2b34dfc171933e92831824367865112821f92beac8b507c905fe30c817f2fa953f63d883648a1311ccb6a94fd0a11442e8858813221d655e0dc818b085e07a22eec823275d0656a8881bb083658a40ca85dcb2ab013c014811d00ed654e34786b709661db436c59518d2607dc23b88c91125653e863829521d9653605b8290ad6f2bac6984f89ad6e3e2225cc5db0bc612e2ca5c1c7284a55441fe560f835606cc0bd85f30322583ac41ce690c81603e20d81c1301d5d1e0fd98832e8d47ae13c840906b247aa74bd86b1d2d652608096288c9705ec32559478c121962ca2c1bd2539650e0dd96432ae207aaca0c7572e7964fe30e8664b27b4cc4009822ab27718943f95939858a0fb4c90836900365ee2c9bc03d0425014e02982ef043d027e02c825d013d64d68618255219d07be0dd81eead6f64d4b5b82a905563f22b5bd9351f6a0ad4b5b5935856e0ae41568fb09f1364d47c48f8505765ada7c4c2b11f1164d68bf8f91055e466ac99c247049e441ac98d0d520ce170c865542f8d9650bac97c825100d64b622583cb258d64ae20a8808b25306ec8c64d8391ca4c9c6c1534d8afe4d32495c6450ae2195a299c92b126a2394a0a86570cb2189c2ec8532ab4715e4ad154018aee5002c93c44b017d4b162b892c509351776aec964303024b22298c5dd0a6218e2c81c7dd103d17de2fb81eab1eb159429c890531ea640ac92c565318a12d4c91c9051bd16486006800b07da0b14147867f06d1647e014868f0a0a64762588476ac2b0b24c0654b7823654346ec85791bed184666e8cd5104a513ca2196712c2a18442f5866319b2334c40b85530b1e1b3c239874919ae11d424c94b6b2371d2481459198fa220a40b553998e264e62c88d9113225645e98b9915882a0ff2c89c3cb01d9644621e83b91999643e0dc842503c964360c987d52f51642e3a2841d101564262249474a7bb20cc9f74de983ce07942ed8de88a73239499393dc896b21fc25a88eb0bb214e2c81c6570cb2189cc8159078aca60f6a9889052ac15f360778cd0aa3b5474b9357a18ab25f322a2c63f0a8957962ff95e493cf17fc4f356d58c025b52bcec1392f412256311979c8f0f1e1c44a47198e3260f2a05d365281518be2b0862ea9b75914a6d53e7b1a64f9ac6ec6070aee03c4c6e58bf80d21be426e581995e62b8c18c98189ac703c40778d62ab8f5d9c0e084152b8e17c43eb87db25aa))))) (q (q (q (ReplayFast.packedGroup 6 0x36ac55988370eaa1f04b2285d52cf65e64a06935b2b9d1d062e98da70fc2518c6924439904e106c3a085d31b4e065461483c317565a4c20f84391af65c9c43f886f1a6203bc5af8c9b1b291d061e18bab032a30a4b49841f087235ecb939327120a174c6d392c11b3a34c40778a25144e3684c9287490e81326e1e18bab032a30a4b49841f087235ecb939327120a174c6d392c11b3a21fc4538d3101de50443a48cd12c7633aa5afd401061611922e9c3c310825f646d54195887e289451381948787289451392031b3a0f0c6d3981716be30a21e1c3c31b46480c6ce85d31b2a11cc95f864f0b622c0c2b8913519fa0d247ba8417018633aa2e9c3c31b464e6c20d8a25144e4fb21e1d2031b3a4afc5818a25144e05f41e1861919364f2461498170c9e15c42e9889508364c222e9cb031b2a16c42e9806f1dc9480ebc88da72b0205f430c93c9185262846ca99711af64afc58186070aee196448293272405560695f8b031b46618c61497911b4e4b2c482932727365814b69539baf22369c2ff816d2b024e6ac31d8af19d610dc6bd84092a2234c413c92bf16060c440c792ff2906106cc07d1d908b647fa95fd2bf144a289cc0799491851603e6ce98631b3a2894513980f316b189406780d9311e01ec9a393e1031a4ffac47d3f70365618ec0b864f08962c3c6d558179b4e210408b8daab01f603c2258a25144e18fc0de81bf268e605c6d581171b56193c58758178c4a583a95fca25144e0374aaf8c29257e1894c07863f037a06fc9a3960eb01f106c0ec555f81ba06ec08081d4a57f4afc6d398b52abe35ea692cd251b55557e6d580bf08362894513864b2abe4ece9d998872f61557e6d580bf2afe1edc20d81b9144a289c6d19693104e5e1420f86a70f8e16f43d895e302da50e49ec952911e6154c99381e501d2053c06e80db2abd578e0ee95e32c053496692980987963622692d7d90c9e112c20d8d253012075c0de83632c065774021880b2bde2c3c0728d9cb0135a44692c16d02fa3492b69cd7b240712246985057b16614a2489c69332391c360e3844507f90a0635c870d05f60a02334d36f11324cac33489129d973b2c82b505fa0be41442588ecc9d973b2c258904e9e1f480c2588f0ea35312c48d44ebd805e3af2b5bd0e921fe0a74861566b888a51d2b31c09725e155ce0c89572ab8f108cb3555a1a6721c4c9d2828eaacf16f41b4554f831e07aa423c0f3108d551e0e09546a99f2c7c6fd831b1a9952b618c832f15f152766b78317168d50fea6796b6a8630c8c4b64c8d863a3232499c93301da50c46578327159950c618f832116394d163b08e8e99430704650530f957e045c58a529d87960ecc5824c139eda047476f47378e6e304c60f84231821304e2108427182534ce467885900e9032e9a280ca99b706ec4d689ab25e533660c8805a867f0cfc58f40b5816a06ec0884cd7a18643a414f8f6c99ab1ee42204cd39a6630542178d2691a7064c0c78448907f063494e47c38f460d42308ccdb289e2dd4308946d19a6183c3e18cdd104a5844330866315ae18742a9858100da337c66b86cf09325274469932711ca559c5ff93df01da0d44197910e8f87626c308c611105e18443e1883f19bd1f0e308865d19a659c466c8cd5295a572c33185eb19ae205ca9c8749100a1edc814461199aa513c5ba8cdd2772337c3088ad70ae62094b3895bd19b2334c367806d261e1f0a8cdcc7f2cfe205a8b2c13b03d516de8b295f90b6e47628b2d17523360a6c8b24ab3956654b29f6c623035606bc0ee81d7011e6512984d3b525e64f92946d28d0fc64a0a96cc26926a94b260b192b9086a0da25a0c0250392602259fc4990ac203c4ad04b3dadbe1a84abe4b2da5b25b22348c02b0d2212c42e18479164750fc36d42cf859e462a58cc69905725b4a585d64303ae2c0602092c8888311045918b19081e2c8c58c9309088250c405988090d4e1f1c3d8980e95e7064c1d54ac38ade195a059c0b308812ace41b992b18d61eec95c980e92d3210c32e4967802a4d02220c441164610f458c444195e62c2c9f68ac3160210bc0dc8ab316462c644b489672a9e2cf4a5e860b264e0ee44828b41088255fc59693bb0c8a598c59f554f96022c8c58c88412b8d4fb6591997316312bce5918b1915e62d0421e83b916014f76a09988ea6132c8c4138b1896474f745a08b2316024c241de8ab2a7bb553c591d3ed16462414993882128ea524c57993af083e2c2c559972715852c8ec659817167a19543048b410faa181c59193dd167e195c2b79862b197605c59e864530c55306a608454b02f605c561864f08822cb408b93b91681618e2208b2ca6674ccca9a58178882526e0dd9443104a179c2f585ed32da4bfa032c06504554cce3e8953929352cd618c842308a92bce579930916312bce579843d16012bce9fe8ac32efa55f435093cd161620b44b489670fa2205c9dd87bb2f221d24a958b3f15e62cf459a856301f212d4cab5309b02e2b0c999930929262c2a984c62512d2259c20281b91042526460293bb0f761efc5798b3f2a564c2459a5851a99607140c986250fa22084a4c8c0529161eec3df89230d761a2c1d68265275902ce0e08967104231acc9596c9180a39cc3dd87bf01661902c0cd3bb18d5605e0dd820726670ecc5804ae38382) (ReplayFast.packedGroup 6 0x119c02890f1122a245c48c936f0cd621144648857044216d4c0e891308f201e403b818906b61f3438f84fb0c0a05bc099886910de23940ae85370c5a11a42f250f180a21a5c36d86d90e3e244c46388cf26de216487882208ccf1a5c23d829b054a085438e82932f32502c87f80430cce08c4133826904b63b8489290dd005e12c402886b721b20be480280ad0276039c27c8913118e2334467936f1232216411086db21e30f1403c50d98d6e12c4017869732a207dc38f96e48ccf1c7410a86672f3141ae0218b2385264cfa23dc21521821c74149847b02b643e499f804720d5199e1499689281511ee10a90c10e3a056c23d96d321d911ee11893ed21e21a5c10a90c10e3a0a4c23d815b25b20b3c12d90f921ea3b7486c87e30d6e2c8c348961b1ed511ee10a90c127da43c434b847b095208c438e8293278a43a49cd80432bde43e4ac186a521ea1dbc3f18667122e2324b0d803527054fb610a90c10d1b0a4c97d447b842a4304149847b25f643c223dc71d042a430423d93ed0d1a43b40ad96d3870a43e2346cedd08e2056c87c906b0d1a074c7b5506b871641aa9f6c71d278a4e6c87482b121da074c8358293042a430438e93c52736010caf7838b21f11b5e352958288f70854860871d052600f4b9290f50d1e5b4c9e290e927361dbc15890ed2bde43e4bef823104ba436435b87e30dae245448b936f1192014c7ff813900aa4fb404d945503a613e4c71906b08f643c2befc2932fb300f499f56d3842a4304b3ec293231555e627c8476a1c7074432047218d361c827abc14906a10856150871d2f2e085487c87ff21f50856150871d2f2e0ae47b581d3072659f20adc29326e257c435795ef2b0608c4013804b007a3d5c9e296d325b2096cbec90f720f244e4abc91493042438c0fc80a908ce1adc028807910a24dbc422822102b60e5410a9118afb30a9c83590f121ea4364258991f034a0144bebc8cf10b201e27abc23105263d5c9cd8f791ee63ad496c825b0d2e3ddc7b484b10d6e01440d2807910a62164bd8c8c911fa11dc38f86d8a817502c7b78f6b054a3de2bccd0c121a20a94863567dacfa41aa63cc045092231e49bc5797af2e0adcc7e5797a1ee0a7489353a98f2a4ea2b0dc1d320d55816a9e961b053e5812b69cee9054e3b72b4ac03d2d29586ea9e90c1054e586ab5bc03f2a3d586e868880121ad17d62fa87eeac0b0ae487b880121f554f6a9e90c1056a43b2a9ec2a3053e431a346c2932be24aec34686ab05264b6401480472a7a4cfc118825b16460a9c8a491392af2438c35b80510db6245c48c88c910ae11dc0618076964743dc87a90f121b2647c25886b7164555e68a484b1227154f614995792a79560687a82a3224954f695d86a50d5654f2abcc293054e43e495d86a50fc643d2a9ed1530fc64522a05d40b21ee0a8c893540b85760a9c8764f7da2b21f8c8a745d785264fb42eb93d52a7a554c355940b2576012c01e8f7d053241ac8788edd0252200c87c85c32fde11027bec5d727aa54f49f6957910063df2abcc5d727aa554c14993ed0d564aec1c58f56aaa7554c7b582951ecd554e1558299218154f6a0882af287f0a6487654119ede0a5c7b5540b852660349f653d58bae4fb48748f6d053e430c15190ff05261aac95d81d5037e06ec836880326b65fbc8868009009600f488185c30882304c08790008baf4fb41499411287e54f4aa981d303a24f549b48747100202bc40180e7281619042eb8039008a443c14a99311db21104091812f1ff614fc8665553ad6e0a5cca753d5a7aa54f673182951cbd4f5614981d32a7a1a9c3388415015e039c00683692aa60a549ea5553a1aa0dfc862553da0da0a54833543fa8224fb487490c1055243b40e9906b10060e4c87c5411abba4fb614993c527365044a1f8e6d21ee0a549f690d0a87f0a4c156829b218239849f6541185264f149cd90e92212398c15090c327db010caab53d5a1fa0dfc88653c5a78a0acc15390e8a78b43dc14c9108a7373db47bc829b1ed54c2604892e0a57f0414a6b5203880e5f8a6d5c8212919369ebd8848e9b4718843ea95789b431a7423c953d03e93676aa9809b00720752614cc292da9365641d84192c3536260d185fa897315e4aca80ef10d221b499388d70972079a6bdc7d1278934c618b84549a4b05f430c93c899d74bfc00c801f0225334606e960a993716e42ea87c10eaa201402493812a3d30a647988e508e92eae3e8956496bf12a4239856d1eea33f489a4ab3807a06aa513c6bd0dfd2896b4c86568e2b174c99497968ba710acbf34195832a1f44559443983824da4c954195956610e461481951b1228945138715031e2d7c2e993ff020250fa5afc19516be0d34c94835296bf063c3128195144a289c0d781b3020205ec0ba808106a2633cbeb45d38e2a189421c8c29031e4bfc5128a271cc617ec03085d3035d2c0e23992328ba7063c97f81bb27a910e62e98da7032a36245818da3087263ec0be952d1a492c0e58185d31b4e2d7c63587b72fbe24f25afcb03032a077cc364b0390422ace6d5819530111d0606096c88e2b2eac0ca83c91b11174e0ca8d89289e10e61e48baa87871c5427b41958872368c0ca8c2908361d046d58ab31af606e441b83c31756174c6d38c7d0f6e5e5420f84608873106c21c8b030e82)) (q (ReplayFast.packedGroup 6 0x75a0b7c42124ad056e0b98c2881f703ec2ae94ae81f7342c2ab8d0680eb1c3c3c2874680e7085423d816f0536430c38e979908ba085423d82a702de3d9c0ad90cb0536430c38e97991cbe0a4c0e88073219a05240ae4073854e3d9c0e9952d03a20a6c8618e5f05260bf476c80731ff604ec0ae4073a0ce00ac0d282a71ece0a6c8618e5f052602ac027812500e6096412090cf21a61a8c180852f01f61904432851710aa55d4254807485fb074472f814502b901ce8338069009e04940d2802b035601cc428886301560a9c7b3829b2186397c14980af0c82057428b82fd04f203ec296852f09ee4be486942fd96ca2ecc1a3871f177509ee3519574848308c412c834d0f16433a0b7c15b08f60a9c0b7868d1ee60a4c02195ef2276074c1c5907282df056c23d82a50e3a0a4ca05893922410576022938b2aad056e0ae815b0cce11ec153829b042a0a4c13d90c31ece433c17e9067034a090485f8263273e3fec17f90cd0f4205240b742ff809e00bc34b84af303a04946994241a0ce06941538f670536430c017869700a2090417f90cd095e5f5cc0e42ffa0ce397c14987a102920dc486282ff069f0e2c86a42ff8f621ffc17f9569041a00341b442ff8a260834320800d07de4d0217ec21504f611ec1538f6703a6199a13dc15b0cce11ec153827b1eee074c14980432bde45341c5907684f711ec153871d0526088496c939a84430a4c36b415d82b6199c23d82a705360a4c0ae82211dbe3ad4ba78ee684430a4cb9282cf220d057610a8ed9042a056c867829308f6199c14d90c3054e3d9c136814502ba05be22e835482bb056c10a90cf08f60a6c861879f21ad056e333847b054e0a6c10a815d0962056c0b781d31ecd05be0b781d31ed905be16781d31d69056e0ae84b10cce11ec14d821502b6419c76982cf20d9056e10a847b02b6057433384ad09620a9c7b390cd05260a6c861816f0bca435a106d5570a26438a0adc15d0962199c23d829b0e3a056c1c5910d059e3baa0b7c14502923b920aec66708f60a9c14d821502de0574861820d1ed905760b7866708f60884153829302ba083499f82cf041e002475a866d04563da40fcc24521b1057623882a70e3a0a4c0ae820d05fa14ac7b88457069616741a6415d84f60a9c385829b03f20a4c10682fd1ee2115c1a5834d05fe3da435b82f905f63d1c09f8eb5005e09140ae42ff85fe3d1c1808f7b0d8e1e3cb95822a85ff1b34238813f02863ad426d834f1ee90bf617b82ff05fa3da47bd96e31e8d08860b786cd0cce11c423d82a7042a0a4c7b3835b217e119c2348221230e115c1a5814502923b6486684db069f096465942218d9a0d3c11586c704410d3e2388009002601640738149219a136c27e8d4e84430884869847909fa43340a4834f0f46435a23cc69708ee1d84385872088d311ec10a82930cce05bc1538f6701ba0d2c22ec45d21ad119e056813b31460d2c21d971086b711ec153870b053607e410a86b708ce11a476c824506b64364995827b05f60572234c467042a11ec1538f6702de199c0a282a71ece00e435b86cd08e20a4c121835b26563fec056979d00aa608c073862303a64f249a6811088cf085423d82a71ece199c110c035112505be333847b054e08540b7802f006a225c23382a704ce0882233c2a7053614dc76f416f8cce11ec153829b042a0a4c0b790c31eda010c27d416f82de1adc333847b054e0a4c23c821508f60a6c38582a70cce05bc23386b708d2013c35a82310d2e0a4c7b390d30b6a6074866878f0292106c1a845b5919e216403c81a51125119e35a86b70d2e119c23485b51ece3fec85f90d30276017cb1e8543219a1db427e8721303916d635b829308f3096c7b480432bde43940e9838b20d1119e35b829321863db480090db03f6010c056805f2bde44341c583732b0641b487e867302c600920b7c2310cce11ec153829b042a0a4c0b790c31eda14dc02182212bde44343f18691043b074c836416f82de0874118869708f60a9c149846704b616d47b48ffd0db6010c056813b122e039c464957888cf08540b7821d0462199c34b847b054e1c2c1498f671ff642fc09d805f2c7a119c23b88cd12321b643af90d708ba0d42233c52d1ff61a5c27e871f219a1b642a1891521a623443a6416f84620d6c333869708ce11ec153829b03f20854055932b0c5a245448b89191192215c23c847709f219ac234804f00f221140b787cd04b6225e7b3889383a6419a3e6cf6903a641a2335c23108f60a6c10a90c321b64f5412e811b2e063b7a316c2310d2e0a4c36d86d90e3e1db423b88cf10b218b48618f6d008657bc3f1910c8c5b08c4234804f00ee046c2da90d7219a179622e87c28b6b096c7b487e3008657bc872446988d23b6c12d8ed888d3098413390be86b71a5c44997b1112d0876118846921b2199c34b847b054e0a6c10a8293044214dc1ad84f908ee231c466936f123208741dc86da8a6f0a4c8618f6d007a13eeaf781d3221a0e2c83644698462199c34b847b054e1c2c14d81f9042a0a4c13d82f905f60bdc0ae822108d21b6448b88c908ee13e427e835b27aa3db40a3910488d31db423482671ece432486690d7028a115c3e14469a21644021adc2671ece3fec01c81452ae108861498ed91d6a010caf781d31dd60e2c769415d8d2e) (q (ReplayFast.packedGroup 6 0x26b20adc7d102b611ec9dc8a8b12ca51d4671841f0e921bd452d8993087a4ff451189bf033e06240dc8621167e29c237acce30e9220843e8815b023611ec5458965002219ec00c90770c8a436421e93fd2cb608bc0cf85fd0c42026c37a899d12fa25ec9628972933b0044011801f003263944d283c1133943662b28ce30e922614960890511ca587407989fea0ef2594671874910421f4483b98e521934d940dd89aca1070304baa507792ca15944108ce30fa210f49fe965b033e17f483b89b3316e280a83bc41b0f551b7e2ff86dea0e7447c8419112874306e41d044638d0219ec231875ca0d32a3c5bf8a6c82b7056c83493b908f625344b2801f003241cc4a8843f022607ba839c96b0c1641cc4b685630cb2241499397f712a941ce3e8882d0c164fbc4aa895f2fee03e4836c4990aba4fea834c9d902b52b7e56f83732ced056e545895d02b63deebb88f6882b72a2c7bd8a4b08f626144b2846b149e1d546718a570e92056a7bdcb7f1ed13dce235846f2eed3da6b2d8ce29e772414c084ed38c8e2a1a68bd12d21f60f8488e4d07aeda49b223dcd07083611ea675c18f19d511ee683847b1a2e55f41ed80230d0a0e541b586810cf619cc3f584652e8e1c861ac87212649345ebbe8d069a1f073c3204d0788f6343c9dc8a8b12ca25746838cb31359341e52d8565085e60f223dca8b1a0e343c31293b90b7611b423d97491a2d353e2b28563164d34ce04b86f92d41345e20f89650022008c00f80191446255c2b28d3288f725949dc83db1a1e11ec51189570022008c00f80191a2d11ee342802303261f5423d4d179a2e63d43a4882d103934cec1e8d17a7fa2692687d3b915162594bbc8d0f1496024cb5086f913aa5e1c0c983b51435343e23587551a2e4c9c6598d0f1359345e52d855d2dce295a687c84b1a0f5d2c50d4ce580da3b42545d3b915160f244c9974b0766288a545d75d19ca189400885bb004611b400f801915165d241d989a4951710944b2975d19ca189422583db08d616ec23687d12f0e5d240c293d710fe4c9c47589052ac24b2c68386570eaa482c5454d0788d6189c32296af088229ec671977b0e925e2c5364ce587925d744b9896508d633943aa898f0bfe1f4441098b712f533f623596ae99cb25942b19761132d32ce0c7978691b311ac3aa8a8e896f236425b4b7f8b4656b2545c563151d2a1e235875515192a160dc959694a7111ca3a4a3998e2277a50fcc71283526d62398f3a931b1f44ab294251052596a4b2c965131a28e41e48a528b331664ad7496592ca513c54349659472294c4b283cb15152596312846b2d5e2a144b29599120a4c9c51c8a530b7611b4bae974926ca26d450f81b725992a260e3936494732a2451c83b915152b7eb3b83712ee928e651c8a89887a287a53bc26b326d29a608992fe947328e44208a869473008c342839506ce18bc5428011279a28e41ac8a69131a060c0b9906e94d34f3451c862f150a4ff4bc389b5030a06e421795b112cb5d84544856f0aea15ec53b8a692ef6259249cd7972f3124be3ea891383365eda391c7070d321c8c99d96d88ccf061c33348c78d4e1a2a44bd2f10c4652fa162c2c507da5ee2449c047042121d60b6964090cb56047bb4845823e3ad23f7c0ad125e58f217eccfd05fa07523efc49908e6139425b94a10a691c861c091908c5f11ac3aa4241831e4c2210ac8330481069610a81a5104a5844a4d41a5904a0854317872101da51142f687df083606923efc6630b0251142f696710ba2106cb1492ff2c8653b4b1e47218ba24ee4390884515451c8639095bf29351c863278611062e112c3a6466b877a0efc5c4462f8fbe18bc33580ec8c5f1f7cbc893b919da0f445bb462d8806202210ac7df0e424ee425482150b4a18bc31693b9104a61548a7462f8c5e63ac9dc87210952345c33580ed107a59c468e8473227a106c1a4466ba89e4ee4c96462f8b4a4ee4390864f017e20f4bc886632c2218bc1e28b870d9e19ac8a7462f822e339210ad44f0fbe21943f78b4916ee0854412864f27722e2408b8b7f0f961c8430686631ce616045718b8116f218bc42547efa7721fbc60783c518011fbe41287ef2b96045457090128fdf209433085eb0e4212a433193b90c9e1fba432caa315b24ee4422c3c515d11fbec2a88170c22453ca2f862d202603bc5748aa3078a2b623efc43d01da0f2c21e944f01da4ee41e48b888faf066c97f461f8c3e210c33047cd8dde153a3c4c09725c11c86a2787208e9b0d44887472187522df439080ed27720f5c68747218e42186ca2247218c9e2104687872115be4f7c60381171a0e20f4b0847218e424f7c60347218c9e210468781171a0e077c08d883d0cc61604c538d088c6318bc43a86312a911b5e307942c88f3061c077847903d11a46b2e95ee8cd74f1c33095bd0bd6205c3c492da8ccf183c036956c8c5b303460786cf180d17969bb942e8b6b0eb413297068a6f438412790be8a2f03c4c6e98c5324513ee0b6978089ef19e43ef847b86d20eaa23cd3292b4511a63eb836488cf58042ac85e313d51176017891287df60641f3419f8032008c0cf97b686b7165c2934249849242fa1aac5bf0b7218f4aec42fd8092123a120c6170eaa1f042ea87ef0d46539c0c094ea842b2ddc0c58b48834b06ecb2199430082) (ReplayFast.packedGroup 6 0x2ce05980b52ece28fa08cc073221102ce0ad811901660e6429c898d016a25942d48a2f087e20b4231881c8b5332cc4c085a91466188449783bd142d16a62ab8cef283114e605a8a89146d145e48288e52d0227ea1ccc15b07323da2208c43508224faa1ccc15b023202cc1cc973c88eb09541278ef287375b2c07c89fa87332dfcbaf89650e920e644d9941913610e665bf839914ca181cbaf89650fa2280c41498b687332dfcbaf89650c5e1d7c1cc88e5120a6044acc860720d10e663a48b7f08ea62e450041e18c0e11d44728f3a816704640ad975d1ed2006400f81110166193c05a896508d611b41cc85a90c421bcc26e806903c208b4419846b0eaa5d9c2b28a37147a566448289110a7221cc3a49577026a030c18587a713c50e6623587550aca56b411680f1209e5d9c51b8a3d08e628ca116d7671351083631084dc8167258c106896d12ca02d44ac855708d61d5441980b30022007c635992b0f6e5734bfe9528841b1d7c7b441e181e233f208cc15b2ece3dec05a896512b208345218399146608b44c0839b1352078408c439b8c4224bc1db8a16845b259405a8f7b12b208341cc8a331a66159437a89050c421a1433d8023003e00646599769022226a41b58a17045a03c4c62900307363ff21ccc64f016a25944ac8565095216bc05a8a4312b2259400f801913f6044cb2d9058841b3dec05a895900221a0400f8019107628cc10689e3051e0e644c0809b00da01cc39d8ee88733259405a89590aca11ac67596af135228f428b86432e9624a41cc8a168deb11ac37a483b8b2a56b237ad5990eaa28f20f0c74b13f5056e05a9767148d04660c380f10aca12d40f040b582b61bd405a811932e6271a08cc1df02b61bd441d8a9f016a2594340801f0cf60064413875d142604643a580f920c91e9e39e87a68deb1bd441dc0b51076365420d83db0d021a14011801f051e0da468b46f5907a3dcc37a80b512ca27ac4cb843d078a06524f5c9eb132610f41e28a2293d706e42b19947120a4c9c4259693083e52f421e897c907b02d4340867b107a51142f589ea9ee711acb57815b016a2a2e34286730f8e55fa37acf73151602d41ed86810d0a008c00f841b087a5ffc37a836b0522268c8f589a09ee73dcc5455077a3ea477c15491689ee702d420d883b003e10ec34083db0522008c342836b1a2d33f607989a2967f11ec4d84a8b816a10f44b2975d138602d41ed80110d021a14011801f0cf600641b589a506b2209c3ae89a30e96499a1bcc7c706f127ae3ae88168deb0044011801f00321bd205ac9eb016929d6bae89b6943f03747b946fb8792264a37ad75d134911ee3119748816b056c05a86fb153611ec50f899b0dea2a4c59f92ca943f1bd4549862315365da45158a8b0843108454246fb904a56f423d46f588d65abc1e4899a88f702d40ad896508f61bd437d8a1f13d62a6c53a860719fa266cc748b3f920a4c9ca048a8baeba271a534c9bf022e29fa51cd75d12e5287e5398a9f152e18342ae8cfd132e1964482932714375024bae89c28df702d423d86f50df627ae1e580b48df7056c4b28a9b153e2a4c2b19599120a4c9cbae89c7321e03e450946f588f6209437a86608b3347147f4829f2431130e50980bf134511ee05a815b12ca11bc2dd847b0df61694a2784c30b325ffc0d28641036e286c1eb89ea943725344b9898b0ac20c8c21280f1018661824f5c499150625c44e38555033d1bee23d86fb0b4a257a37dc11b0df611ea395c425037203c4061832330c11bee0ad8a750c9e130c4d881170b322992261c01f003220bc33085ed14d111ee05a815b08f60f2c53a447b88f61bec4b286073022241447296cb01d24c9c32284e50aba02d40ad83cb0e5628ac210975d0986271a395c72b0fae271a395c1b92d7e284a37dc96508f6157405a801f00321bec39589630b525d7441189b3022203c482e472b92ca02d423d86fb12ca157430380b5041a27ac32c89111186571c4aa872b084a287c4d149eb92ca181c0ad89f512a6276cb6683bf147226824ead1ff245e0a6c94446fb8aba181cbb88a032a36108c993975d136606e4b9f447b88f629fcbb886fa933b108c90146fb94fe056c05a86fb12ca25ac2b0815b1536007c00c8a0b02260efc5118193133a4bfc4df499d8372420c38a46fb95360f5c4c9447b82b62a6c08b975d137d02d6bae847b12ba02d44ea815b14c625944d683d9130a1beca278a5a8df70f644c285bb08da1594c1e86fb085e242450d88d72e9251ec3118a4a88f7056c23d46fb88d65664b578a56816b056c05a847b12b91bd62f5975088f7298cbae80bf135906260dc98b0816b062423d882508de16ec320864f14be046c0ad8a6312ca004433d86730032267466d80b50dea03c4527906125d21bea4cec46f0b76190432786cf14964ba452786f58022006408b8cda88f7062452f896508f61d2c4ff447b92ca296cc7a90c8841b11ac23780e5318d06260c4820d14b5067e0dc819e841b20bc4b2801108de16ec00c947d0b3219045258a4f036e12642b085d119b626140cfc1872f9106264b281892ed6292c41184990aca11bc2dd975d0c8226b40db80f131ba27accab87dd1435062608d8189002216ec3228a4f2ffe1eacad7820d2ea906264c289650aca056c53183c5143626144ff893f18e2)))) (q (q (ReplayFast.packedGroup 6 0x9a437f50838c421362834c563228d1bd637a8f7485b71aac16d92ba913b1adc44e50659136611cae75059a15a44421f1d27124be0f8c8ff504f86e24642261c46d016633f42614fc983265172754c047042527de2df956693b7276c4fb8ea885970b2c48d4f9f87b64c427adc4cb29dd3cf61eb866b16ed1c963b287070a0a1c9279bc23f00a5212611f884900a53a9e2dc85ef0bce6414c44803f09bd276e27f89da9d4b0974b854e0182e61102029c6b700a5341601f990499af1a5411c86b70db131be25480a088a30bc42284af58f0a284e387875c941f17cc2f381450365282e027812300ed27963cb85b0917b18ec2dc89e5091d1d3e2f386408afb049427e857c8d731ae4b7788bd0e9d281e14b8fc894070a4c14d92bb1eb528065008a031f3e0a947d84a0385760a9c8ec4a019f6a478c151922a93ff0a6c1568f8293f7093cb0b49f78a0a3a924edc5011d4d273e9949594934715dc2bd8e0292f716e432049558032007c087492f8c0231ba489c9130ae615bc5924913964215ec70048f1b0ba112244dc89b2b2242141c490b2913756441c08385211109fe009801d003e02b49a54079ae4201e210dc21b113609fa2becf3b095e4d0c478857c8d131a2418b8d048d132bd418c8b428c5b554c66b4585838e0fea1ddd52b19c50e66bae80b307320eec2c8846f08da130e00f8019021e1d5c2a843bb9a1a0e6605983990776280c1e0c58128c10eee1cc8a0f016611ac00880192772510c412944f14265b7430998550cc625ec5008a070b1e1b3c2398955013601b479b439994160eec1e089ff016611ac1cc80e90212268c261897b283e5d9c50189fb2fb64fe4c8744c381660eec1cc810907825d9c26194752e9611221ccca0b07760f044ff8689141e02cc008846f08da00642a8854b2a821d242a985851402280c4d9890b126261644ed839912f64d449718a0702da53e21ccca0f07760f044ff8a0b2eba268c059846f2a8228044d98905264e50241cc441789623cf21e0c3bb141e282c059846b0782162ca0f8a030ade209c8a343c1877602cc235941f1402283c5058a0312265eca1ddca0f14160eec1e08a01122626ca1e0ca0b12aa0eec059801f00320f04087892e87830eec21f8a0f12aa0f0419389db0616105c22f43c192aa0eec507801f003218b450989cf0782043a4e7ca0b12aa0eec059892fa5de280c4958913920a4c9c48943c18c42282c2bd846b08da10fc21d81ef2a2227dc074897b2586244443983c1026a62fc4e7462d8776282c50789550af6651c48589310c59244ea319973087a27ec4d1884b13ed18b650780b308de11b431685510e921de420d871d2f0918b600f8019021e10fc21d951113ee0f144bd43bb8732282c4aa8a0f0af611ac4898a130c5a0eec961959912f65abc50343bb8c42400c4ff895508d611b400f8019122221cc82780e9021e04d4497806913ee13741dd86f9139d413e48589310c42283c059846f08da15443a4877b0d9a36aa316c9131426282c4aa89ff2006283c2bd80b308de11b450089b31222242c46188731262413c2a8874928ea20843bc841f0e3a18b422a504f92aa007c00c80e9021e04d4a00806912f6063c9704913941e282c4aa857b13fe651c48589311222230c801840513fe115420f9441084a0f5c3ee9903134625ec48987490c461dec3678a00a007400c52f89ff06362572801d003141e0c5c4b6500386320cbc4aa4f7b8f1e587a669c82f2665219e41193dc86030c0443345df8e6e334a298c5df0a613dce222994a92cb00dc4b24da1806e36827b4c7dd233533be67794c89e771a5cc0e4b3d8fa22cf2779c0f132491b7e32286de943f16fc50f42c5b2420b12769c6451da53af60348ebc8fb304e43ec409f807a027a774c82329e127ae23789ea8a8b18ec2a24d9585a25d3a699c2dd2d3902f605e98809a1b5d4c0594cfdaeae02ca677d7630165143e18b831101d909de13b850e99d7183caa64ce58e2e527a5bfc443312d238e19388e29673208cac74a898ab25f3a519c5592f3d288e079986e943f17ccbd345078c8e141a4f5d815016526ce30398e893631f4c36096de931b15c4cad496990d221bc993890b1bd12206197888108aa176cbf949658d3a58ac0fa49298ada15e4392483d808a1254290964d2a3d20ee15682b31ecd207640e82350476090c8be481d903a091c12791ca903b456c12a915c83db19042f981ec8f4f155c59c46f5a282141489a46f38d325b622d4d1510b521d943b491488b5344243b091068a73188c04781ac8a2f455c8a3876322a9118e33894e087374b442fc9424845b208c40d415b81f210ac0f240b3aece02ca05ac5eb102d02ce0598827045902ce0ad80b3017e02d4517822d02b625944ac8825147e1594c1e842b13f508b6116815b016602fc231422d88c608b405a8517147e25941cd8a330b465dc4c7c8a36873708b405980b50a2e28fc304815b12ca157432c9147120a1674472839b146d145e1169447045a25a40ad81df016a259400f801902225e44519895901e2004400c898101363392116c0b3016a08b405a8a4302b602cc4b295bd147e18242318a1f146e145cc08422d94861f84116446382b6077c05a8965003e0064088895901e2404a116ca331a1a584a0add75d016a08b2059c15b277202ca1ccd76713f5) (q (ReplayFast.packedGroup 6 0x53029fdc2b91edd2bce3ea8af2a7eb064403d81b2a7df14ac293847f2ab101962fd86cb00c94fb60fe81fb04dd4fae18c94c088cf206420f846699970cac66553dfa95a52729c6c4990aaa4e329eed3dd062e0c8c66f53dd95f20c3c57453d59622108c57c4d138abe344a9e2c6a909b544ae2b194e495d72bac0ca5071a0e244842e1912aa76f205c398945aa737111440d538b85c24b141714dc985c23724171506d81f241b40ad44c388de130a3f9c6790fe54e0e0b6985e95d70c64575537781e65b1a9afc55d17a91fce33f875c884f0c6421384548cb710ac6b5446781f2119a2a3c3190ade1dea103c4990fe507c6223819b0fba164c10388b103e218f42a393af0cb617ea9a8c62301265e929a6d15505ae3dfa99dc19103654c963b7913e908f1aec3fb47f38636211a2dac1930c4a532c3ea81c5106e5b7c3f989230b693bceac6965e9c4715ecc484e21884634c270fc7d53275386640991289bff4fd459a4de1a69a56da6e1c27921ed366642582792faa21ea6adc49b27f2597a689c0f92a6d32361878c8c98ab1a9435787f497b35a9c480916c967b15440594a7b8a3a0b9a53cd3251bc229e4a318dc294f34c946f0882714f629e459e840318aa2f649af8e232afa5df49e38409277e344c398978498ab4c946f0843d1b324cec9a88e1f0c164ddc62a81b9264a378421e8d992d26107ca8b818b1ab629ec53c8dfe967b4ddc62a81b9264a378421e8d992d26107ca8b818b1ab64d4470f8a7b14f22cf45ec860b26be388c6ffcdff19c63884a258e190eb61d649df957e967b4ddc62a81b9264a378421e8d992d26107ca8b887b116a2cf47798440a6770ee47114ef3a64a37846ad843d1b325a4c20f88272ee60d6499d8d12967b4ddc62a93251bc25a4c20f882726a2387c53d8a7926be388c671957d167a1d243dd83bb1de54d7e9928de1087a4d7a9bbd32532e637829a8d351277210f4711935f877236629a8d3251bc14d3619797caa67709e41f25325a64a0f245ec5333880a4cae0dc941ca64b29ec53c83cb1c464c441d98d98a623208463f98509bff29ec53c8ce3328225143a48e191bfe356c07c855d09693bce7798e189fc33f84988919905763e3a988c2b705723f1a7f0cfe123720ad494045e5817a0fd21d2d7311f110e8e1d183a50bc94b160218212a58315a4b605269a4d20f241d98b62a4d3324c1db8b66a33f63fc1e483c716e517de3ab81090b221534a19863f0bed4646c7f92c6a307460c8c882a905563f328c8d6a92459460e8cf9183055e3e52840d0810722460a83bd07723220a749605191a58a465a39bc73723220e2493452db81b2024c311950b310e5f9219bd0d7223a53f4a069159072641f2177d80d2bde2032029c2ef066e014a966c0510d6e588a503ca07245e5a947dd4a07940e47fc1578faca58b41dc14b917aa58347d414a9228a2ff45fc960829d055243a2960d0c3052e43028bfd0c721da0a5487f516db00645b4c2b922ea2db570c14b9184a2c311b42378549016516de2db92c122c20a5c158916ca2c345fc1529160a58316dcafc82b72f7d47e6058828e8beb17a42fa509d851a02ec0ec492f8c8e24ba7d4c00b3009344648d88089a131ef440340fb81f6346468885691a113e8e7d1838306e248727d1d09f06da4272503c299052e3f3a500ca011f463ea414c8a069f533e8c8fc82af1f513e8e15882b305363e8a936d8f7221d33ee30c86908eeb1dd41d7816319f531ce63987f2a4cf15ac239850aa1ef01cc87b483ba4ce20ec86882ab1ef1499e86198ed1ed9475e1449483017607aa851c6090ca51a4697d86909ec70acc8eb4f5d9eba0a6415390a29ebb3d7414d8f62a4af4aec3389846a1170a2c144866f26bd1a463489416a09f65ac827908aa2e745cc1c3836f213945ce8b99080a4570e241c5908aa40705cca7c51e38d5e560a8efd33905160a24b1680bb12f5472e12f9354a38f577485e450789ca141a8cdc30b025e048c65c518786165a0c15682ab1fd144e68a49139095a4502875c6c12e1643aa8aec43122b914de29b8243046a433a05ac0b50cc145f62c08662a2a315ecacd92c2a22315ecb4c92c2a1d7064ca6592f10e0143562bd877c86730ce4b49845b22a10ce6b49845706720032862d6710ba2060a006d06f001a32fc4919072801b0034837d0d5222241bc1c08385218a634488d50d586de0dcc1b683712256431cc689070a0df44441c1906ea15b07040ec82c107f941ce83990c7070e41c2839c3810706419a65fd3b7070a0e0486a4ad38c7e0b44bf04acf997e2b4c2b78ace997f15ec2b88cbe801b41cccbc9341001a6012839c047308e19c49be5059a0e642b482c83df21d5457607781b903ca4fe4ca3515babb644728a8d6c905ae64aa8a6c7452bad1ece126825322f90d961b294fd0f6664ea89dc10903dd444e4108808991b0c94646473786de0dcc8e345df851a562414581cb0c810fc61f89838885b1cdc2ef9113085a10cc6165113af1a308279ecf3d0cd633b2885d78903e543f6bbf94a330e516162228584a1f31a5c01984769d8743e4093812f1d8543e676f8125200143d68828ee502523dd2063c85310ba031a878c69504a23e2a872c66d2e3d438e3dd87b4912300a444850d9827658f2864c9310eed42ce0398f7921ee0a7c86850898d4a) (ReplayFast.packedGroup 6 0x358e3af8b512616358a6cecbcf29c22ec2333c20729c22e32288d3b9083a069419183c1082a0e840f8989b17ca2eecc528b5a83e3209433181f132590e864129435104a45f428883c9083a03b419384150cce3674036964907a20e826cec82525d251b2333c8251b3a0f24288866700da10743af80ed06a24f02333c8250cc2187433183c925d237740f883c51afd144641292e90a22626c1e48ddb18860f046f683d10cce37ec366861d29195016a028666a8db0f446ee4511904a198c33085ed037607ac2f38415083a0694a41807322aa144432053c1864e3c82994c1891a850e866dc8def07424ca49e04d9da8da3672064d7a92dda032204fc09f07594bfe0739557015a17cc97f4d9d837656ac00c8d9cab5706ec6ce95ab0012005c02a959aa783159c9e054678c1a519ab2dc3d11bcd5946b268aaa9b030edc6c05641ac822f22963d81b258d59361e88b1eac930f44622564187a237eab1ec66f2c914c3e9878b1e99ab335458f5631aaa258c2b19cbc3040e2e3a5eecbf116b6045c5ee562b8c8e23b20f6c1bb088a0e6c0f6854503dd53860dc978e9d63049c0968eb09e9b04ac7a6544da9c22d3a859c1d321652dcea26865e80e32c7c6ee856d1bcd01be038806b00de2f5a038cb2900e22ae256acad516e5588e016825109665c8c878550b8586574a791cf232a1558760b994e4ac371e9c5a156178a3e16c2ae6d5cd0ad2155c6ea56138ab615c46f555f982725f1aafbc2cd18d9576e7058e131c4a155471655d7837a19020b3c16706c531ce9df8c72aa1749ec79284b124e51ed63da92d29bfb37f4a85541988da11bca0c55d38e26177aad5c0132b5531b60588c6c855739dc74282ab1c8907de17481f6ab9b37642aa8deaab870f6c1b454c5801e00840c153b7a826205a96bc6a725ad2476a9e8f6e8ecb035c9f094c48e4b1d0c9db43358ae2329a17ac69705ea1d94159811f0e4a247419a55bb85723f3aad8c6c732795096149828ca6f74dec87f5231a3ea48c47e246f38de658cca12405b895216c202bc05700b553a602895a2841f083c99f866f2ba54a06b2a9280a8bf0454a2f94e8a5035ef497249138af2244a8fbc34d01b60d4a8ced19d054247ea791d1f724ea12cc79151f7895a12bc7934f29a3ee4a02785cef51e520a8478554cfae7602b4c2480e7008258a293ed4cf24f946668cc82591de956bec7f919f079a2f2aad6d8e103b947de8cc82a123ed533e8fa82a1232d496628280ca8bcb02f42f294ce8a1f49648cb837b21610c7e194850f063e3212acdc1a325fd07ce0d181f2a6f7566c80240cd8c0603d2064c1970759000e06480030199396e0888e5b26f550c6a188a5eab4700a403b559f825a3b929b3c1bd03053a7e04e80a10c4a336274cc7070d71396e02e8110913304bc89145c39d3e3a642e18e5a85032264140445188a20bc49b3559b82463b822d5c52d095216aaacac4a90921564608d810ea70b0a7c9c2558f8e2e56329c2c03127095636160959e8d375c3401b869b08ed56160588946ab03099411540c78052029c0639954aafb00b4b7d90f0aaf713249ac40538ee6014a48ac24b05d2087e34a86b719ae245448b936f110e087c0008f8aaaf31e0c4814b219642268e2b889a28f4f1e9c598557785d21adc36c88fd32ed55b63b096f0a8035004c328a0aaacf08e466b9633163155860028076aab31aac1699694aa93029caa4555389fe5536abd80ccaa930484aa440cb8066032c23b554b85266032590cb210ade5eaaaa4c4ad09fe1a4cb6d4b21966215d459055378d5255d2a92c23132f550060539700a63f0f2ca004d8787964c7a5e6cbcd16a108666c38d49043232b2a8fc29301cd546e01c9822aa2f65a4941550babee38242b58e1aa9e315ac5974bcd979a2f5aa77cb530ada2d42a76d4ed2e1e03bc07c8b16a9db2afc61e80f3182953ae5de81171765539e08b8b2ea9c32f0408b8bca8d7f05cc30286bea9a70a7c7e747198e261c64a67d3a5052153260b48640a85f373ca178d6ca97f2d4c5ab847316a152be38c8640a95b2f6c5ac811717dd5286b8c8c3a981b01b430788d710ee3032a4fc073224d527615590c6a7f7449c9fd90c6a8f70a4c1a8545dafb24cfc02381aa981b552c36b4ac797fe0c646064abd957a0c645634e5581de03c472a544785260a5414c90c72b0a3dbaa22c5b930765ebc2fd4cdd865e0c5c66e42078ace1b3c10350fd8c26505c87e93590d4609c21f7c82307dd4f7e9ef94cea62364349885427a2c259428cfc44b233d15f6017857c93ff0acc4ff427f801609fa7bdc1431ef550961229952816b209405a50f1805a43c287cc50521f1438e3e790e29e7700bc79d47518ea61d443ab80b30d154fb667187510ea6650405993be8a13191c2844277a7da09da5afc5c116bd35ee0e09916996b20a46bd4c138af2509a0d4c1a91969067e2ad819e8ccf15843334845ab76304c09188449ac72d2c1038b548d7314bc18286b89997047c7684c5d983203cc629432b9ac630740798c5c863b0cac665831d1a4541b6303906c9a1b1394a12486790ce1e6c6864b3d88da11bc59e544193965492a17c2791a4113de27b970aa77720cc70f990d0c4a5da49dd542d8c0e1952a12c55529a5506e215989ea833152c05947df8c0215543ef540187922d729fec42b061e))) (q (ReplayFast.packedGroup 6 0x27b407693cd19e220b41ca8359223a4cbc19b49ed93da0ecc6734b83880a22024f6d4eb1a3a27b41e49311170553aec89843d0772339a954c30b25521daa66fd91119bd4d3e4ea829705624862955c0e52e6d4a962db82e101d91ebe3d792a5238a0a948b852a5853a0adc90c4f059b6a3c14620524d82fa589a924c1ff2b81474e7a0823723a5034e069934ea48348fc91e92470ec6492291fd23f0eda1d9c926523fa48248fa3b5d2a50ed61dc495552a98ed21dcc954417f832605fa7d3cfa7056e0ad47bc4fa79ece0aec8684f839f06093c7d3513382320a5c87b44f7832613da3bad0d722660a5487d44f789ee1dd2a73d4e705520adc88454e7a1860ac48685383a0e64e0c65f54e180e644e29dacf6d1ede0aa47b352678712456292cc2a723d10e961d285b6923b54f4b47891c8dab05b436a477583261dd41d3514d83960a0c1ff4e1397c603e45cc4b218166162c8b0491388d6507c05946e992262c8459294f1168508963748224934753f440348478fa6211a2dac69724b1104620885b4883303948a64339904e106419c49139346244c709856d1c49273e4e7849a89f7499c27d96d4936b02844da4d3ba76a4f9219cc33908c921b669d886d024604a47aa54bfab9e503444d54a18dd262a2a4bc46d08d6135a99dc0853025488e040933a9d0f0ebc7438064944f46fc1268f40898b131451342438486436a1f0d22307c247a2a46c6450c8629e2598c11716612b16a738ac4a86b05ec0ee53ef908659c29dac17d276a22549794363a81a581c1b152618ae24fba7d4d1230ee644926e4cdc905223ea4b5a46d184621b42900d20124c129ee28d8a7a8a2303c4288540381ca5af4c55804705bd2d0600f80130016006c5a04c7580c660ea5a0d8d316811b56305818718ea58e2368c6d50da130366068908a7df15ec62b53ebb1b61952833c38920cd4ede19693b6a7bb18949e9d3ed292d4f06411912ca76f0c6c6425291a5220f7c908535f8aca37b2262c7e909894ca632885750da6636a920c76124814c6e035832d22a14c2e03491508e1b1c342b1935e8e1b2f942ba8bce87370e6cb18870c88a308f422852db90464eda966c2312b5d031e08e80c6843f08e410f4915852a24526c3c44b1b0d2f8606e8be093ff0acc4ff4f5bb0823d6a326c5550c994b1ec9692c69bfb37f4aed49138236244a8ebc5bf2bad0c7e149831ea2fb1a3cab65131833a63c21f7d76707dd04e609c951a8b3701c42cd50eb80e25b3a814c5212a6d3c1e038992e9b073d449f74cd3848a4b325f0d75925b5280e875972893ff280c4ff4b5f89f22d7a448c24511212b4e1698ad282df10140b74bdda672246c14582892e6202ec294866f001625ec2494b958bf2234c40c48e39ed2112466548db80e644c2116c823045921a62ff8868907715946ef462d852618b4c1a883a91673eb415c91708fbf0a4c3ef48698c8653023efd1d700e51cae9658440842f174c07782168e3f10ac9f547158c863782190c31306423212318c5ff2df918ae22395108c5318ac31488b31339174614993dc87530c8ca6041f18aee15c46e9419f84aa08ec87040f580e64552038c41b00e103362f3931b128d01c64129671019a10740d28415104a07c407a93b9293617440388bc1169e2f2c5e48bc50f72067c555930d2c3202d45df991b1785067e38f85d1018615cc67c8bbf30f6067c5e1407180e20ea431883d1163e37d46ee8dfb2c3205cc2b5871f0a0e37ba318d30d2c990ea6a4d8de5162a30ec6d7930d2c32061c6e993291bbd01c608d965b018656f41e88df51bba01c46fd817308e60c9c318419f864e030c07884e50266238c434862b1b0503d6066841d034a10540f8949b104a174432785a52b9651f49dc819f17822aac5e58bbf17862f1406186030ada11cc07a419fa61e596c06183a907a237bc0cf8ddc8753596c61e8c39188a30fca50855b0c1e03d2066c8252ce210740d28415104a07c41e480cd075250d4a4d85d10c9e1c5439587df261a586433180b50aa61d245ee871f022e2fac5eb864d17cd1f7e08b8ab88e572a8498687de8e2b2f7c5a99927155d0ea6a4d85d10b4a572ca3e8441155a2534557894b1562334c55c87b920521d24116c8f1045903361e480cd277210740d2841503e2526c41285d10c9e0ea478380c30fbe1cac0dc88db0ae6045c38a8b9c91b72f542b688da8fbf2d745ab8b5125be2d6a395c117177903361e4841d034a10540f8949b104a1744ae5947d27723c1c06180cd1b0e15b43ef8be10e562eda3efc56d01861804239917d084a06e43ef8715172945f65de8bb501eb1ee407a40cd96ba2d545ab94ef297e1ee40664f0787962f7a6cec6052805358e33695f28c9b11cc323864c960715ac5814ccbacfe206a474d3d331121eb246dc71517351f7e078953110d2030cb34419f80da1264078819f0fbe36ca436cccb1d81199e11c8f068c9b126446d4631981a21b403698708c1b53ac5a641f1904a17440f8451189321834326818b0f9618c447441f1904a584420d8825286a07c4b288825286a07c41e483a187962ae20f8c825286a209497483a103e22efc5e585110cc61604b19451183e20e8441295bf179107c69dc8511104a4ba41d083c1313210740d28415080607c46b18d9d0cce0f2c5f34667865e03c433397c31779) (q (ReplayFast.packedGroup 6 0x2e22194c41b02b90c760ae89ef07920c745a48a5306510c760ae831d080603ec1e48b79104206e41e383b313922ddc6d18b7d16ea41b45c09941170e37fc4d9431d882a057619b815d063a64044258aa328c60fbc6738b49181602fc3358b8890970c74a9681c127ca27b407d987d270519ae4108ce322265164635431d82ba0c7456d83371546278455d81b901f619ac56c842f2b2e2b82335c15d063a10f40768953066e2a8c98883cb15d10c7607d884b12ea27b496589070dba19ac4cf831d13c625da4cfc0fb087a209c325836305de06924bbc66b1096077c05f831d19ee51d49888448863b03ec05f80ed12ea27b42ff8643084a101489694c11042208c18e938330fa3a2a4bac17d28aa4f943de93231705212e3358337109627b44ef8b89017e10f41dc8b7690970cdc5bc89750cd603ec32185ff25962414993884b16ee10f407680bf084a2e24410880719d24fb4be894c08cd70cdc3358b4932e631c419480ec8cd72e1433589e1133d19ae33581012c4d19ae07d833712ee27b496589070dba19ac0b6893d0f6e4f644038821181d19ae07d833712ee27b496589070dba077406e866b1812303460345c788e2171c2e2816d0f6e077424a880a92ef25dcb2289a1133e4eca335c62301265faa1b2d6452765057619b815d13c219ac4f689df17120d94c89466b82ba27841b280ed066e2a145858b87065e19aa585c97501da17749f68f3c8cd72a1407d815d13c20d9458581dd01824b2c48589310c8603b419b857b144a03a4335911317120efc3eb8b768cd71c743fe8779275e1d245bb8ce30cd52a1607d815d13c20d94076833715092c2e07d833702ba27841b280ed02da24f43db8a85900e202c41088230e3a2e245c3857b065e595c3a488b1077e2dda4f0c0fb249a589c63894c313da05b4c3e83632b9224f21b2d97302bb05741b284432e825b220aec15d161633b44f08365066e2e240e080fb27ca27b49658905264e2a12585c365066e2c2ca3180ec961703ecc8081c107de54b40b683bf16ee06549f2857b2a4227b24f0c9e118012a1624d8cde86cb057407d83651806303c4f08c010fba10f40768405150a2304a0a92cb12566304ca389ed0aa6333a542ce2117fd27860ae83b9181d0d960ae89e106ca2c2c07d8c7319da10bc5428ae098e70d8c07d8b8302da05f4a2889ec97070774b0195dd23c6202a585cce1077233da570c9ed06c605f467d960286cb0574570836519ed2b8607d81b915c210f4076842517052b860ae811b087a03b457083cb1a452b8621e80ed0fba3ba4411811515c2101482449e182ba0cdc5c483b916ee0d9621e991282bb0d94639833702ba0ca61d98b7682bb0d940ae8c73076630020aec36518e6046c07d832902ba27b45858ce113c210a43088cf510424f72585d901038203ec08d8c7306ca05744f685ff0c8618949b28b0b02da24f43db8cf130d64d7465a841f19ba0e14a604cf182f6070408d96552aae4e448894b0b8382075a0aec5b92d5e05f458581c102b92c2e0be94550c4a1a44a7e960286532c2c21280fb0c8617fc54284050c2253040ca991906510d9663980ed279a20b46788365225a0db488e4cf1866e31cc07693cd01f62d245bc8b77085e2a145854c73866e3334410843d01da31fc671911325ae1c3c674990d2e9618944238c7299d310145bc4ccf933e26846048d1b180d3336410912c98ef65940ee4c0d8b8224bc23994f906920e44890450983825954a5d851f0a11302e0e094fa8823037482b4337866e0f242084b85aeba2682585c9ed13bf1f04a71443f880a388219bc337079203b21e2c16d03b90cdea31833719c2209c68883631a2d0cde1e28337076e30044ef89dd037610fc5854337a8c60cdc5c289ed1816209c4d196872239302ea31882d0c2e44b41b1869122b52e1607d92cb120a4c9c4258cf7105a333c24d8adb08ca0d0cad24337a8c603ec6768ce1105a44b419b89ed2596241499397f719990cde41686170d22435c1ba833695cb580c3ff904e93e34ecc20d964493df106c0764977837649340ec81d712ee25d40bc92be90eb15dc60698c08e43556cbd6880a8c23190cc6f8de08a131464c4141a598ee21d485740fb834a03ea0aec15d03b503ee07d8b850a120edc674450981f64cbc208c43d01d903ee3088ae513de27c420881bb2abe52c498394dd1a2a342c074810913da346407d84e51a1a1424473441188221054390441199e2302c6908411321133c66058d2113e24c42605c72118161844572841b017d1c86605861115ca33c469080bf07721c82678cc0b27fe184457289ef13e233c460593ff0c222b944f789f1287233a431294eb2d9233cc208996101da11240b754eb9816184457289ef13e2037468a8117316a34829ffc61115ca27bc4f881dd01ba033c06c8d15022e348431296b913de27c43088ae503ba033cb0393468c234ffc076861118e253ba70cce19225918469ff80ed29d633cc605840529d633cc9ff80ed0372507430853ff887a33a420d94eb19e60d641b196748e4310f4674441199e64ffc0bd841b082220dc1b182ef0e4233a29ffc1c527fe059c20d88372bc553aea3180ed29d653be1d98ce8a9d7644ca498d20a65f0f245c24d1d820a536a678d4392995339e222839a93db27b40768cf1087a339a678d4eb1a3a) (ReplayFast.packedGroup 6 0x1de4076828d07322084bb38a3726b609e445940fb8bfe17041b3846f013611b405981d1244a19ac48983c50c5e29ccb4d847329f2195c0b989972e964c1c07d465783a2026c235814322690d9e0e8809b122602cc008846f06cd18be200874903a20c2cb32856f121624c4bda877901da1c74213c41d22250b8e335862f05c6295a200c1d1013645840a18b3c85c719ac17189850c0a026c4898a4f14b60744059801108de17040b994f914960d9e3109541027e5e92171c6050cd6026c4898a4f14b602cc23580112d5e4d4452b8a4b29f20e2c36f41d1aece0e640e8882d0136244c3358a4f078a297c1718681003e0a44517974512c507461e281d113ba07441cc82e30136244c1b384010792262a200c3c90c0a3b4c20086511222230c30384030e3e109c4b98c7112f910062b786051da6195c485893108020f244c34401813602cc310858b1642525c3a486cd0a8d0d9e30286fb03a30e6404d89130c0a0f14059846b00225abc9a88367152e29c453f8a8d0632074458143678136244c059801108d65abc9a8868500465d2c1b383c508022a045398a8f2d3611cca72911506fe1b7a200c09b122602cc008846b2d5e4d441cc831903a244142b7857514c907461cc83190d0a1a0465982e3004602ccba583670cd6007c6718543109607440e08413051a1002425c66b08de16ecbb2844885c719cc04d8913078a1a0417197670e8e64a423587550cd61a14011882128ea0da4224974b3116578a416c09b078a244c34086730e8e64a4bb3846b0eaa19ac3028a5f14b6293c4d68a2f0ade52341cc893f130a20845ca978685c7026c41680db05c61a0400f9767052120b6340801f051a267c076466b878a026c48986810ce60ce43a380b3002211bc236866b244a0d0c108841b109519ae1e2809b12261a0433983390e8e03b400f828d083620b42454605813602cc2c795348137026c1e2d9410165039e20294c08137039c04d83c503be28e21e2c09b01ce27541e2898b08331d144f643c581ce026c335898512e6265c4a680b3083220d4c3d83c488335d9c4c0842508d61d544c7861113250f16073809b08d61d544c789d5083a261c23980e70cd62614bb3898112e62534235839912aa03bc202903e81374ee404d40cb895a3cc204dc9d513c2026c54b80cb0ae215dc540841914e5032e04d88d901362a5c3358a5f2b32241499397671436290a04dc9d501960f143a2809a878b19ac80140cb93aa19ac4f69003013727844f789e30c0a597c48888730c8615ec4ea829313e60f143a493eb0d1e026c09b813501d2029ca0c85b109522354065961c91ab1414b0e409b93c227bc2bd89e30c0a190c1e2874927d61b344f9965f122221cc04d89d508d601a403688d5216a2994a0c80e9026610740608505290e07721e2c9f313c227bc4f186052cbe2444439857b013627542359161167a16c40749151263604cc03480c111aa1be44eb850529ca10741e249f393c227bc4f186052cbe242c498857b08d643543bc86cd0e92458459e90b501d24c2a4f7c66b0792296a4f6c0e51ea1278e54389e10cd6182cb2f8905264e11ac3aa976714ae28f4a048a7493c319ac1e4895c883302cc235846f01ca578219bc1732da9026e30b8621013611044f08173066d026e31089d50cd611ac1e494b7149601b420c86210cd6292c07380110032026c30b846b32c65d0c79a49e18c422754235841893bb0f244cb49d581ce19ac076867b0c5e622c339801126b61a14011976706d20d448b949c98af644124d0c2b72309267e899949e8cd70ce43359967133e147cbae89ea933f106c41b88088cd7106c073846b0eaa622c0ee40e780221a0433980e70cd60ce4076935b106e106c84e96a292ef01c40ec4963883a03b2425c681003e0a34172482b94020b8c076467ba8620c9c192895c89174d3c4ea91e9054a4942117d48d0cad074633d8019045e0e64340801f052210b48ed91c905f240ba073c01901665d2c008846f0b7611b400f867301ce212c415848b105a32cc08789eb0aa24bbcb0b88130c820394bb381d101da4d6c1a8842d22ed212e4b1884a92eb0e64801833901da0c44189896c92c7039c65989eb0166006400f810f25de11b424586252d2e585c072983306a1212e0738cb313d602cc00c801f021e4bbc236848b0c4a5a5cb0b846f0aa211b4059848b002216ec00f867b0ce603944a380ed26b616dc0e8944081cf004400f80e7067219aebc3976711a651d219bc963088225aca7c895e865301cc89390ed288e43fa172c2e51a0e03b20aec82119c61f440e980dd2226201cb6193ed120503eea3a96c9089103b60ae89ef066e52540ae83370652294c076819301f663ec4f685ff0c86100ca6083c713924c249dd8cdd15ae2b1c38f8ae6865303ec0ae80ed066e63ec4f685ff0c861894201832903be54445c2841f29820f1c1d993c913922774080991915d50ca6225832907b6642419bc3370cd60ca4a5983cb01da212c0c9866b0652057420180fb13e627d460796bb13da190c2ff92cb298224141e3830b264e2724c8780911d1603a44a9c1d30299212e335815d0652100c1e58c0f15d206e4a0e8cde8cd703b4a888447066f0f2c1d98cec86530ecc076815d082a278c67083cb262233da18ed4fd15c903b619480ed07920ca4076831d0796)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120c516835906a229840ff81fb03fa08044c194c502e6424c8468e590fa220844fe82f904f23fcc076996d083a4aaa328c73d01d918be20981a506a229840b8c6170f8205c413745bb834a104c24180db06a229840ef990881b7104c0d280db090628b206dc1a5082616ec06d89aa8b7700740d2841306a22984c86898303fa08040dc9495305e52643db87c12f2a29521a8c1a508260d441e88982876310741d84351882606943f0801d06a216eca2a87b914a90d4634381fb0cea08041a887c68b7707ec100945514aa16ec49e44c3a1f6435c14f8f7e834b130c0d2862f01da102c9e0462f834a07fc0fd82012bd60cf48374605affe03b22ddd0ef2235166eaf580ec8b03551c07644c3883a03b40ff80730986200c3ff80f4898707ec10084c31002454c868837d2231130e0fd82010e6d11bec9480ec88d70efc0ca41a58796069400e8a9d09062914202846b1522190c23789c50372506c508446f81b60ecc514446b83f608041e4899928aa0d460be8ae4834b00744109475083e11ac1a8848304de290451d83190bfe190ca6085ff090607ec1008403081620240d280ed0e8a1b7451a89072cc90d46235841306a21014666446d84f2101c8ff435184de338c33e86830eba20840ff800f083a03b4187827923d20d441a6953f13d25ac46e1426f9042175413789de88d751d420f8821003a283424189f9080a333420e80ed064a21a450285d504df073c13743b184f203b206dc7dd03fa0804223819b0761007606d846d0039036e783882508d50086b1280ec803b104c06d895b14b201c4a278983004211bc00e87d1327e130c526990128ea3c1c4ef8a2d083e1edc52a972727961afa261c61d0b261604524940514a100762098a6112b6513c4c1802103be01c43438683003a19f433a801732023c1c4048a2d0f8e06e41dc9555143251a43ee985d083e54e44fe810f0eba14f452e847925d62922237c413104a2962010c4130042003c4d5836b104a431206dc41314b201c40ff81fb08de26ac2d284c30232036c952446f88262964007859b149a4ee423745b78f360b92261c119027605245b94483882a6402236c3b308da288223dc74f0cbd11be08b8a6081b71a0c007867501b6166c3a3446d87960f2454c990d132110660ff81fb305a57d407642e185c216dc076441388365a4c0fd82010826116c8ad841888d71a1c33a93b92ce21f1a209c33901da07fc0fd85b722da07ec1008412883307ec100932088271ff4ae74401af7a03b21ccc1910fce33640d9436b80e2589a1b3c0db01d90b8e336965884df16e44ef87c1100a326c9b4841d0905074697180ec82bb00440ff95a88047004407d8c7b067203b4aff80dd2afe5ac401140fb837e50da059c0110c4a62d49fa81ab2786075204dc0110c4a4c4404d99092d925f4c0ae409b80224c44a3a952d0891008e1b2960c803f104c076401984ea61fc13740118ce6004404d833926b600640119767003e5cd420d80ed2eba1a0407d97850e8e27644f5851f1239026e0e880b308d65abc04d83d1130907461e5809b8166026c23596af133607441e48a6283a3026cbb38a4700221a14011801f00320ce4076841b2e6a10f41cc8a2b06d647aa08cc1bb12ed039e3218ca481670b8c0e8846f0b765d9cbae8641036e100441180b312260e641b38913291a026c08c89c7135a270c4d4860908460c640734119813602fc54f8a4714c61014a0d40b38802208c2dd846f0c8206dcbae976705c6074408c80b308320d9a059c0b308de11b4261839912ea27ac4aa85530aa218bc3a4890512164c9c49894850ca211ec51785d312b111ee04d85bb08da1224bfb897112da1814a5c847b12bd194604d8a2b12ae457450b462f8136651cacc8a92898726b44e189b72596242c49880230032007c00889510136271c1df89a5065e02cc23785bb08da25542a8874907ae52e459f897282330744171975d0b7611bc3208401104606dcbb380ed09860d4408c44c394b628fc4df896b080e50741cc41198802208c0e880ed0cf600640119767003e0044b9a975d0232254431789ac8233100441181d101da19ec00c80232ece007c008973509860464317880131ce2562317d7670bae43a408c880121fe101c1518a431eda147c4e444c38136298c52f8a2f12ba15ec8ae8398880302cc0e8846b080256cca0f963b01da19ec3a6440181361a043428673080233f4261841d0f8e1d1c40244c381365454403440185c65d741b397670c5e130c200462f81362a0c5498a4712e2271c2ff954507311006171975d06ce5d9c0e880110046007c00c840112a226b44e19261065e08bc48888c3077e2694c2e8399078a1d2469894a92cad1006171975d06ce1824a4685bb08de19040db976703a210042dd846d073227ac2a985b10ca6241499383c50c0a11ecc564605930a174c4a64401ac72241499394bd078b107c40c87dd08590d9e04d8a6915350b8e04d95151e0d074604d8a8a81f765cc261409b88d61d5417180fb03a2026c48983c514f22a3c53686070c5d07460e8809b016611ac237846d0b16550409f908281f703ec171d7670c0a0b8c33594752eba1124ba586fa81f717041b384010e9211bc04d846d01660744912830b12260f140088681003e19cc32180fb14ca2a04b4d86512652242c4eb89310676) (ReplayFast.packedGroup 6 0xf2c6344987a8a654b24c2c0170b310ff6c6f94c087f70704a9684152d920ff41fd89012baa52ea4c0ce6113020a5c14a8e7693033a1414e8e7492fb1ff4170962d23f125d602081cd2722555a4b9c339213925c67b682b11ef125b6c1a880880df01bc56a495f92da257c923496d852e0ac4909496b8672106c9b896731015257e15291e092bb246c402467d8cfa458c1b9916e85034dbc1404365a9ce449c86382ad21fd0046008836492b3004495f4957802234724aac0111a75254600895a6929b0044b29494980224922086c0110219032600880c88f6b00443da494580224b6a3b2c0110ec9244e0088d8891eb0044acd41f3802207ca392c0110e4923660088944877700441dd48d5802252d2463c0112c7d08560088214917b0044c4748b3802253420d1c0110345226e00898d8907f004441f489780224c42449c0112c1d21a600896ba90970044a6b44a38022128a41bc01111e909de0088276905b004459c481d802261123f3c01116011e9e00893f68e9b0044be241978022065a27ac01109e9058600881608e030044a6d46f180221bc2368c01129e9040600881008d170044a094673802254aa32bc0112a11192e00893468b3300449f044fb80224efa231c01128b5115e008934a886b004497941c38022070a1d5c01125a90d0e00892d285ff00443454025802200920e5c5992b0e0a8445940e783ba59e497d90568167237436e84fa8047106c01183432b89008e0088017083603ec011862527ea4f8405940238672106c325933f2f22005c17f8023039633149c18cc8804700441dc801705fe1f8463d81cb2f22106c07d864b0046188c0498fc92fda542464b8c9902da54842a98949104e3a0a011c3390836192c99f97910772005c17f87e118f6072c4139463087a20240118c97032a326464a871d0616039a17fc01113e10a368378cbf2baa41ca145c41f0cad072e19c8457039618940d5823111560a2c63d88370e990a2e62a8892840b08148dc829d2425081615b82a522d5072e146828b08ae106c63d8231067203b4a2e874d039608148cc428d80220a2c00b8457083610d463d823103420ce4076813b02925a24896845b115606ac02080dd019e4ecc5f081751b4e4fdc9f0988f0e0217a42318067051a0eacc2393412c160814bc18ef5232e405c17f9194851b08a433686790f8e4192145c23106720a34b448435051a052400b8be1051a0a2c3d38c7b067203b4204867308c710d422b83390dfa283c22d8d7a851b0a2c3d3841b18f60ce4076828d08c61024b2a86738da237043698dd088c7115c0d5841b2c5e225c2cb87f9197d0a3611883392b590a2e22b841b086a31ec118833901da4b6438087e7039619cc31793ab0b2e053c10296d722e1072e63d82310e023f246978463086a0ce496c8457083603b422d81ab25722074683828b051a072c1fd481d886a0ce496c841b0ffa32fa3f3cc7b04621c0421a801702922f823d3c41b086a1e9c22b833901da1f9c14e82b7049a3cfc4808f108fcf0ce4118945d219d1e9e118833901da51747f0881d05460ad48b58e7b2a15115e21a8c7b04620ce43f3955908ae20b487287a6905b004421a841b028a052c3f384572ab201ec29b81fd2a02076222bc7e708ae024c21a8231106e65ba40ecfc71f1e391c14e950b1f051f9e19c80ed083610d40a285bb086a0ce48c54457886a051420d833901da115c8c585ba8f4f5c2c29b44578fce1e9c21a95590126052c20d8461010e051419c8525117a574c22b47e7886a556420d8145067203b4ac4891c8f4f004420d8c7b06725ac4b0590e50f4e1c4446388068f4f10d463d95590296497420d813f012605143d386a718f91e9e19c80ed00ea496c2a68dfd2d3d1d36118950714061bf6513824f291d10d6118833928ba10d222fc2a523b910d620d845f18f608c419c80ed0f4e0b847c480b1051a19bc33b87e70dfa207411484350e991f9e00881ff31691e9e20d8c7b08ca1ff422f833901da573c44d951325923344afa478998be045c7194775a10245d23a6c339074a03b23a3ccbf10021afa1dac3b5079e362a39ed269076a0f1c1e68ba08e6f0ce449c80ec8dff12a437f41c9802217cc02e81c9262a009238fc385070246922afd2fd1bb237ac2af8df6869f1c7c1c3834e8e3f419c83d46fbb1fe467c65846bfa4ce435a343c6250fe91a1674494cd1cad1a064fb94c88cfb0e241b791ee8cf71b1c57a466b883e0ce432b80ec88af116c22b833901da19ac339c673053a534a339d1a105463e5a317c62f23423e5c15d91c48c5f18bcadd92888c5f0adc317466b88b6115c185833901da3eb48b882b5301d195e3ba8653a1ae0a7487d462f856a3fa22ddcfa727f5156e2ad85bb06e227fc84845bb9ec63e822adcf5d05360a9c1b88fae882712c4448435188260dc41a84413a4423ef414c91ec86a33d7484b4241a2de470c1538f94834b0b6c559980c81b7069406d82410ab615947124241ac36069659b81a50ac6159c59741a5966e2cac0b9c57b1c35036e71687a70ae2387200ec071100d005e20981a506a2298400e864f01b628642418a2d0b7626ac00b9307031e18941ac86830cfa080467189fd076a274cc8c92e104821e2452e875d1b56256ca5b854304da577a00bc413034a18bc52a8017001e16ec66d80db1432)) (q (ReplayFast.packedGroup 6 0x19c426247898f1229e2569c41515a52b561878b9895a701c456983c917712b4e56a840315a60f244b18995064a1154460941525962edc1378ac695a7107ca3a8ad295ab2aec569c3c9158f0f2c5de4abb802e29b64148ce327da20143bf87f091b7005c04d468ba416208c3458a6d11b523562ce959c8f9f20a4a3946e18d1a14a227bc625038a532c4d3817509ed0856305951c8397258c20a80170c2e1a4441987c10baa08544ae86e103a61f3c46a81ca883b208420e4ab3882a60aa3bed19b197204747d946598efa5ab432c41eb834607aa3b5d24125521dbc3b54aa38d2612b435a9448953f1a4c2588cd2953b3efc7b2837f1fdd279e9e789e69537258c412802129352a5e038882529360464404851f0cc526564ca8b5b32e62f24638898e952b51ec7314995932a065454a8bc90672518cb498bbb1736107c20483591b312a564c78995887a2f244ca83cb17e1265621e8bc9132a338c9dc8821292607b45dd8b9b03720f1c5b88da317aa41b45f2875b0eb213eca4c8807100a1fc42f3896307e229641878279139643a40e79089069d1f4e3e787d30686202a4d8cde5161e37ea20ec7d52916064c70f81c5299605ec0ba892301920eb400989b12b010a4e149841c95270a4cc3b40edb19e03b24bac29312e925b6149896c92bb0a4c4ae4a9185265612547c2931ead2a3614992fe81cf0a4c07341a585260692545d14d01d92a1e85680ec874b0a4c1d24a85afba03b2541cdc901d925464a880ec929325240764a81abfa03b253fd40301d929ee53d80ec94eb2d040764339867203b2539c2932ae1238e14988e287370a4c1cd4a7185262f72066c293019929b61498cca94d30a4cad8420f8526083a3dac7b501d9299614995d294c70a4c6364a5f8526427252dd28101d92966149940e94af0a4ca174a55852633ea528c2932af1293e9a680ec8e4b1c940764a4b85264d82523d38b01d90bbe14982ee948b0a4c6884a4385264392520d89d01d928fe14991e2947b0a4c92b4a3b95a603b251cc2932115177e14985de946f0a4c8e540df81be03b2348c2930d210fc614983f0946b0a4c8ef4a2f85265682515c2932e6124ce149893294530a4cc1a4a2785266382510c29326a91fbe14987ee94370a4c9cc4a1985264ea2481c293120501d61498074942f52940764a1185264b62507c2932b0528361498f68940b328407647c385261f0a501c2931ee52806c5580ec93ff0a4cac449fd852661f24fcc2932bdd27d6c5e80ec93e746f407649f185265f424f7d90b01d927b6b1d80ec93d743ac07649e985264c5a4f1c2932cf1246e149891a93c30a4cb5849dd8526602a40ec81d01d92766be980ec93af0a4cbdc49d5a31a03b24e4c2932a85271e149972e938b0a4cb9a49c3852659fa4dfd6bd01d926de1499550935b0a4c99849a985265a124d2c2932ce5266e149964a932f0a4ca414993852657c24c8c2932575262e14993b092fb0a4c99e496b85264ce24a6c29326690d0e1a180ec8e671ccc07647318e6203b24a3c29325790b7616e80ec85a70b4c0764209841203b2459c29326b50b6616c80ec858f0b1c07642d185a203b216ac2d501d90b5e16b80ec859b0b3407640e581ca03b2070c0e101d90b2616480ec857f0afc07642c3858603b2160c2c101d90a1614280ec850f0a1c07640d581aa03b2108c29304210d2e149834a869b0a4c1a6428985260a22396c72d01d90d061a080ec867b0cf4076473f8e7e03b2147c293051d0b9e17380ec8e871d0c076420b841603b239cc73901d90b7e16f80ec8e8b0a4c4a3433b867603b2068c0d101d90a0e14180ec8cb71d140764459929a03b2213c8b3284d06be41f81ae883b2b8cab44217881247fa0f6c1ed08360ce407682171b9a1024413912c842f518c0f6c21701da107422c8c650376627422c8c65084e07b46e644279bee10142134459842e03b420e8df7152a116432d8e3710421f443dd894d07924f1cb6f8bec8cb70f2c6fb4459842e03b420e8458884f085c076841d12d6109c22cc80729e6208422c442792d637dc32d842712fa649c71b497d842e03b420e8df7152a20843dd894d07924f1ca458bec884f196c4b581df042e03b420e8a9512fa38dca3a8821084e1eec2248b2d129925f632d896b324e37da32dcdf71686196c6718e3708d625ac6fb9903088637349958d6a8cb725ac5a1865b03be085c076841d1caa25f44c5947524e238dc3fe81171c4a0394a2f498b8e9238624bed049102640f232dc65b1bed25ae6fb821701da319454a897d17da262c0ca8a5312d5262e6328a951bee085c076897d077a2fb24bec1bb083a262c98388092c4a3a84bc4872492d70f5c71b4765873a09ca22cce37022e389221dc29323b25cc448d908b1f11085e6fb8217079638da10bcdf7081610ec10b947510422fcc22442179bee35ac21d8c650856524c10b443b94a6116210bc7d51bee0a4c68f8d6b0816373413c843b07922fb40c9821716864c241e38cc6842f06e410b4459931e37da21dca5318c90ff621583170bfe190c1fe4437a55603b2011c82100332644638899113160064bfd8dfa80334c1ca8883390876008c21b8d2508b2116c00b96292c86533c071805500be00644b5897d297d038e07187649323262c4138c429317262ca888447131f0ecc0ca498b9042) (q (ReplayFast.packedGroup 6 0x22a6454916c916b292c00596148ca7194c89648ab8f421e4c17348a98916577450348a7a25a455415b90d6914b02c4a1240bd817a593c170443b861e101c13c843a905320a49f6880690d31d2438e9656909f075c0ec804113b920de0dd94fa87cb13942ab842b01f20f940f38de90bc61e7240cc82100411fc623e9421295651dc3de84ed05fd1df63228ac28ecb1d9c5514511906a201a11fc5610a21014e11f80528c6f2fa431b4751b2b21bea3a3d6b505c115560178a9e8a0f1554283443792c610da1b8c1fd06e1007e00f8a8a87df120c1f74715a84a0ce237dd5f505bd021e043807b086a075c0ec81751095080610087b105fd1a2e21a86408d13208c00b88372cda1ec43a8468790464f4a33ec23f2aed12de47c84b711f2237c47988e508e6191c476811d1a190b9e7c482e68cef005c0dd954f2bda23d2319d89b293518a67308629052e0a9474746299d0a0a6c74e45fd83fe19dc33f87131b0517a641589e32be9156e03380248a7712b42598f0d053a3bda1d1c3a31cea39f41588e7687470e8c15482b71d1d0e8e74e82ad1d090e7e02a815c823f047c1cf8f47025a40021cfc1272d150d8676191052012048c772435186c23b941a883a31d8d0d861cf836089ef13dc9da82af293913de9da90ff056a430a119cedb1dbe08cc76c44a794520b221f5c26d027e0d4a1b8c0ad00be00921a8c4a723363b92162c803058a27e40058a3f132610544a6828906a10b16162871d147e264c357855b129a0fac55942c58ffe27e400582c5147e264c4d482b31f7e0dc47b244f59f5a0a6c7f444a7a3363ac21cdc44507350f0e29e83c2889725ac320441da59a1bea1d0c3a12ca1100e4ff852687d3448c7ba82b521990f96993890510fe23acc0885d92a650ec6972985c875b46bc2588efc8753091c78d43a3824e048475c439f824a1df21b0ccb9025e3d321abd6fb1f150c760bd859919b222f2184c2811109047e8828f75023e402217ec2fd163615cc0f642fd8ae215bc58e42d584ca4d7c58e426584ca37ac2b38b1a84cb15ec2b18b1684c307b4a6f8de4834b0b5420a8a2b00e505ae0b584151006258c51a80f482d705ac0d2808d03ab0ecc1e58c2a834b20140d28962839706b4afc81d4834b06ec3a389e32bba07520b5c415011a4ebc0b583cb186d05ae9d7808d02d60f2c60e416ba75e258c13c830f02d6023498f416b8896258c50691e90fba20644b1880528f60d3404895b507620694c2a8764811b02342018715084a072c1e583c70c8617fca6083c9002e258c0f4816b173a2d844f8882127da54ea0b5c715011a258c0f481cb25962414993990f01d2190c20184250bfe530418583cb078e05ac1ed841d0ba2323c04889531d15072e38a83c902d602341ed83cb12c607a40e58b97083a35a20e5d465173a072c13741e983721094ae388bf0c5224320b5c3b303d206540ef844b0e2a0f6c224842528ea258c0b58325017e51ec88041e983be112c38a83db084a112400b868b12c505ae38a83c9011a06e421283db0766077c2258403175a258c0b58da50bfe190c48683a9078e63bc5828c9d032a0244455920a82d7258ca2a817d14aa0c72046c96300e205ac0f683250792023417e8715037210945cc827919c61d241308be31c2607a2130c82119c6258c13c801708061d643ad84fb100a098445c83e506ae438c96b82fe84c3005c671875b0eb213ec3a4882104f201c445397cd06122ad407494990fe217a49808a5882d70f244b182fd011a1c54038816b32822e6413c81b9084a0f6c0ef844b17c6384c13081e98612229445488b5277a267431981e884c31d24116416b80e22b52046c71507b6077c225808d089251d417e408d82d60bf4a6581930faa18949dd808d075a016413097051b550986a6581930faa0eb402c807103da189400b9309012e0984132825d0d125b7c9ce9173102616641b08e9110064d147464361874613cc687408d8e2a0f6c17e816b29961f54312801713ee0e7c98983e9011a025c21a836106d2009433c985b094d0d8600b816b0e2a0f6c17e94cb0faa18944fb9313073e0fa404684350326025c1b08dab0d7a13d497b84a687d34eeca6581930faa0fa40ba81c487d327dc312934106d22b5cc9d416b83260bf43ea83af15e61c541ed816b12c61c541ed82fd084a112c03881ed064a258c57981930faa0ebc31284f728f63a1c0e294cb12460994343416b8faa20cc70f948b02d6259cb8242fd87960bf21d8c193069a269c1d680cd04b619f20f4c0f903d20c242f188a9109e14ea17ec071078e33241e48bef076636a46b681930e2a06e421283db002e100ca0e8b4510d2269c74596631c66179c2fe816d039e074c70a896313d2295c17e837307ca22dc45c88f711d65b541f48e2685fb01c47198e1503720ec447383e91c4e0bf4239920887d3272c46a8e2f1a2607b21d8c40307620fa2471d87907591c5620a83b311c61c5446dc3cb1af91c561d988e315b62b4c0ef844b002e100cc7d94751042236c9ee8d77083e2bec38a819491c7238c20e8ad291c72b840ef844b12c6238c569945515b60f2c5888dcb07fb0ff469f4ae195a6064c56d844b002e100c05f896310d2372c2ff864327fa34fa56dc071076635e456d8ad291c71ffc40188e301e92b6e038889715b30f2c6e74ad78d0e) (ReplayFast.packedGroup 6 0x513c21a89191056231c0a6805f0ea20aac0c187fd21f91d461b3807111ee24643a848c791ee0d9c038841903b2246420081bd118e1d4248cc9d906ce01c40ec88f70c7a0b7c1648718922f107cc81842c8e3301c441442df85be1c6417348f780e2276419d800c91b30014caf4079805a01e4b6c4805870a0dcc90e461783f607fc170433f95b63eca0e5c1cb067d09e6387846283972bf49dc8b1b12b6185c22085ff11b22c7447b8b0728ea208457684490396201c4028963059609e20e5c1bb11b24ee458d8ce328ea256c3db87bf0f7619cc16a93032a5200840b6862511a6072c98348f7a8ea107c9dc8b1b19c620844ad844518d62afc57687bf0f76062ca258673162d2366671874927722c6c4ad8cef3282236458a8b1703c22c4a471d3e927b12326004818111250fd6a2a817d2d5e255463b40e381c650d41fa48a990121c3c27d427984f22b520f7c3d1004107260e4815f25a1072622292d1039207ba449c1dd03ae591c21a4829904a20223e1c66f051d1cde0218a728e6751943e346f19e1623dc15b829d1e251a1e6ef80f118751a0680981211efd19ae7508e7f056e3aba31dc51d008a607a31bd19d0e6d1776c95896c88cb52ec4c9955a887b25f429543b5876a0f1c1e583b319390ed61da8cb10772324a20dc571026e21bc485892a83e307c4b9c43f1a37e457c1228efe866b0cd465643bb8d020fc21bfd26506fe42f21d0c3db28190ad622d87c2818712c448b89191192215c22e80c329d10aae86281bd12ed085e15190fa82d725cc15582af056a39d2046c46502310086010821710420e82010c21715560eec55c8021011a05ac55085dd077e2a9a010c21715560084205880912962a94187841b07de219c21d8aa8883751ec91743bb842e2aac010894b08160eec10b8aab011a2a849d783b3154d0eee40488291d422994a3d88a8842f00844139463154a2aa413c83bb1572338c4e1841b042d0eee21e83b9154d008619c8aab0c0a2adc1dd8605132a258c4a5880900421cc43a1846288cf24f422043bb90420ce41d0402187762ad44b1875f1012008440b871d155e59bc3a48779126a5054b3295990c1211044ef8ab88777258c4a5864f15363c1c4128aa1101200843988743155e118c08b97c1157264fc3dd8553154a0eec558863709ca119cab181b903162aa42218aa68c2f185c343826e8c530154012455d9652157459d45e984d20d322daca3f05a1034606885b50d1a258a2dac5b901a20ccc31e868d1481156e2dc8e610c521254335436b8e663aba09ec0d500490346068813d06d618ec01e855b13f2552c2f485b51c760e2c725463b8bce17bc26e836b01a218f42f885f303b6156c5108a370df24bd420d92c711c6287a2f4ce5d07163ab22dac2b31cae0e2c749455b81a218f41b5896303b50dae0fd863b0b7216fc2f380470306224c2df85b9008e060c068863d012e289c4b181d8827b034431e813d059e076209ec13d008e17bc2f384dd04d2657209ec0d10bde179c09e84dd14220afc1698e61095238f47368e67015216d209ec0d10c7a0b3c0ed40d18bde179c09e80d11b2a0b44b3e84dc827b010c2dc85bf0be6060cb3185b90b7e010c0c181d303f617bc2f3906b32ba1004041859881a3577402185e903f618ec2de85ef0bce246c26e84d932ba1bdc35286f104be283c163871b06d604f4068855a86d729fcb0f854306d6045253fc0d50ab5246e2f485ef0bce29dc26b814712360b6431e81d692372dbc2eb45e983f616fc2f385e91236010c8358a0f0d4a609c568491b8bd207ec31d85bd0bde179c294954b134a00f426e872f0de11cce1588e948cd719ac72282971c8119ae15182991d0917a60fd863d0c760394294896305921ccc16989bf008e18f44df85bd0b7216fc2f785e714fe060c37892ce881f17a419c866b081e246a4b9cae1055519ae2f487130cd625ca2f4c339154619ac20d85e90cd65a42551c41b08b619ac19c81dd1546264c4034aa38cd62a8a571cae3053e0a8c8424ae3a12a0ad483f4ae19c820aa471f4adba4520ad48bd4ad79df20a74788466b920222e448095dd08361186335846095ab51ec8748ad3861e0c4c58e447584b211d245cc45b08360ce4194c8b90651116e22d969295a3035c0124acf81b626a2561c7451cda397c15b8e649547247419c4a9f89b209b426b4a8b8b3218949114a59a3ca166252bcf3f1e4e0a9478846e193fe22d43704a5583b259540df828893e319bc50749e9959e07b465e857315a126a68799123053a43324d3c047008607724ced1b1056e4a8a4b3d0cd22820adc891455b8be617bc2df855a89ab1354c2787e91d3d254e93e8953054a0adc8b44953a41e0a748d948f79de20a9477d48ed9fb60a8c90748e783ba076401d84348ecb00dc127876487eb038c1fa48438d56011c10847a18d4e240a39bd215250a0a748e0462f9456070442744658fce0daa1fac43503b10d164ff83f511bd033619c80711086119433086630f360d140668736840b0814794434580e2210c23283450cc20ce433187a10f3618bcb968f7c8c5f077431780cd13264a3447382bb05465eea2dbc5b70df5239e7d682a51fd1237e4ff93a50511235648e8a2f0b7522fe38987149173267c45bc8b7055e0aa414b90c12bba3daa45bd0e905460a747b695dd2185)))) (q (q (ReplayFast.packedGroup 6 0x694ae5877f1e0e0fbc39a87290ca21974a2780210c66626c3c287830ea61a244e182950cca23a42878115040217ac2f686fb083261b4180809f1e46102ca76861c8eff1dfc00b894490c3208c297c1a522590c063428e0080034e8444f8861014e14bc09080c500020c0241bc3db2681202e25498f29007271c16346a18d4208023d7c3c913291e860d298f303ba0374cb2472fa6b20ccc44e88ac8e03069489345a5834a20da00ec1a52c2200742d287a110511a0e0d284450be617c4501946a867f069419f968c852b06944c982950ffa5a9a19fc1a5067e0aa41578f8c8cff45ec1ba921e8baf06944c08974852b1ff44c989010529143e9d387350ca208b43c28a0f044111ee3988321081e1ca4a3d87130e621cbc2eb83218e261cc41bc81492bba0882186cc8d0642352c1868cae86f31c44287847b2bba0de223dc1cd08f50de60d286830a1e54d433f866f265a0de2341c7110a1e19fc991847a8a1f069439787110e621c3c38987290cde1c046808a0f0d062b3a1bbc1a506ee143a341c1a50e6219bc5078683039a19fc99196028d070694380868317c20d549b44701abba069439786830e521c3c38887310e26475c4d4842701b21ba2213cdfd084e1ba236dc1a5236e49fc14e92108cef01045398676808702c402189d70da328fca5d46bf834a4492314c1a5008622cc33788a5065116ee0d2899e844306948bf41a3834a03640678367002e1b440dd81a322ca266c83b95dd04421eb2183c1a50e0205e40098306874b06941d245138082547a20ad4bb05110e260d2880a86e706942dd4365834a573a16dc1a5114d0b6631e81c111bd0b560d287ae859f06941b242cb834a24e2153c1a505c202c436d4299834a502a10ec5b919fe1bbc30c87a70bf5074e23185fa839f15cc2b881ec834b258c16581cf03a606940e7915883a7200c07a41a592c608740d2838b039e48ac16790a705320a6c8e38512834b073c16781d3071642f40d282a70a25074e0e7922b14221a34aee89a50a2608c412d87b703a6073c1c588b9117e3b5c84787e305a908764b187b7039e087435f42cf882a0b2c0e7838b07120dcc84d9171147a47c2162c4a92945087616581cf05b603d20e9c2c503a6073ca0382c505b257741678a3f0c520e2c48c88ed058a0b3c10e4919858a0b64aee82cf147e18a41c581cf03a642f2476c2c505b257741678a3f0c520e2c16581cf0536074c84d46298596073c90d92b70536495214ad0fb21ae0a5488740ad807202b431448c7828a0d2a162c2c5039e3dfa162c2c501820b2c0e784c312c522fe0e792b1071642e2162c2cf018200f44b1954b058922e60e792a1071642da289c1cf07163d92162c2cb039e0b1492892591f750b2e165896286af029c0b4c03106ad02ee05d81688597144c20a82ca8a27144c0e7992a8a27073c4ae89c3039e301451a43c38a260f0a2f4c5e905a501c641a8070913b17aca44440188021d34449480183ba4d9c0ec471f8e3e464c1c4926e8ecb48c447682bb054a3e9228cd1a91dc913de6d88c3d178624fc6a240cb81963cbc259928e819712bc06540ff94c613e4058845b01fe0d2c4d6826704da13dc290851f0a3239bc7358e671cbe1d947344519a74e1464bb244f78162073c22d80ff0696099c56140ff9202073c54884f71cc503f607e800501fd1a163de87c505fd129e34284a68e2b0a5c78944a7a50e129c9274685a50e0ac414b9216894f0a948f3445b894e22e4058845b0672073c45f836500861a1438a44f79cda0ac473244a788b60ce40e784a7054713dc40082af054643a2400d43f21fd13dea088f6c894f073c19c845b0566129c27b47ff9c7a398c1578e64894f0764b2a81bf094d0ace159912722120abc7bc42b385660aec4b842b3a1fe0acc7b746858cde22ca2e1ce610b860a5c342461d9fe20abc7a243eda646075c0b195d8877700f4aa5437b8472227216ac6930c3904a60948ed5025a3aca094c12f02523d8215cd6131bc5099616a826503d9073e0e7896284831e9c0d641cf918e073c03984151471073e12088c70ffe01cc72f83ed039e2b7a120c8c7054220043ff83bb057209040e9891923de0dec84c491987260df484942418406090215cc7ff118e0ae41dd84151456246446f43bb882a27dc1dd88c70542200487b49199c860df472542419f0e0df412048f7983a1ee460d48c7918e20043ff91531cda43441c99079039e42ca463c8010ffe454c1c5837320f2446420a8a3c8fe31fc43b6876723811fc68d9876123690fb61f683bb92d60eea1f5c78b07d5070ea9384470336070a371c5950c2a1fc423e86e33175112e94e81ca839f073c20a844a8a2350ec29442418482144414f82b9242d05a60b4829089eb16bc4e585b088d3207cc81846886ff00cc34b850526910bde17b821a858b0c2c8c384f506160acc15782992512486416292b7118e011cc90837e918f0acc157928906160b1495b8299243222cc338993906e6499227ac4f51fd20ac47e782c51fde231c459867132720dcc7df48c7808e648454e437786ee42ac1c6918886ef0ddc1ba90868db70e8c3a2461d89621adc06186da8a233eac1508fe680e3187403894a10a221eec22c4751a3fa0a7c7e642ab80e20d9c4ec81d90c7a23dc16f89a700e20d9c0ec88f7083206f44f598eb261a) (q (ReplayFast.packedGroup 6 0x2a4a1b7c2d5192604140ca8c8106320ed456589d116762b9c23791f712b2058c205836e820b0b541da8acb192627446408973193a02fc5fa8b3b15ce11bc08285f701b2212c06788f508160c3c86c816306dd25ce4e88a6c876b0b541da88051932324c4e8947514da09bc20f81950c22325a1dac2d50769201616a944f16c6324c9dc83d719390dbe4b9880506de25b4c68896a96e358848be43078c2a0c1a287c7990a1d23e60fd81ff051522a60dd8b3b03ae5e2402088f4908f61d440b936908c519ae6718809100e1a9c3dd80170ce517ae00b880719c6189442388a88b6b005c009800b2bda115a245c17b01da1e9a224c2d50891116e0b681dc881f432447c43398dbe0e44a7c42ef9ade31a407c8e30855b027c15642d588b60bbc19c840f05aa122c177840f01620ce4335874489170bbc19c846194aa130a156c46109160ab4513448b8bd660da230c6530bd649421b5c97d134a2bea1a2cd330b750bbe2308b7105de116c19c848b068a0dac4cd448b88c20bbc22d848a88c3577423042ef85de118422d85b518d52dce7f49063023a3d0a5b8c46105de0ce455989f1816227c4a1241a5834a3c8a18ac1a506291ffe0d287fe96b706947d4471f834a1c7a2dbc1a50b6d170e0d285c2894f069425342a3834a0a8a159c1a5056510060d2840087db06941f64801834a2002464c1a5119118de0d2863696930694a3c4805834a201230bc1a50c2d17760d285dc85bf069416f4ae3834a2b8a0b5c1a502d50e8e0d283a28cd706943354765834a1d922adc1a50ab51d460d287509153069445443f5834a0fd2449c1a51125238e0d288e291cf069447348d5834a23524b3c1a512cd0fa60d283e8915706944554819834a206252bc1a514ad1bc60d286f08877069421d40bd834a02f2208c1a5082121960d28864840b06941024953834a254a427c1a5109d18be0d2862e94ab069452a49a7834a269a043c1a5010d039e0d280e693fb06944fe49bf834a26fa4c0c1a51301038e0d280e296870694a8b47d3834a1f4a2cdc1a50b35171e0d285c681f7069407d40b3834a02ca236c1a508d914260d285089683069470c4775834a1dd2390c1a50e4100460d280108833069420c4957834a255a543c1a5150d2a160d28a84967f0694c5949a3834a268a541c1a515052cf60d2906492a306944a84459834a11621b1c1a506c52a060d28a8094f7069453d4a75834a29d21cdc1a507352cee0d2964294bf069452f4a5b834a296a59cc1a526f522660d28898966f0694a4f4b2f834a41c2503c1a5140d291e0d28a46965b06946844b2b834a460a590c1a51f4529060d28a40961f069465f4b0b834a444a006c1a5001905be0d2816e87c706941f1427f834a09fa415c1a5105516160d285849607069483b4b01834a41621aac1a506a92bf60d29796942f069450b4afb834a415a173c1a505cd28060d28a0095eb069497347ab834a1eaa226c1a508992bce0d298d295df06949ca482d834a20b2575c1a524c52ba60d2959295cf0694b134ae5834a59ea3a3c1a50e8d2b860d296028df7069437d4adf834a574256dc1a527cd2b560d293e488af069422b4ad1834a3e62567c1a51c892b0e0d28e80957306947e34807834a201a55ac1a51f812ac60d28fc2955f069481f4aab834a49aa554c1a524f12a9e0d291f2954b06949134aa3834a4482550c1a524e92a760d291ce95370694939480d834a2032404c1a5101129fe0d2904094e7069493b4a45834a3caa51ec1a51f9528e60d2928a946f06948224a35834a44a2515c1a51ced289e0d291a085cb06941724a21834a431a50fc1a51de90b860d282e0940706947af49eb834a427a4efc1a51d09275e0d28e9a938706947fa49b5834a447a4d4c1a5216126860d28e64933f069471c499b834a3a820ecc1a503b1076e0d281da83af06940eb4977834a393a4b9c1a5243925c60d2927a92db0694916496b834a45d24b1c1a5245125760d28fc492b7069475d4955834a3dba4a6c1a51e49252e0d29024928b069486e4939834a3c0a48ec1a521fd246e0d28ee0923306947d848ed834a3c52474c1a5206d237e0d29046917f069482148b9834a3d3a1ffc1a507fd0fe60d283f8914f06948fd48a5834a47d244ec1a5204d21060d290ec906306948ff482f834a47f2414c1a51d91209e0d290048eff06948164753834a3f3a399c1a524fd1c560d292828d1306948e84679834a3cb2332c1a524bd19760d290488ca70694917446185de0ce42078464855b0ab438042ef834a0ce422d8a45034a116c23081a50672116c1778047100e2534319c1a52bc5187e30f87151e39187e15282b11e1118760d283891326076a245c1a509160ce22f5c2b11341143e0d28652886f069493d920d053a46c21a4c349240e0a748d64349856e0a948b34329834a448a145c3292d2610dc413828a8653069421b834906510e5e0d283288693069421b834901ba24721c3c1a512390076412801d01690d260d287ab28f610da180c66d0cf21cca17bc1a5070e0e0c8cb428d834a0a32116c1a5037629020eec1a503b903361ef839705ed027e0d28bd880a7049c029406f834a626c04f883110820334ade861f27de5dbc1a48b331652110403789b4813f20bc0d28829034a194432e863307de08b43c2809f16262bbc21d8b08813f) (ReplayFast.packedGroup 6 0x169c23783cb1b2d043e0d1801d021e19949618905264e0ef413f8d28875f0f5c6cb427f885650a2087c1a307ae4ee40d1801d077a365a06fc911118610fa00ec1a3003a037c08781a11b0e11bc4108a6e821f037c00e8c71021e176413f40df83460f2c06f94910e92524c00e81a30cca2314702856f0efa242c498985913b1037e00e8c71075e037ca3a801d18e2068c3328c511aae370421581e90c6214d44da40df803a31c40d18665083e0ebc236874919c631446ab8dc103d21d2c0dc85a701be38142b78645042a17dca0d43af85aa068c05f83af07ae2d42236c41f08da208400e8c71034619946288d571b8207a42d8863197ae061c10a860b289615bc2d380df1c0916c629a8b4088db007463881a30cca11b42d886310632305c6ab8d35112e08545c8463190121c740d1801d0cca1de449a89370a66505446185a729ee115433585f78a6a2f5a2d8c1a30ade158c2d3866b18a2355c6e08e0503d227b2236c2d5003a31c40d18665017e305c61783190b6215bc62389ed14e211b200ec0f728e200749dc944f034617dc5a883d718a117de9dc944f03464c740d183d72772513c327875f03462f340108b9117622adc5ba80ef2f85176663888970bb2314459480ef1aad17661e581a28b632024434985c84ff0b545a8827f017e2384556427f8e826332087c2d518e21f74332875f021e17645a8827f18e22d44332875f155a15ec8098e4d201220842d785b117ae272c5c881c122ba2ec22ecc5f718e2068c33288970c622ca4a3285d90e5518c616a875f065e15ec80090090b5e16c447c80e306a6129404091308bef0b546388827075e02fc29ac1a3112e101420589d91b810ebe08d86650a6a192c9658b250f72241c36e81a307aa5794c648bfa821f0b5463887dd0cca1d7c1d7810f16a22ab413fc0bf17ae1d0413788210b4e1c345e885ff270d043e332810f04fe17dc9659465088117de087866504fe176648386dd120a4c9c0d18ac1321e2c24a3281c111c6110213fc2d50cca02fc31881dd2a5a074409d8997072d043e0d18665021e4b2c4829327112e2c94594990f310a3702087c7dd0bb216e430c817d2d5e5154087827f0f42396a2ecc4411c2229ac4c3410f8b7205f4ba4827f094a005c008810e8a6b2b044d7801118950ebe332857b075e23bc48892cb2cbe56dcca385d90c4e14d42d385f70e8311bc5eb45f7912e519470843af8cca15ec0d1832f18e2220c4398133026a030403485f718e21f741d745eb904217aa318c16d02fa514462543af8326068ca6581d903ba06dc0df80170b32017c1d7841f03ca0f2c62845f783462d44c8796c91761172620283288a13101429741a38a1206ec0eb81d9008217240d187ab151a18122e4c2d50b92377428481bb03ae05b45b18665149217dc5df8d250216375c2af95208bef0b54a3685c985aa14246388d7f149229b42e483b7177d142631883ef05aa17dc5b186652a1a376c3188b13187214246e9892b122221cc6a087413051142616a85f716c61994a8686310382160428481d92a5a1edc4c980d702da24f41458dd70b721d12318c2d51a820b546d685f7162630e45b18665149212242189327320e24142d392cb105a375ca868171328e37722fbc2d5187202fc6ee8abb1a820b545b18665017e37743e88171104219ac31885a70abe62da0d1c82305aa2cec5b185a50346374c2fb95cc8b930b540dd81d903ae2d8c52485c9260e05d46bf80ad29952dd641289ec96c74ee416a944f28da2efa2e4c2d51bb61994c7d8dd70c622d8c32189070dba2ddc5898b7518722b9c0b685c916f320843db880696eb0b543218b7496ef0b54080809a96eb388c6a04b6385aa19949658dd6965705ec06c81dc964b31440808b288c97005ca6581c50faa06a40ba864b260e02b40ec464b958203ec3254a6f8ebe19942d385af20d1042e983957315ce042c2cc47e18fc20f9a4d1c993059d16462c894330a9a129465b81d68ccb0b546ec89a305aa19946de8dd929260ecc6c946659aa60b543328c4d0372376453783c9080a2f4ca0e8b25324e026c70a466585aa3764332882113470f2c70a466585aa376420283db275e268c6c983590cc92b564338808827b038409e4a6786460c945934a0d85aa51ea4c3c0872995169e2d38e09130e4ee4706498785aa169c704944f179e0f5c6ea45a785aa261c7068dd50b4e0f5c5e745a7930e38342d38c491a4a2b9ca298e06930f169c6248a67130e2f3c983818f15ce2cec0ba80ad25c1261e2d38c49076e294c6c745a785aa37542d383cb1c19169e4c38dbb03be28342d34987965607045b18e0d15aa261c7034b2b96562f3a5b1d4750886363c16a83b31ba92cae16a83c91ba9169e16a8a671baa193c53688210b4e382c2028732941b0b546dd8dd5104220641b78a0d08da3542577c2d5017d2b2e25484f908e62bbc5544a9386324e8a425c7910f26212a4e8c1c1309925ce595838f07221dd41578f5890972aa433c84af0e6520ee4d38212900b06ec0f9473d83820ffa15cc2d5057215c441d434d85aa0d32120c0170c4a0902080cae7002e0402237c8210cd5007600e82aa876b0b5439e436f85aa6422082c2d5076a2b2c1b78bf5017e3274c8496c905aa0ed45658805193204141b78bf5017e32746498c8101ba0d9c0f48c911042))) (q (ReplayFast.packedGroup 6 0x1d240f48a6714da192c0c3855d152a160c4ea987b0ce60f0400e87bd14de1b3c220856b081e24ba2c1c1b900de299c0c49601003a4ba4537455da8e2072a21cc81730ea23c421c846282032ab408081e9a89e0f24010408d888a0232080c1010b0618145a34101955a17445568abf27aa2d1455681010042182c4d98583168e25bca6084550c861914460844116665054371846d2b661574a7b410182022c141d98aac820326cc55f8b110326160c5a38aad03d22b240dd8d2515ce1f7c0ec852f0cee2be4080870083d32d1455681e915f12afe2c183ef168d26ce2058aac8b07160c01083c91559160e225862b15922d142c1891111862ab455f842b15f1160e4d992cb0b052afe3af8b09155a2d1422a946531be11022c1c441003a1df4c508b3285fb0bf455b8a6f0af62afa2abc7a129ca265a0f9c1fd0012004c02f81f28a6323942ab80f9317254cc2c1853084f31c6478386a7104a5f0413c881a96cf00f4c038ea487d70b840a282e485ab0b541f548c785aa231a0f8c2d503e10c3616a830c8bd30b542f4444b85aa112a27bc2d509ed2d8e16a93b6922f0b5448b4ad385aa2b4a343c2d50d0d0cd616a833483970b540e54b5185aa464220ec2d50839098616a826085fb0b5417e49b185aa26c2132c2d504c924ce16a8932951f0b54547409b85aa026a1e2c2d50789157e16a855e969f0b547824b2985aa3352593c2d51b012c9616a965a963f0b54b244b1d85aa590258dc2d5258d2c5e16a930e962b0b54a264b1385aa47da18fc2d5063d086616a8218885b0b5421648f185aa23c2469c2d511a52c2616a93de960f0b54c7f4a5d85aa297257fc2d5195926ae16a89aa93a70b544e94a6185aa29821a5c2d506950d4e16a835293070b544c14aed85aa329a56dc2d51bbd2b3616a8c3a95830b546f34abf85aa379255bc2d51bc5293616a8a4c955b0b5458f4a9585aa2c1a538c2d5163529be16a8b1494db0b5455f4a6b85aa2b32533c2d51639292616a8dee94630b546f64a2d85aa32a250ec2d51b61276616a8c3c93ab0b5458b49af85aa37aa4cbc2d51b65264e16a8bc4930f0b546c2495785aa37c249bc2d51be923be16a8bf891c30b5465548c585aa2f0245bc2d51795220e16a8bc690d30b545d0486785aa2d9a402c2d51b711fbe16a8c9e8fc30b546b847d185aa36ba3e7c2d5175d1e8616a8db48f3b0b54516475785aa350a3a0c2d519091cae16a8d468e1b0b546a4468385aa352a332c2d51a4d192e16a8aec8c6b0b545c7463185aa3112314c2d5188117de16a8c428bb30b5461045b185aa30fa2d3c2d51859169616a8c148b230b545a7453585aa362a299c2d51bf5144e16a8df88a0f0b546f944fb85aa36da27ad8f303b5085e10b8f7e80cb07f4c21819700c903462dc80d126ad11b634684f5096a11b4c7944f58d1a2c3a236c68d096a1fe42e7846d051658b4a3f9424896b075c57081bd03824d02236c7f910661cec404446b859e18a415940938126007221fc50718521d849c6443b89b60072211c4fb100d0e2e8a79147095a44f204bc0970039079eb6a838b125d056e21580f90ac61d2c25a81e702b637a42f186350f390e6e680801c861f2d0c3cb81a485270b546a641a38af260c200ec293003904063cc843b0e7d02fe98387ab0c0a040459d8017105a1fba00ec1a3003a0c3c70b846b003a02fc6388c4e861f068c00e898f017e00745298c4e817f007414981df017e0c3c4ca839b1c2e0f9e44b836e8737068c00e80bf052636fc0dc8aef164e1014a0e8d54861f0f240d1429390460a4c0d18605080e14ba149c0bf1462208c40486050a5e39cc4338a2f116d02fe1f7801d017e385c14988211ce50a4e00e80bf1c2e108c4108292817f0074211839b05aa0c3c21f85a7034607041f38665084602fc5338d4f09ea51ec882443f803a070418789cb08461904279843f07370e6c627443f85aa070421180bf2a5a144c0ec430f85aa00740d184230d06313c6aa80bf061e2a521f3c01d03460f9ca2793b90a6626521f3d3b907cd108e1f782d5034610fc29a86650846007462785811aaa380cbed83e5120a169c993827f164e02fc2364535887e00740d183ef277214ce1eb8e16887f108c00e843f0c9e513c4ca93b931362f3221fc423038200740d18665087e26546aa8c4f0b025e6c7018e0f07ca4b2c2d389070dba238c236c46f1c2d10fe24181a30cca108c0e087e115762f5c6288d570b025e6c7028e1107ca4b2c2d389050eae624c9938d972b72126c07485911651108e2229511003a108c4ca87e10f9e2f5a211c6052cd600741e88e16875f076c06080d501c24444087c0e9100900760d183b3021e00743af8c23075e10fc2118d72887f11142c2913b2f262b6a211c1a3087e199400e810f18460ebc2d28d8d0ade28744ab8d912b3224444618d290376571c4ea43af803a2bfc0d1810f184634a42118d73088a54445d19475075d108e21f866503460074211846d0c223642236c1a3003a043c611875f1a4a2e8c13783ae887f00740d1944f27720ebc5d143bd8f6e3c1a087c01d0346043c1de8aff087e19949dc99271b2d10fe16a801d077a043c57f80bf1b2e068c00e846f1616338c2d3871d0e9234a42b185331525043e08783bd8766068a087c01d1a5200740878ba3289e19940d1842b320e) (q (ReplayFast.packedGroup 6 0x40e188846b0a7209dc00e85a30206614c2ad95fb034a5c6c15643118622008448d889912390c46010846b0a72147c2b4831109a214e4235896b0a3e11ec8c786a712da1314a8f8041072627aa262c46b0a72277c00584c48b0711ec8c7456988d6577429c44d18f2e13422adc1a52bf6271a2aad63d284914e615982a314360532188c32706220c8c43086828a13165400e44d5a89e2652268c0210ca619e415681230e6e1972262c51f311913061978b6288ff246c35f84b115450fbe14d83ee88cf2ac42aa8ab887df1a3c33e42eb85fa0bac00e87150cf212cc39942fd8e2a19e4122868885d712a40d2875f05fa046c1a0834712fa1c54513867905d61a2217ec3ef0696008438a86790d121ccc095875305a20bf451386f30e01117ec82844ba6f21106356838887df0694236833c878711b45a142eb8d2a00b466942df8f320dca14ac939148a253474c8828851b22fc2588aae84231e7c29741f78ce6154208fc153023e008207fc1dd01fe269cc68937f071103fe0ec80ff0c7a5b2416f414d829a211401040ff838206fc0ee862d134e210c10887c3105502b63fe8c7881430de417e8d330042247451080a116720fbc48d8899005a147c3cb8933059a210405686bf0d2a54bc442888f26de234447e81f7128a4fcc51a876905d65bcc2d592dc815b0de417e891d0042028448d88990f2e24cc166884101c2147c1f78b391a662884a918aa303ea221405684a909a213046d080ff23465c7451a8281128903fe4d087eb0fd22cbc00b80a30bf6057c09e40ad8f2e0a5438140a186f20bf448e89a1004200e40508791015a209c09384d5065102b63c88039015a608a050c0ff06f2110400e80a1050a513c28f89e481ff0de42208aa31a66288435f869505fa247414684a901fe039406a8da103ea223c47e96f3146a0f0c3fe8b2e87871e044d0837908960f0cc1f444b865255bc4f440ff85fa03fc1a244418d7e00e46998a2105fa2474010852120523414afb84a9099621041948b5b122a049c4a2882703fa0fd4c11437986f20d9c1a2844112020b3a220c36701b22c8a1a2c3450441101e34b84fd11963cea1ffcaa70afa22721f7cd3307de23b4126896a87df094c1238a1e86f3033c1b38b1313421e643a28b3686270d4c541430f846e2b0a0c6c3670642463a056d79d0c4600e434f80ad2e362da433b86bc815b5e7431184c5002e063405642fd86960b5a14ac8352c2d0a3e354852106ce0de48c7428d9442092c35f428586522a8c25686be84ef212c187426585b2075a0e5caa508be48da0d2c4db034a0072084c5a3003902f600b80cf01b223d409d810912b206ec06e836723ae075cb04894701790406080834b12fa3ddc0a4814509b600740e58265095e44da132c10106963ddc0a4913e839704041a58f77028a3b9a080c2d11eed035e803811d1ee101be05e86408043008424180d7277201ba06bc02101ae5b2408094bb059a2acc221844b004204044108c6a8203035c076802103825b240e58adf1042035c07680210382072cb648adf0b020ffc5b782c1050a515c0eb87b702da120c0808265051e2b141f78811127a11042dc87bd0b9a1d3402b827705190a3e0e58585004109963db8264839700840e081d72baa110c01081c103ae57543db80d7150e099422681ca84cb00849f180d70b02040456281c103ae05b443c846681af099450680210382035c0eb8295134509961f7802081af00840e081d72d92010463594bb01ae1cec3cc89dd13c6175a06bc02129765b240e081d712ea16e4220828f01ae292c5068264851f0084b64847b0382075c020918f13ba1aac50685d684cb26042ad89e30b8507be258801c82d705ac37d417793fa05da0b5c16b14c9072e01094930395059e965890711ba53e40b685690dbe11cc3db872080430a3c0b381ef00421424132801705fa0c4c5388a6f07ea101c2208b290dbe0072203c1d7112a14e421a42fd802e0c4c132810103de00840be84410f7205b42848a712bca1b74483828f14de180ca90981105fa20b44ea431384ca160a147c265020207bc010816703a6101c1e78a6a83a723e40718313051e2904072865b13de18f431f8afb03ba149cb1698f308fe12f426381d2851f004c004828f0516552c4fc8388851f28a4147962d0711101e47c81ef0042038c0098009080e039432d89ef15f6077452c98f2880f1eac2e88b23069624cc203828b074a277c517416783de008400b867702f6064c0b38ae103de00840fd89a70cef064421a883f03b104360dd84470fae22c408685bf2215192e7308ea307be275a30dd3f92fb5142613281010c9e2a5c037894f11f2045c4b041ef834209940f7810084cb20840b8846f27722aec40384410f6e14241328a710396225c98180208a13208428485d18ba2008430d8101104205c49dc880708824fc4586461b952a17441eb802080df01bc13c45d1952a17ac2c1c3cb02011576072865b05cd10e6b6e801c881f05b4c33801c8783111c0b1836913ee5e4c9b588b0864b127400e431382fa1864a82889283d3186c00e406f952e0c940378a6703d2193c325831316ea2c5a192c1e9152e01bc55e81e90202193c037832515ee2b4c5ba8b30864b193c18c8325022e2dd457841e99e0e1c64353871d0f6e2a5c412841f289e008403781010872) (ReplayFast.packedGroup 6 0x102c2af4261939613acc3441a5828a0762063c1bf034a0a7a039c0730aa6098416582d905160d2c0638a910bce17bc54f40c784c2031a165c2610aa60b2c16cc0c706990b2e13080730aa60b2c39d8a0c8597100c145426180e6154c023828b01ba17f452f40738aa601cc01080d905b20514130832106f109862a982d900e600840a283a9005e04ec067930d01b2098497689ad05950ea66ca83a885b301cc010855305b20dac50883a98d1a136a1b5c36b03b10de68c78a19278909861bc840b04c20e762b18559156d0de6205826115b615bc4d7436b8c7a070446a42d981b2022c03f80fb03b25b240de8435138a07ec4f082e480e7046c16c8072865751f42a9802f09b6012422f887d08160ae216cc1bb1676075c0208a8c80e7046c506855300e60dac16c850f059501ce08d8a0d28fa2aec15c83cb00e50b6616c884e80e7046c08a8a0d0656404c4138799201a0aec039862f1e8d0dae24e834b069a099c134872f0bda4f6a1a6c34b04ce09a426d4347869603641a643419fa63afc7ec81ef89b607ba18ac58700390c1ea8187190f0602d2181cf8f1e923cdc7c04123a1863b640918ffa85f73bac808910c85f322d416442db947e0b6a175d5dd116a281a16fc90106890af607281dc852f188c00e420f8c6224fc45b4203a21e451c3b9914e839711d43d983a91df1040625881cb052e0ac490340d98682080c3cc80d905320d041a3820f0682036416f820281b3080c3d1879f0f1a1e641a0834702760de408082bd03fe4e24ac6866f01b10af6101879906820d1c3c6879f0f4604ec1bc810112fa0b2a15bc229073a0d92080c8c70182136c00e82b7051a5ccc1228100856f231c26d801d01820a84b998101052b3c3c15282948543136c00e899d052a0adc28c4295882e4a5a146c28d096612b477b82b71e710a3613182b7235646ec77c857d203d098e79f84af2535091625984ad1e720a9478640d981ba03640e0957526f20c1c0eb420d81f6292a101c01715a902f605e8b3a83f3083400e41a581ba0694073833a834b03740ec836b1475027e768905509624182023c0dd013e14ac023865a818748cc258923c808f0c54023954b0a55027e04f80dd01432b740ec409f8096552c32d402f8142027c01780c31b2a06940a488611419030e04f802f0186563c0fc878b166e1a7c10141f9813e00bc06180a1034a05243c78a0c8187027c01780a103f206940a480c30423240415a880883f3027c0fc8211141907e604f802f0276052406182450462098c480870103f20a545228763129907e6061809f005e0524122958d0e0a24043808263046204ec0508a3503f22a6c5578a9d0ec61ae2122c3790a5d07e6380813b02920ca42be8826818707e4061809f048a283405081a50d3e030c13b802e848b07e4061802f151e027a0fcca21005e027c3808637054220c40fc8149056907e638082a1013e028401786f110620694452879f07fe04ec506402f83f200bc3898a5e805f2554017960484070a2c48141f9805e0dca061c0a103f2027a017c0a1013e030c01781f98f361e540d2402f8142027c175802f14220692017c553013e0c2c10180c30e3a07e415e88a3125a246c2688ad100a20284558802f0236050c45c83031572119c258824500ee21449b796ef0ef107e604f891b09a2030c0fc85e90142027c0d282f905d6050c14642f98d560074506811b0286165c55788bf1296496c5288413113a0bec51b41f99236030c35584d10142047401081f90786069423f801d0b2e29444a284c3060a0be445344c3823a2244432447f814211fa1e1c0c3060717a404f41f981861aac04f86e124b5030e48d84d10142130c04f8701034a030c297847f03f22ac454e8aa1141a091402880290236050c4488b71155e0c0c53982fd90262aaa0fcca0d0236050c0fc90f9119e216417e88bf12960914a7442fda1f2233c42c995504620d320fcc02f11722ae4568804f048a07e45b88303147a204c55a40c38142130c0d2809f0f1e1e8c38084d112360bf41e18aa90e2a1d4c3448a39018645f2261c09f0422130c04f44d1813e4d4c59b809f04b602841a689c90f360692261c26906990eae092812b11710c3e4a6830f14fd028605083aa818f11b450640a18142031c00580450092012c172955b0511031e05080c70986112c2cb80dd0a4e2b7430e89ff0515130e9ab8493091e0a2c33780dd14bd120656e8af503b5031e2dc80a10d1a031c0678a210e8a2bf2063c68d06e5028605080c70d1a0e1a063c0c70b722992063c6a9018e4d5c249848d00160a7e525828a818f11b405086a9018e146cbfa83331442027c92d829f140614bc3fe83930ea10a7e571829f072620bc3fe84c2875711b4175430f824a04744ae42eb941a027a063c2eb0902031c0df81c114520a2a063c0a1013e1a3428a874f09f212a414581ff2dae4e042f785bd133e28ac567897709be0eac06386c1061d120624086a911650bae0508103afea0772050c6a9013e148405085830f361e5441e40a1a0521484354809f0942127c25f849d097a160c3cc90d905d608ac32e87330cf20d1c0928020813f14e423581030a421aa42c19029092a18542dc80172bba027c3c880a10f2e1ff499d80af11350c4626e801c820711ac29c8311020609dc35584c59202088213bc0dd0319))))) (q (q (q (ReplayFast.packedGroup 6 0x38a41fa81d1010e38d40b6848b29f24bc400e40a3804626c40f683cb1c5224ac4829327014637442448d6e814738a4495891111862414993811b1ade2c24215849b08aa065443c98df1c69021641181a100e7208406b405d87ae31a202bcfd11e664132025c07306664d6430a86b101a207ec0178085097e028c9b687bd0f821bac1a182ff12a2015c163804b0bf6017431f880f0e3501760fd9359010a028c9b6825f0dd600bc19987bd0d620bfc3e0895100ae0b1c03984bf0096185406885fb00ba4be40578469074e2c6a057c33326b2185425f80d1102217ea02ec1c110226452025c0d1015e012c0fd81971635015e19980a326b202149b686b103f600bc37587bd068655ec02b804b01a2010c41580e726322524a5780b900ba059401240b98666028c3e09359010a034425f80730c2a03ec2fd40a3810a55ec02b86b103f6010c01783890e620b74073846300964d6419981fb2fde185406884cd0146057c01280b90d15035e3d78b1c810b010c02b808526da09d419987f903f64d6403980d703f6185463a889281af185406b80fb8fba2c6a042c6b1010a0e240fd802f0e62118a042c04300960ccc9ac80572fde0e24042802f05ba18540fd938f09be1ed42508163004a06fc4bd80b901cf0d4406ec15100410216199804b2fde07ec9ac84bd115a057c06e805d010a009206ec02f05ba015c021814c81af00bc3e087d30fe9015e01782d300ae00bc16881dc80e7010c03981aa81a71f6c2fd408582c202e44bd407382fa0cca021c043007e00bc6d3808300e605d400b80ed004901ce021803f1b4e020c00b843503ad011e17b9087070226a2021c043007e112c023803f00e6034c3fc942b0b960214a7f801515c254b49a04085805e005c042840081a7010c1c440b18ff20772039c043005e074402bc7f90711010eb5b8d05008e2c3c3e08b1b002e1854017881d002e16e40214047807e00bc1999359008e0b4c16e82c91402021430a81fb005e1002023d35907124db404287f9066618540fd88928087015c200402f808e11ac01783bb008e05ac480802f00860eec1454043816200bc01c951f008e01cc06b402f808600bc02384c501a600bc02383a305c206d4017804705c20e8c2ef40d3805e011c1d28043005e011c9d3822080870dac017c04301ce034c0218047005e5acc15140d38086011c41580dd016e034a06ec043016200840238844808727c40238396805f04a440480fb0252011c153812901f6010c3688047005e187c41c883302ee1a94358895f02021abc25386b10d4a00bc00e84db01ba154c204840b07221e844029521132d05de50780fa808703ec094804281f704a407d40d3808e0b9c069882a82530c1c017840b02521cec0588047055a1e443cb8177031a2404581418d804207c415c84db10fa12520bbc04701621cec094802f055a1e5c3c887fd0e6a00844b98177067e0124195849082531cec02381292bba06343cb82ea831b1a3405880472a0605de017802109b6030c19182af03e20d02094c7930f2207ec3948735005e02c401080472bba26944c886e505fe201c3d88b21070604a2061c4db003a05dc0c680c31e31063625684b31e2d05de26d801d247a3c6c257923481f7011c15940dd8c2a1a42058c047016216ec13280b10712011c4d140d7930202ba063d0cd05524412058c073008e08341104073abba011c159804705461ffc5324047808e01cc1c3804713fa077203ac0d71dc501ce52a804780e602c403a80dd008e147c07d4075818e0524023c075071228fc0238966818f01cc05880750bba031c01780472a3e2dbc022817705421e7c5064177842201ca07dc2b50bb9031e0a28a6280eb01cc0588a4a80e7011c063817701b2051406e807308f628640c6828f0d560692039c17701ba0514063804712a601cc07d8074834b00bc21b84db003a3c3c14e851882ef0d2c063804702ee06944a9807300ea099c07dc3a9003a4d6407d41a582ee0d2c0638047034a1b6c3cc8a0c834b11ec50c804704ce0ea43558ee5003a4d642c18799254e12c494c41778696031c145826904ce0b64aee801d0516011c03a868d01f70a5401740c7818e1e6c54740c7818e2a3a065c51d26f1031e3d182db101901d690692a3054a25c2039c7651b2a254a023c04700ea01ccc4d8a0c80e701d4039801d008e00842bc85770696154c0f6873b08da148c4ff81a5051501d6039801d008e00842b0856d0aee12ac70d86e914fa20b2023c0c7041a011c0638073003a01d434f86a9019605141c340cb805e032c07d84af23560a7490240fb95ae00ba065c53b005d01d602380d9018e09dc1c34047818e011c06c86ab231e1c444f08a4300ea01cc844955926b200742a980bd02ee245c06588f1104a475c4d38426818f011c039801d018e08149ac8a1101f6051414c4205803a0b941f5802f0de212bc259820504f60d220d2c26904ce03ee017824514ae098c25782a52409031e06380fb071228fc069c4650511031e0238073003a0dcc0a2813b0162563c017838932ca0a3406c80c6808f01cc2a9804701a6069420a80dd15ba13d429541a5834a154c0238073003a0a2c34694e0834b154c02380d300e6069414582691b2a10f20d2c0d9082a031e40487eb0aa9011e06c80730aa6031c0d2802f31d6011c14596d704c2) (ReplayFast.packedGroup 6 0x30cc1d98c1f022a00bca658333186e07740b695210aa6008415283cf17ed045604280bd289e169c1d98c1f002e004461981c700f6024c0718c3129f25b140b681c5186d02161a1828d03ba05ec59f80170022076421a808505320aac0688529041a1ab41444085802e0044a2781c7291a0a3404283b3022a35dc53c94cb1b96182432a8905120e076499381b71a7210ac29883d503ca371c65180e9094a44c208ac1d90c7a513c0e381dd02da24f43db819100260ecca2881151b8a35f4a7c87dd052e0d8e06d85fa822b00bc0ee801729962a2c1b180ff07120b4c1b2408583ba05ec0b680170022513c0e38997073200bc04287d1054e53e414b8072810b07740b683990022265c59f944f038e2904071863d0746154ca908805022a021406843a395ba053c292873f020e11c400c912b14390e660088997289e071c03d809301c653e43e84397861603fa1c3c61106a10de6a4680bfa60e03a405f8b3b003203042bd832f14490dce060845686d70a5c04981ac869b0d3449e436781ca56521adc017035f05f430c800f035e07721accabb00310d4e5a089b486a30a8400c41c78f42071c1d98d78838f071c44b8ad90f410d363db80d0838f071c5dc4349854e166215cc0ff051b00bc19941ed8c4a024468141c787921e820ccc3250a9d0236080865e804706ec01783ae803300640dd81df005e08b4046899500464c1c4048e732f12005c1478846832b55cc4c240d3803a5e8c137408d87920d2400c81bb14ba071c04685070b7200bc0b8897b136213ac27684ef01ca03444df874d057217343428199051a035c069408d811a13ec52e801903be07b4011862b032a0d6474b811502ca0a9c45441ed869207b44ca83d127a22de4299434b9042201a1a4ca9700310d16017822c811b00649f1808c838f02f400c408d8032071c04683452aca2eac9cd85f10d8651044d84345803202342c28821136200bc06895d513e90d0e048800c82370c942a5409d8236027202dc11b00b50a3608d828c8133046c04c4341823616b2088c11b0221044e08d8112867f046c637433b82360d4a0abc11b069500860ab8020829f053c010415382a600820aac155004108361068020840b0814010408b81160082084c1090041025604a802080ff01fc010409381260082199c36700410cae2ce80208643163c01041438286008209dc13b004105060a080208297052c0104145828a00820a3c147004102260448020854b0cec010407d80fa0082083c1070041033e067802080f701ec010413f827e008205ec0bd0041036606c8020843b05f410e40cd854a03320e1c1fd038507260e48ae68627007c56f40c7818e0ca2183c601096d0c0612e8b6685ff3b2c21d42f78ede0fba10bc2170a5d0bbe33f896285d700bc24542dbab1e296a16cc3e10ca50b2e63f83b085730a6424042a3868a0a8a15ac02f12a10ace0178724811b120c04640cb808a032a157c02f0ab902ee1fb80ba80e300bc038400f801e23220a4c1490c750ab6017859a85570a6429342a9805e0d0a153c02f01d90a860178604803f00bc00f429f805e2a1214ec02f0e610a66017865a852b00bc328428f805e1d0a04ec4a901390a3625485ae851712a424642898952124a13dc4a9091d007626f801c84ef135c00e426f89b20072132c4850039098e2bf801c84c3162400e424589920072108c4cb003908362cb801c840b162c00e408b811600720f8c4bd0039074637b801c812b025400e41b5890e00720d2c6e700390636263801c830b134c00e407f80fe0072041c0830039023e047801c82ef185400e40db8942007206bc49f0039028e310801c8137005c3f38b3a810f17042e340858fda0e62039c01711790176017845880230044010401980e600bc01082ab010a2654039805d003207b40518533104205c440393f10a0d0216039802100ba297400c809b014614ca039c05d14ba0064017811b00e6513c0f6808713da05944d8874908de036a039c073003201744ca808501ae00bc4f689b081af20849dc947302e207b420f8507304a19ac5184073a772035a02ec05d104a021c039405d80ba201a08ac02f13d901761e5805d03da0f2426a405d80ba005c01789ed0f6e00640bb8ce30f761efc3a4867301b6026c4ca93d114f2359c1f28e2a81b7193c01080db0b5a0454c7a905d01de35820bbc02f0f6e38d46b1962d127a20240b68743040218ca02ec017005e27b400c87c112a2059436186c50eb60f2c7148d6f1c620bbc272805d07ca07b202ed555260a154c0c2956280330064630826f18d20f2c2fb401980ba07b4017801902d7039432d89ef0f6e24f44f3816d08e2144200cc0190bee05ac0ca836f077e31a20b5cc570bee006461a84050fba01742e089c1079226540438193112e20240b2880713362b2c180801d29aa284a02ec5f7289e26549dc805c803317dc4c7949318fe006463483d11329059601787251011057e559873d08864ae20a8c3f123a6094433341298df20072080c01d0b420082038c01700e103ee0178b7481cf167c00e409181220082068c02f13dd02e60178818815f164c00e40a395de0082043c821010e005c01789ef0cb60394051858101c62bec0ee819131e611f40e9962d0625028e008841116562cfc1ad88fa810f008c0f689b1005e028c0109927002e)) (q (ReplayFast.packedGroup 6 0x8ce02c8105034e29dc37d410584620414119819f1dbe08dc00c832d048508de118810500b208ec11e8233258a08da11ec231034e0a8c02c823d0f22291a121c1a7105608c415183328483524401c423d820a49b453b8058847708c40d382a300b21e4c52342379d6a3b7cacf8020846708cc0f2c1e5046e08f486141e5820a092486d41a7834e078e08281e321b6091c85f41e3847608d486141a780b208c440180fe820b01640f1823100b204140d392c50299078e36082312e15041602c86c104620414861824d2e163b7a0e3d70b02a9069ea92805882ab0d840aa4105846203fc08282df059d041611880ff00b265ec36083332e16091c091409da75a0a4202cc10500b2441c12c809d1dbd0166c99823100b2067e69980fe820b067c1219106813b0c04c9940598462095408281a73266114c129823b1dce438402c822b007a1b1c2d480fb2296006404e8141028e0cac8058f772da20bd489b409d8d8e03ec02c8e6b013202740c286cb03265c220d3c255229103ee3b580fa820b095435f40fb8f52006205ccb0100e30fe401c406b864a0814137403980d60f3401c406b80d62c2c07d406b80d603ec14c804b0eaa09040388277038e02e401c87d12406265a035c06b005e0ccc03882a505ce02e407d803903420abc1478105001616d4aca8754820b01ac017833300e20a940f282e6817301ac05c808d038d02e607d81290146069c05c87b7273a04120d3c06b012a00bc15280fb025200e408282750446069c1e48996834f005c0518400820b0a7c01c83c90fc102e69e8803880e300e43f781a1051101ae14f80fb007201c40d3806b020a294c07d835900e200e40d3806b17ee09dc0e380b92586241499381e2834f03ec9dc81a683c709fc64141a781f60d6401c81c700e20a7c0d3810501720cbc8a880e90fae02e41978039038e15ec961891110e604dc060890910ee182c0d3807117ee07740c3946e834f00e41e980b9807201c41e687ee80e30cdc01782a1067202e43e8807103760d144df4071805e0cdc05c87d101ca1e7401c82a1003201c40e392c3121221dc48293270af603ec19c87d50b4e03b40ec81dd030e06dc0b686d703c604a40d3841f26c61d3205cc0b906850d160dd87d7078255aa1a1c2a1003200e403881c72586241499380fb06720cdc69b827f14a630c219cc29f066e35d405cc0b901f50cde07d8337025203ec0518daa866f03ec1ac8277066e0cbc2b680390c1e071cbf4890b12620ce43bc874919c603ea19cc039038e0cbc036841b0182141422d887480e301c407d433781f60cdc36681290ada00e4036860f01f601c40e3892b1212235c43b8ceb097611cc4cb433781f600e419c806d0ada01c40e3892b120e242436e88d710ee33ac19b8996867303ec14f87e10faa028c3fb87f50f6e03ec01c883510661f040e381cf2606265a150cabb01f50a7e1db8038834f03ec05189970c9e00e4a7b890910ee182c2ab81a7127a11c403487b7294e0c4213bd3b901f5043e05e80c101c203540878a2481f703ec120c3c900710456305965f06a103ee40283d10071038e13b8043003902fe19981dc811b07a4046403981f600e4a2781c6810b1124b7a842d209500e607d80bf022a00e41b780e3010a34940b5c34506f1045607d80bf112e00e60b58017032600e40d78114843b4c1c59d810b2bf100e600b82a706724b2c488887300d2038c04281dd03ae030401c8435010615dc09b81d3865e0d420b5c0e3076635f4017835b1aee4b2c48488d7054e514c50a808503ba075c01c80e5037a00946ba80830102250c08240bf81f602fc07183b311b605ac0e981ab02da0d34a288dc483a708740b5819301c602140e983fc843b05ac0c981d318e230da0e9d4512d8a05b414b81ac82d7064c153801703a6045608a816a83a71864007821c82d700bc0428a7901ca074c150833b01fd045600b80e309f20fd41e58dca817f03ec08a8897017e077c1b740bf810a191407183b3299602fc60f411581f6038c1d981152996307c1a28d74822b077c1f380fa81c71e7407183f5132e1f4414f802f02d605b40ee80e101aa1e9c12081ad022a20120b5c08501c61f4449589070dba1e741fa899727b224f45bc880481c70a7c3ce80e30012004c10e8997005e05aa14fc79d035e265c153829f06731664040800c853f17fc32192cb120e1b74043802f0f3a07740eb803901ca10d43e8808308e60ce4551415b854e1664573410daf420d4207dc35101f61f3c0e3810d176a0a7c05e8b4d02b62e32155c09502990a7e1558bb3021a2ed427281c70c8a56dc48288e526ee2e32086c2ab1766071c2b7802f053e0c940868b4d06860ccc10287cf171a10ac59f98d70a910d0e3e7810d169a071c1558bb30ade0d0c5db9599122221cc4829327171a174cc1481b701820762086c1c705562ecc3e783b3173e25fc05e832f033606ec05e802f0fae043445880e901c25e242a1875b131a076c2de82a90092276a1a1c7cf02e22b1a14fc343073206043e782ab053e56543aa8ac687331f3c2ea8ac68687071c1558bb32582241c5db963713ce1edc1c4871d01650aae01780e5053203ec0e380d103ba2bec0b685cf069a2eda07dc64f27722a5c07d860c85130f245b241e5974e1bea08ad6c5052d0216a2781c7017a005c00880850b4e) (q (ReplayFast.packedGroup 6 0x605586630a5e0004887802f00a6000c0968f7f01ca00a406382dd1a7900a6887812f1dda016413584cf21ae2d2489e81f50d3a00dc44688cd005211dc0e881ce805315b42bb8ab68007000401783330832008409381528003015406c80011dda000c03c8f7f029e00a4b6b90fb042e02a415282d3018a435c42f885b2afa21548a7869f273e439ca83828100a2568c8ab86bb0dfd01e601782d68007015406c8019000603d419940038156015406c801922aa1db48a780011dda14bc7bf81dd167e0aec2808527054a000c42f93431e7644f402487f90d4645649be838f21ad000602a80ab101205147bf813f2026029caac90d708c200c416180c521f6216c00091572dee439c11a866880ab02ac01780790032015438e873f0f2a1e1416982d70e72293c8a7915721ae07740958eed007602ec127963480ab00bc03c8019067a14bc05580cd1efe0774340812b1dda00ec02a809902ea05741c282e5300a4562066d155005e01e429780ab05a2039416090d721f61c2c0668eed080e0e3c89e91590ff20412066c02f05a2435c06a807900320cf429780cd20261f6409c95f9032a04161c6907c819b455401782c121f61c2c16890d70d32039403c8019015604148ab87a52742133c450913d109a24a406641058f165bdc8a7837b21cd01e6017866301561d7c2bc857b0ae6041408f851722aa1db48a7813105a2435c34c807904da0cea03cc13105a2435c55b8eed024a404c9cf8b1321ce541c09480511c4e0f5c03c41319efe1a0409582d51dd9047e05585790ae615ec3318567020a386c192802f0e3a0b4c16182d7149e435c87d8b3f0d0204ac01893850a923bb442f96f705aa222429b952f229d041601780ab01ca08b47bf868101da04ac77680552b2103d628b958f01e903ee04a8020819b1a6427e869a817756541c540ab8156078a058cab3007102ae01780ab0162099c04e90f305a6450438582d11eea02a41bf936d226902c605582d32282027487983291dca02ec89f80b104b2451c9b6833d04b6006486f876100a2450c06698d4817702ac134883a816f5b2401c40b1a27e3b940f791348157441401780ab020a0b748a08ee500a6082402c809d21e60ca4058825f21be0ba4028838507060db48a29075222e248caea83db072a086a058c10502aa4414029832904ea0dc41c1836d266e41d2055d105005e014c104805903f60274879832904ba09ac86f913f05d21adc1c2838306da451483a911702c6248caea83db072a09f405280ab004a0154804409d813a02c486681a706520dd488b80bb03b102c60d3802f057e0b2488281052282014c13580fa813b069c7ba8019013a402408f80d9023a3b9405882bf04ce055a058c1a7013a047c1f482c3228e450400c8f75219a0ca43cf878d227e450c383838f228a27ec27c80b10de9027600c81a71eea0ca409891052dae03648a082bb057e0cf486681e52286451c3cf913f013a2c64447884d1249027689f90cd016e125c128805f2e223b94ac893e3013907963c691468263069c18581ff0261078e86683810651071e3ab831b0665069e194802f058e0e048664131820a047c093c05511cd041687a802081f71dc499240c784061eb400c4053805e014c02c80ff01820ccc07280c70aee03ec18b89d3024d03ee64389cd16be32241fa833f287a2d82063c0c7062e1bb4643932d16be3222063caff15da4cb45af88e080a7014c02c80ff033e0ae406380e5020a0b8407d83170262069c64385711915069e2e4803882630c5c6438c8b0ae20ca4866844f225e0fcc1ba911681f7014c082861700b203fc06380e101aa039415c819f01822bfc5768335125643348a089110d3221cc07d83db0e82069c09880e901de23d447741a780b2067c07f80e5066a0ca4b6c888b1176103207dc059033e2bfc02982b901fe031c0728aed125624444398905264e0cd40d3810505c2185c07080d5018200e40e3900902625ba407d914332f6114486f41c781d223d447784890e81069e26082b8820b016407f80c701ca014c15c819f01821c74166810500320cbc18d8aff15da0cd43be8645219a43cc48388dd142e142c27384e9272e07d2082c0ff018e0b3402982ac818f014c15c8059033e03fc11082cf064e031c19181ff274e006419a8aff038211b42b284a31459014e02c80ff1a66014c380914108a604140cf81a706665ccc15141a7866a0c7c07241059a664504082833301ca15b457641059a66271c4be913880a707ec02c80ff00a6041419989c712fa0ac414241058182041419482b108a60394093caed16be23841fa8867067e50f2082c7710ada15dc2b08019020a0c8c0728cbd2b9632ea082caed31362bfa029c05901fe014c082833301ca049c0cf883b227e114c19a419f83d2197a093c83b0d7d04164e382b10d7d014e07f8d330d9a03ec08280530666033c4d682a280a7016407f8d330d9a03ec09382a314d20ac44db8323065225140298826824f0394163884121e6114c0978127066a3b740e38ffe820b016407f8d330d9a03ec14d8105066603940cf81a721be114c0978127066a3b6c7fe81c7a89e04e20d3d6e30d8e071a0cfc329128a049cb718826820b1c2c17b405980b208c40d382a3148e04140f28231033d041602c81a703c60b8453b810483c708c41198d3303c5) (ReplayFast.packedGroup 6 0x2cf20ceca75007106363af944483071d7c9b9417987b610b2006c3db001905ce1ed96e882af0f6c4694155a97600e20a9c879007105264f9803882872bcc01c412596fe00e2091d55b007104661ed8ce4822751c401c4109862600e2081d51900710406a96803881eb524c01c40e787b6248a072c75f09c1032e3af950e818f0f6c97240c58ebe1d72057c3db052102b60e0803880eb0d7c01c407186ba00e2037c3db08910136104804c80cf12c476040658d76284a031c297012609ba02fc2830071011602281d880534a442974013812a0372007c0130e32003c0c680130cc203b418a80af0096593c0318ba70052003c0c68013015e039c18a80ed2c9e018c08081f104220cec16b811903ba5bd402f97f480c75b2424a85b92ec900a637d80670b7201bc0e687fd2845009e62e80ef01e2356200cd3e30071004e0258b0f0026012c2e784b4802700641c480630096006435680cb05ca009c0098029001e07c438b828701420d049bc84f100125642031c04b00321ab406582e500c61ab4148800b01424de2031d55b00a702843fc40298032014c00782450422012c014875f004e19bc356806329761d1c3c787a3237e4ab47a08723255d018e0078029004e06d4356866d0032014c00982110096018c03282e7018e1e8c9ba875f21ae3dfc8aa956721cd019602580190052009c356866f00e201d4032836480eb026c1a740718096003c108801300a6006401480270d5a06d40318261018203a4284855308e20c2c19e813310d621bc46e890b045e330465e962b1985018e33a81bb00c603540f5406585c20fcc3a340638cda1d7c17380c70f1e1e8c0318b7300ca08ac15b81f280cb01947ce8fed1eaa0c1410f4065aace58d48ea4027801e0984284875f0032014c00982450422012c065937905ce002400580270f1e0cf43d1811302e6018ca97888f11fa335c03286950db21ad495a40658d1e1b648be86b304564752014c013005203d2031d0231dfe04747cb4029801e098c00c84410376018a00cc00f0a3601c400c80290376019424a97f503b501960dd81f1031a16e413287fd12f6508c00b84f3013620444894029801e01c428d86a900260844025802901960b5c2dc80650ff260fc29f812316720e3c17d406580321aa428d80ac8053019428d800f00e2098400982450422063402581dd2fea00a401f827306750196007807104c2146c00981f1042206340ee96c9029a5fd419d805f802e100489880748033146c00c84950205006602f801905ae01c400781f10d52076431f8b2d002e07da02fc019001e01c4130801306760844122818d009609cc014c05f03fa100200cc00f04ca01c413080190a36014c00982450422012c01482cd16da14fc03280c506e206f44bd40c584e213048f4924b1e4246148e69253061243c2014c00f0a36004c108804b10da00a454040718026146c14a834080cf0b8424a86fa80cb04bc7bd878305c1018eaf480cb03b5014e009800f048a084402580530096003c10882450395014e118833b0f461bf2009c00f040a08340848211031a012c05e833303ba01240298013054a031437d40138666004c68183550fba0a9c032401383ba089c1148013002a018c3648073288a060a029c00f066608340ee87f90712012c0078211048a0ccc01f8143054a0774024820d03e25fd40be817901da005c0128067033a0ed201fc27101fd00a6a6389f2801f003c19981dd0092054c3548028801f003c0728053007e01c402286ad309501c602582e713e61aa4162403f80a6003c025803f008a19bc39c8746807f014c072800f00960b9c2db86a90e5a1e5caca803f329a21b2029c0e5001e1e6c3c787a3034e049403886ad1016172c022959503b63d6c004800b0376014a092c04b02aa055c1724071834e003c3cd80e5009601c417281252b2a01240ee41258cde03b41484071801e069c01c87a3024a012c0a4804500e219c4c23834e834f012cb6480450d5a2c3a092c00f0f1e1e8c0df81d915ca0112072c00f0096039428d8a7b11561e3c3d18125034e06fe0e081bb11e1069e07281db10162032092c04b01ca13e43af81d905ca07040dd81bf122e0a4494a91a71fa24a4c38289fa801f003c092415390160e22007c1530d52146caca828b0c26003a0cac2b50eb605920b9cfe320c204747a0415382a6202c356804503b9014eac88052808b01141b34153a89e054c0aa805482bb4b9416584491035055e13d828b00165be20aac04501ca09ea02ac05503b9054e050861328460124aca867102f2012ca5d836906c904e6356813181425652097c543068101d6224842d00e904b622280388257110c01c404b8142012a093d76500710496050805a803f20949dc801e8243005c02e40d984d20cea038c3e301b201c208fc0a1045d041600c81cf0af6101455b40f581420d0206cd20107be0f748f840d18032073c2bd8a7c819b00640e7856702e5031e19e820b05cd028614c80c7005e039405040c7805e039414c8afb005e039406880c70b9e012440080d1018e202c0c68211002e0bac0d940c7805e0af2062d6e10299007e9e396aa8037006c9c9801e8177023c041802481531d7c19d409983220d8a02cc95b024220a202bc825102d0156024880080a7245c4788056806f0f6c54040298a365652001c57b06a1)))) (q (q (ReplayFast.packedGroup 6 0x154c09b807f01160c4c4db90332a92262c7da408b80721b342388553095a10ec03f8095068d01fe09b86cd08e2154c256843b0d26095412c81ff028605ac16082bf1fca39247c896f71f3608e44b2824d00fe022c59f868a82d700e409b825904b61a4c256814306663ed209bc02f059a096c17c82c30d2612b40a18f85123204dc3fe838f1f71050e01c84ff0066553209bcfbb230a00c401c9552826755840b4412182420e341c790a70ffa4292090d1850ffa1dd202ec12100ba201a090c3110bea035c3dd812081ef0a5c07b412f820a003c19281f881ef025c6814057864a0412020c1bb00722cec15381d70182010402b813281a320240b2871d0e92091202bc0e903d500d60a1802f013600d2013c3b30792009c068812f0512015c07b823480af074c01c87dd0e32044c02b871d044e1d242449481048904d60d282b8825f513c44b811f87960a1a068c269289e09ca013c3c9004e0344139411d820a02aa068c0d1079609b4c7d816b03e503460e9803903ee0a0c11480ef085625a40d28132804f0f240688027015a005c01781d30072225c120812b02a6078c3a48281061e047c03a80710bfe2444485830510e624c436682450e3a05543db87c7127a279c0f286ad02da048c060813d026e129403484b1052e0c42068c64f00720344087823501560414237827722ba089a087c19b037622c43eb844705ca05cc097864a81a302b40958153033e078a01ac10f0245009e0e980390c56225c01a945507120a0408f80270e3a17fc4828319264e1f8c13e8489019900d600b87b7035e009e44b862b0326005c0e9803905020c3c08f85b30bfe24f44f38905120e2444485816d264e21cc49880350e92009c14b81b100d2020c0478373026d009e32781d30072016c16880c12876034409a80e90a9a009a068c069023a1bbcc87854904fa0344103824885a300e4512813701d2009c03487cc806b00d401781d300720914182869705a211dc22e823f026a09f407780cc85a3192446689210e4e1fec384863903720f2c13e40a183721094168406580ca0d42013c0a1004d04be050812f06a1007e00f835081b303641a8405b8142016c1a841fd86a202840fe410586a2028408241c786a202840e3427b814209ea0fdc1fb06a1034e05080d2815302a41a840438142010a19ac0a1073a0d42197ca9306a10cb621f83508347068c1a841f183e20d42195c7f106a10ca66ad8350864f13041a8432381421a1a0f2c1e506a10c7e050878886371df41a843198cb20d420edc1db06a107360e68350816702cc1a84317a8ce0d42189d23f06a10c3e050948c861b273c1a84309a6520d42182d3eb06a10c0605094ac85f7028459342f781422c9217ac0a116290ba605085e485cb0284885418d86a202840c64207840e0d42171c54706a10b86779835085bf388c1a8418383060d4216ac0a11d4d0b464408350831306241a842cf88f20d42165c4b906a10b2659a8350858f25041a841538142054a162cc1306a10af696f8350857732941a842b9b0520d4215bd8ef06a10ad6b3083508563288c1a842afac020d42156d68106a10a8e544835085430284b04429f94660d4214dc0a12f110a66adb8350852b02842a240e581ca0d42065c0cb06a10a463b4835085170284576428981422f6a143c0a11c4d0a160508ada850702846124281814229e213fc0a1159909f60508c5884ef02845ef427581422622139c0a1174909b60508d9e84d7028456042698142366a132c0a1156d098e0508a7c84c30284526425f8ab20d4212ec56b06a1096e3b9835084b31db41a842558ece0d42129c56f06a109362b983508493028462940c5818a0d42123c77706a109163bc835084871b4c1a8423f8d9e0d4211ec57506a108ee0508b6a846f0284462423581422d4a119c74b06a108be3bd8350845b0c641a8422b86360d42114c0a11a55089e0508b92844302843ab41a5818202da0cfc07507d9008e011835081c700e405540238136008a068c0a1183103360508d5c80bb1eec0d2805c80730d4405085530af615e42b9819f00720a5c1138bda80730d4405085730af615e42a9819f156e033406889a104420d4405085730af62adc2bc8039064a0eccba48d9a819b0d4405085730af615e42a9819f00720c9400b80cd044e2f6c05082a701c602dc08090a902ea02ec137422781420d442b9857b0af2154c0cf83c9156d033605083510aa615ec2b9932d019a2adc1fa822187922f6a10fc0a1093208fc214818b12762f7a10dc08900fa10d40ec4217866602da07dc0fb01fd07b61058628838b00bc1998418819f005ca6581ed038a01ec07f80cf0b3108460508325052e0dac049817b01a5083621999748417028455b81170a25080e007804b0405082630d97f6840700dc06e4147828e03fa02cc30f07560162032c75f00c905761ed815c825f1d7c097401f8ebe007a06cc75f01b1016e3af805a83fb1d7cb7f41058ebe0d02068c75f020903363af80d080731d7c066401b803600e20afc15f007107ee3af96aa810b0f6c042416782ce00e20fbd4c3007107ce1ed836e83e31d7c18641ef87b613da0e4c1c9007107963af82e283c7515c01c41db8ebe284a0e8c3fb0071073e5028038839b1d7c3f941cb87b60f120e0c721007106fe2418038836b0f6c5a741a787b6) (q (ReplayFast.packedGroup 6 0x99411e8027805e000c19980b7004600341328003017a09fc03b94f68047003400180bd04fe00bca27808d042e08dc0c3807f28c1000e0168a97001a0994001802d004e08dc0178261013a111c087809b0046071c091409d801a009c17d8236805b00340138237007200b413294f7120a24449938873013900b6006826127721c644128165014a09ac2c681e9005a068a052c00d004e08dc13f8261277209e4135841f014a0c54036823f05960882052c00d04c209e40b288151e0e1edc20f8027046e0294140827f0072061c19182852a62558c47986271b3902960068027046e00e401780ab001e1d5417b4027801a098401381af0501009e006944f04ca000cacc8905120e244499386dd10e6009c04ec221001a099413f80030117122409a4027801a513c1328ae702da4f64af28b7904d50036013800c803f0a5c069400d817a022c1e4801f023e022c1e4801f051200bc1318027066602dc0ee80ed1516003200fd44f003e4ee413b401f8e320a3c4128027011a08fc00f914e81170f24013808b0502027c11a8027013a022c140809f005e0ccc139827502a605c4212827707aa0a9c0ee823b0e9a0a941118405128a0d4c48e82f1044d022e05380a50115029e04e82350506225c13e802f004e0ccca2981dc814b027405281f3079609b2052d2cb120a4c9cc8780e9084a190c0dc890d056e009c05282270fba0ccc44b81d903ba05b40d4814f0aa6548406640a5884a190c0dc890d080a0b2204ec08b072a009c04e83cb08420a0404f81f304ed027e00b8010813b022c1ca81f3077e09f2048c02f042d022e0178027042d0226108828480ff0c841428189044101de48293272fee0882035c1b908620b3a033c20f0525017e19985b90802249c0a74053a82e5dfc02d817680a308141cd404980d60c4406b80c4807f016c097403384ce02a2018c29d084500b634f870f0d76108c0fd402581560a340a581c5043603fa002c02f059a014c002829100621a54125802506ae00cc01f80491fbe3fb40078fd703ea2214443936f115e3cdc0168f9d1fa2032c363812b040a5fc40334049807e00940188005005e0b343fe805100be003c024405f80a600bc16680050062009401f87fd0d2a092c1ab838f1fb90146017869504960d5c148838f1fd5012601782cd0ffa00fc0188695000a092c0128357102601241c78fd480931a54125835703ea221c457802d1ee100fe01780310d2a0014125802506ae0b344aa4033805e00c434a8005049600941ab8291059a014c0198a3d12ba1d4c0078ab103ea2214443936f10c622bc79b8ad11026032c55a852d05e603f4212833080670e04018402d889e0bcc1984025800a0a44019802d0282403c016802f058600cc0188147011201f40a081ff007e017c01280490cba1ff446f83931386058c1be88e88093404c3fe838d06ea0e3c7fc8163207500fe0168033000a00c41258695028200bc1668f4702d20294063402d805e00cc00780310d9a00fc016809f0ffa01242588aaf071e414a024c033005a00bc01f800f0d9a027c3fe803100a220a2016c02f059a00141488031049600cc007803f00920814065802d1da220a43fe8051871e3b3a016c69521e200b44468857026601dc0288f4a80931b34766905120be3d4c46c957c807f00bc1668f9f016d00ce029809c8063014c04e800505220be4869803100860be4865803f000a00bc16682f9009242fc0198f6680930be401881411ff500fe018802f0586051c044807d012205040218069000a0be406583210386432c7fd802f059a0be416190d70ffa204c226871f05e6088438686350b4a3d9c0ee85030da900c60028291005e0b3417c82c30d9a00c4024800f075a05349f9803e80930014148802f059a0be41618053009100c60028291005e0b3417c82c300a600c4024c0dd1cf2022c8da4031800a00bc16682f905861b340078205006201240658f0100fe3b1477b8eb71dde00ce0198849123d01fe3668ebd00fe408c7a49015014e104c80d40a785da204c80c407f94162144429936f10ba247c1814049852246bc77e90211f2600cc12b9400806300bc16682f90586050a002c02f0586001417c90c2800b00bc1618005059a3db2002c02f05f20b0c02986cd006201fc053896301863c6409b86a921e20944002888d10ae01dc09880490241029e0178137014a00bc161807f001e029c0b9816b220505ce17c8713005e0b0c366823104a2090c4878ec7040a5c44b7080af003105ae05380050d9a00bc161807f02d612c476f416b805e0b3417c82c3040a657c763814381fe09c405e96e080ff00bc161807f0ffa194c03f87fd00a6050c05382f9005e0b0c1c6837502d605cc81890a100760e7a0b9c141206905ae0b581412056058c7f8416b85de058c8504143805e04de34a813680ff1a54017807f014e04de127816880ff00bc161805300fe1dfc0a0896280ff014c01782c3200200bc1618141071e490a029c25b00fe014c01782c305f204dc021923b22f22a941c787fd247104de029802f059a0be4161825b04aa154c36680c305aa00e406e808b1f6e460478f957d000a588a045c29502e6049a029c25b00fe09640299237005e012c17380390665014e01782bf058201fc52d825504b2154c94f832b0e020e341c790bb00a64aca03fc25b04b2) (ReplayFast.packedGroup 6 0x1b744398019016e04040488155018205b43db82b92bca1cac0a983b90cc90066001802f0e3a004400982530c12599c48388dd0c8a001405b80c105ba143427181271342397c73987fd071e39c2009c0030022045c0064005801a077c01180050e3207b2002c0030046001412e802f00320044006864f0c8a50b4153802d120a241c4848333264e235c0ee838900261edc16387c90bc21f2c18b80690052260c4c988690b9a1d340c08197031a017a014c389005e06e410a9895083e03a4014881f05b60532011c005005e008c199802d000600bc011833301821c74002825d003200340ef81ed1e0e20943db8cf92ce2264c035872a80470774001871d000a00bc008807f0046014c32282bb167e0764185863d083200b4031814d020e05844d3803680c701f401d868a805b000c327802c80a7000c38e8011000a08fc12e8019001a077c03f81ed1e0e20940739461054e5bac05a9443167e59c419085430e9220542f691d700de014c123830b029a00ec0644053800624b449a80b310e2264c162872a80471c740028011001a077c03f802303da518407f80a90641008e0018645072e0aea002c003005e0064008800d00fe008c12980050c6a4574102833301f60a9420e40058006008c00882530c12599c4829327001a0a9c03f832503720854c4a841f01d200141c48029015e1c5c27840298172039c0eb81bd106d0016001802f001a004401182530156003c03f82050c8a24fc00287fd00a6026a002c0030022008c12986092cce242c498800d054e00640ef807f1012201c38e828f053a0014c2e815d03961d243ad8215048a080431a822b040a2baa002c003100e1edc40480110046094c3049667121223fc00681df00fe018c3e582e10fca0814002806f0051018e00182530c8a006400680cb10d1008e00681df00fe10e40f6401980060064008800d289e082c30480630046005c04981af2a8a1caa011c35b0046018e00c801700060044006944f054e082c12986452146241c36e88e32a4206f40b680bb035500660178003001a513c1058253002219148518907002600641ad802380220ee44c3401980060044a27800d0416094c32290a3120e004c153807f0fba005ca32872b22ba0ccc59f81dd03b216640d48107094a44c40a6855111c20c2c3a483088027000c15a80b30f6e1c741c440118006004c006820b04a602ac0018013005e003410582530c8a0044530807f001e006405681530256090449b8103033a1d643ad853d0a82566403a80710e9e241c15486dd07121edc350892f1b3a0c4405d88b68033000c009802f001e01fc149800d0416094c0ef80672d5e24dcacc85ff120e551436e82050666116cb6a401380fe10e4009864f001a077ca2782f50022044c0358292802701fc19094608023000c29a800d03be01fc031825d0022193ca2782f50032008a008c00300261edc031800d04161b7c49b86070a6a2984149832900222c6a031c0030a6a0034036820b0c8a0294031809080db10e403f401980da0c3414940138a6a0034783820b0026006449b9455076e22da00cc0030c8a50b448388dd04a653e4239816d014a0702009c003001a3c1c10582530c8a14d403f8013116e515449b95990bfe241c36e801900c70b7c1494019864a081404380628027000c006820b005e14d403f81a10c165f6c482932705260ca41068333040a03a45a882a50025003603f800d003218c42898a61017a042c14988b704560454488887300810066006801901862c7c2c840c3801a00641dc85d9018651942d840c38006003400c81ed0772176412982bd018a103ca90401980fe005c00c810b1635006600180bd049a043c00c400d8006513c54b86310b22030c30981e9001a0ef415a40c38006513c03f86311356164478388250b1a1edc18a8195056a0032041c00309ca09340dc98c30bc65fe203fc07f0e323c1c41280b5051e59c40e687c680ff000c06180bd03da094c322807f0122020c06388690bb2032e49f8664818f029405e83b70b21020e00180c3005e0ccc0ee816d017a01fc048817903b206dc0f682530342027c0bd8017086a19dc04180cb0772031a065c003018602f403f86310a6a29240c582ae818f000c1298869002207745bd89868187000c082824d0155019e001864500cd01fe00180c700fe030c1058253023a024400181b90c8a0c6c48289070a6218d41e88292818f000c03f80c30416094c0ef811d0c8a07bc04840c3818631c44ec40c3800601fc12f8c710c5216443188645214600bc48288e5023a0ccc06181fd0b4a043407483d911de0a9415540c38006097c055407f80fe030c07b862b018b18c41e788ee8187000c0fe80a784ba02aa03fc0030416094c03f80030416094c08e809383260a5c04981b280af016c02b40a5800610bcac5831a8107000c386872b2a4253e4149808325c1027605483272489026eaae872a81130074007831080ff07f4055402d84ba009e02d80aa80470c84055400d87a224da001c023001a00bc001833304c200b40138237002201fc04981dd0aa60cd41758088804f0034001802d005e0ccc0138553000203ec41082a504d60f64145402d801a008c132823d00fe00b411b407f801a008c132802f00060ccc05e8261002202dc0ee828102da54841358077912e07ca016c00d0046))) (q (ReplayFast.packedGroup 6 0x17e40c9818f02ae05e488080a9012e005c18e81aa80070034a2780550156016c14b806b002207740d680c100d2000a008c00d289e0154055805b052e0a9c0ba817b002e02ec039400d805e02f4199809f03ba0a9c00b859902f619dc03d92e1001a241c36e80c5006e024c0648c62801b01b402a90a32b32318a002c079001a01b402f8905264e004400980050122019c051807f01d2176c014801b061602d2002c005005e01ac02f890b126201540df80ad006200cc095824102a6040c058819d0e9201c403a822f048a1b3438e81551ac61f1c07286ad0002150429e805b0e9e02ec1884033912e00c60df8049035e0744696841f01850096017806b0182038406a800300d201ca009c011001a017c4858931120a4c9c02a80130122028c074801b061625e4012882101a10096017800d00be004c0488905264e028c074801b054a00445838b9c803700bc19981d90c7a2cfc0ee81c501fe018c0a64013801a01540558079020a11bc017800d0092004402a80130036073c5ce8b7b172d006e002800c80270034009800580520012009c01102a62e2a008c00d00be24444398905264e01540458091001a017c48888c3007e01140148032801b00bc03c81df0136004c008800108de003c6b68a992d5e011418f801b00b601f41998091054e077459f85990052003417e8aa88037026c008846f1ada000410280d7052e0004102846f013601246d48241024a04ac2a180a4802300bc04d81df002228246b68d5f0c4a63eca3a8ce310422c2c44b834b1aca1d24018871d053a0194037801b0d8a02e4150802181760222008c02f0136077c00880250666027c15381d903ba005c2cc863d02f6064401081fd052e024c06d971300de0e840598da8804300bc0c8807b0042053c15280e900c2007cba6803f199238bc121823301290096008809b03be00e40778489020a21fc04288eb112e02747174011808a077c048803901de0414b7a8e530022012c012401380f2077c180801308de2f8a009c079173200fc0ef830100261c745854019805e016c04b801880f300bc327944f0136209478393b90e321edc4cc828f053a0acc231874900f2023404180bf0cc659c40b6832117d6029c5f340838e9226640418be7032a2e745f58489279602ba046c02f00f2513c327809b2772266478387b7104a085c0898b9d175a126c06c887b17ce1b740ca80af17d501e638c8825289e193c04d93b913320acc3a4829d051e118c0ef808d087200e45f3807901e2558c04195e702262eb2002c0a10009036610f800481af4ccc00240038836000a067c307000503360b3800281970cbc00240c983ce000a063c32d000503160ea800481870e1c00240b98c9a000a05bc00505c6000a05ad4c1000902ce0b78004815f24bc00140a79852000a052ce510009028ec878004813b0ab4001409b822e000a04ac29f0005021e574800280ff4f5c002407d88e6000a03cc4e5000501de323800280db1914001406b83a60012033c42500090156129800280a70f1c002405187920012024c3b3000901162158004807f08b4002403787960012019c455000900b6001802f049a05f4a2a96af0f8a1ef40258139008a0ddc0bf89d0803b000c002864501be0a62000c033003a000401b80e3005a00bc152803f00f22cfc028403f8d3e204ca3a8182806f00cc01680e3006e01440cc863f0276076201bc01d01c60004016802f07120a943c3401d80660c9401b801d08760a5c0bb80e3005e0ccc02a4037805a038c0a2813f167e046a019c0a7000500b601680e3051900b600180e3014e03ea014c40500090046001824d203a29fc008838f06ea0e3482d90392baa3fda012c003000a074c126903101b200cc17f4011800602b4126824102560a6c825400d820e6002002c03700060034126800508de0472006c005277202f40168003004a02f4008800d005e0a943a08aff11de08244334025800600a4129802f00220014671846f1616208433d82d300ca00940a8402d801a01dc0024029817a0034002802900ee220a014c0030e1a02f400681b50c5206e40298004804716fc09e81d88023000c008800d000a00bc9dc8ce308de05c458588210e921c3c0ed8065039a1c7415086c52b86008c1298029020a3aac08c8aea8053000c008802f000a4ee4237817119c61d2458580650e3a076c362802304a651d400680bd004a089403740238006001438689af12ae0ac432680950146022200cc05b025200fa008c003005200140118327019e00640f8802d04a61914006804919c611bc58587490e1e07bc032802503c2080c0084023800a0034011841f19c611bc585882106961c3cbad82a105d220dc16c405f8636000a016c003000a003401180492772107c014870d0c5206e401680cf1106014e0c382af08de26ba016c003049a00b2024c023088e00a201bd3b9000900a60029475000600a400293b90432094c006806f017a00b600293b9104211bc082809c80530034002802300de02f4193802910424732014c0052e2a338a011d4750009006619381f10665004e00180f905450036006802f015a001407a882119c611bc1a581cd2baa057c0848a5a801b00340568005053a048c07a882108de0d2c1509393021100460518048801b2c2c002c003001a0044002801304a61824b3389071222) (q (ReplayFast.packedGroup 4 0x54004801100720a5c06d800b003e09bca2a817d02a6012c9c98376801700bc00380db00220a5c04480170006513c00781050216002c01b8c67003201743f58ea9161d002e14b94d8800f00bc00d81cf0036513c001801702b60044014800700b6004a003c02f001626f44dc806b0072000477289631352316c088802b00b229fc09e82c105ae013c07580f302b222943808007113e5c5a009c02f052e513c0088003002e056c00d800f0042038402680128043005c32b800b805e002c06a84568037005c1a44011802e087401c944f0036004401d803d011e016c023401b8006513c0408012802300bc001944f00865abc62f8017086a008c0088c5b020a003404b801380a62ff2008c011289e000402b805b030a5d22008d44f00060124613400d80ee180403e80c7010e033c1c885c4800701b40068299122221cc0358003037e0104008806d001a0a6400181bf121624c4035805501a220840624011801a0044001802f02a602b40df806d0532242c498806b00aa513c44b812b020602c4120819d00e21d2405b82450d9a1c740aa8d6301ca00042a0853d00b61d3c01040118006004c0a98010802701246084011805e00340018c1b019a0a5c008893d02da00940a440118bd623da001c00d00d60154a2782a70156016c14b80030be6) (ReplayFast.packedGroup 3 0x51000600140008007006e2d72003c003000200149dc846f02e22c2c5ac8b4b16aa2d5c38e80552b325ab40654003952e31c405e800100922ea45c5801d00da02f40358039025a00d2000c005005e513c0018001017a0ccc4dd82a703ba05ec2cc867700f64b8401b8c66800300bc001944f0072005c008800700120054000800b052e036c044800d020a042c014852f006e319c00c87eb0fd2084c0d385bd0131003614b80d304de51540be804b106e0dda005c039289e009a000c0070012005c00581c9289e016c00080070012000c62d802d18be09ec006400b800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36982 : (runProg 6 (evenMask 217) (s36982,get4 s36982 0) p36982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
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
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h64 h78 h80 h87 h90 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3199 126),(R (R Z7056 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4388 u87 87),(R Z7611 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1518 u125 125),Z5210,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u43 Z2244 43),Z5791,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z175,Z3465,Z7190,Z175⟩,⟨Z1065,Z4636,Z7787,Z1065⟩,⟨Z1770,(R Z5328 u87 87),Z1770,Z1770⟩,⟨(R u113 Z2516 113),Z6366,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z328,Z3735,(R (R Z7335 u16 16) u80 80),Z328⟩,⟨Z1164,Z4843,Z1164,Z1164⟩,⟨Z1959,Z5468,Z1959,Z1959⟩,⟨Z2679,Z6794,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z503 78),Z4080,Z7431,(R u78 Z503 78)⟩,⟨(R u28 (R u26 Z1318 26) 28),Z4959,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨Z2077,Z5664,Z2077,Z2077⟩,⟨Z2868,Z6932,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R u126 Z3291 126) 127),Z7079,(R u65 Z31 65)⟩,⟨Z960,Z4494,Z7639,Z960⟩,⟨Z1573,Z5248,Z1573,Z1573⟩,⟨(R u107 Z2276 107),Z5824,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z192,Z3525,Z7232,Z192⟩,⟨Z1102,Z4734,(R Z7832 u64 64),Z1102⟩,⟨(R u107 Z1819 107),Z5364,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R Z6598 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z357,Z3816,(R (R Z7363 u16 16) u80 80),Z357⟩,⟨Z1214,Z4868,Z1214,Z1214⟩,⟨Z1988,Z5500,Z1988,Z1988⟩,⟨(R Z2755 u62 62),(R Z6828 u64 64),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z565,Z4196,(R Z7460 u64 64),Z565⟩,⟨Z1399,Z4992,Z1399,Z1399⟩,⟨Z2093,Z5689,Z2093,Z2093⟩,⟨Z2885,Z6960,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3309,Z7139,(R u65 Z66 65)⟩,⟨(R u28 Z997 28),Z4538,Z7675,(R u28 Z997 28)⟩,⟨Z1610,Z5272,Z1610,Z1610⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),Z6054,(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨Z247,Z3618,(R (R Z7294 u16 16) u80 80),Z247⟩,⟨Z1124,Z4775,Z1124,Z1124⟩,⟨Z1869,Z5398,Z1869,Z1869⟩,⟨(R u113 Z2605 113),(R Z6730 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z386,Z3863,(R (R Z7384 u16 16) u80 80),Z386⟩,⟨Z1243,Z4891,Z1243,Z1243⟩,⟨Z2028,(R Z5542 u87 87),Z2028,Z2028⟩,⟨(R u126 Z2777 126),(R Z6877 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4238,Z7483,(R u109 (R u78 Z654 78) 109)⟩,⟨(R u28 Z1421 28),Z5013,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨Z2155,Z5722,Z2155,Z2155⟩,⟨(R u126 Z2984 126),Z7001,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3378,(R Z7166 u64 64),(R u65 Z127 65)⟩,⟨Z1021,Z4578,(R Z7711 u64 64),Z1021⟩,⟨(R (R Z1674 u80 80) u92 92),Z5299,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R Z6242 u16 16) u80 80),(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩⟩,⟨⟨(R u78 Z290 78),Z3677,(R (R Z7315 u16 16) u80 80),(R u78 Z290 78)⟩,⟨Z1143,Z4806,Z1143,Z1143⟩,⟨Z1889,Z5443,Z1889,Z1889⟩,⟨Z2659,(R (R Z6770 u16 16) u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z437 65),Z4018,Z7411,(R u65 Z437 65)⟩,⟨Z1296,(R Z4938 u87 87),Z1296,Z1296⟩,⟨Z2056,(R Z5568 u87 87),Z2056,Z2056⟩,⟨Z2841,Z6911,Z2841,Z2841⟩⟩,⟨⟨(R Z746 u16 16),Z4326,Z7573,(R Z746 u16 16)⟩,⟨Z1471,Z5036,Z1471,Z1471⟩,⟨(R u43 Z2222 43),Z5762,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3052,Z7027,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R Z7062 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z921,(R Z4402 u87 87),Z7616,Z921⟩,⟨(R u26 Z1524 26),Z5214,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u43 Z2248 43),Z5797,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z179,Z3491,Z7200,Z179⟩,⟨(R Z1089 u87 87),Z4660,(R Z7793 u64 64),(R Z1089 u87 87)⟩,⟨Z1774,(R Z5334 u87 87),Z1774,Z1774⟩,⟨(R u113 Z2520 113),Z6466,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z335,Z3760,(R (R Z7339 u16 16) u80 80),Z335⟩,⟨Z1172,Z4850,Z1172,Z1172⟩,⟨Z1965,Z5474,Z1965,Z1965⟩,⟨(R u49 Z2687 49),Z6806,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u43 Z522 43),Z4090,Z7438,(R u43 Z522 43)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z4963,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2081,Z5668,Z2081,Z2081⟩,⟨Z2872,Z6937,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3295 127),(R Z7106 u64 64),(R u1 Z36 1)⟩,⟨(R Z984 u87 87),Z4502,Z7654,(R Z984 u87 87)⟩,⟨Z1578,Z5254,Z1578,Z1578⟩,⟨(R u45 Z2300 45),Z5832,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3542,Z7239,(R u1 Z200 1)⟩,⟨Z1106,Z4740,Z7837,Z1106⟩,⟨Z1837,Z5375,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6658,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z365,Z3825,(R (R Z7367 u16 16) u80 80),Z365⟩,⟨Z1218,Z4873,Z1218,Z1218⟩,⟨(R Z1994 u110 110),(R Z5523 u87 87),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u126 Z2762 126),Z6852,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z606,Z4212,Z7468,Z606⟩,⟨(R Z1408 u92 92),Z4997,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2097,Z5699,Z2097,Z2097⟩,⟨Z2889,Z6967,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3322,(R Z7144 u64 64),(R u65 Z70 65)⟩,⟨Z1001,Z4554,Z7679,Z1001⟩,⟨(R Z1619 u87 87),Z5278,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6086,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z271 u14 14),Z3633,(R (R Z7299 u16 16) u80 80),(R Z271 u14 14)⟩,⟨Z1128,Z4781,Z1128,Z1128⟩,⟨Z1875,Z5409,Z1875,Z1875⟩,⟨(R u113 Z2616 113),Z6739,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z395,Z3881,(R (R Z7388 u16 16) u80 80),Z395⟩,⟨Z1247,Z4922,Z1247,Z1247⟩,⟨(R Z2043 u111 111),(R Z5546 u87 87),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2787,Z6886,Z2787,Z2787⟩⟩,⟨⟨(R u109 Z663 109),Z4254,Z7504,(R u109 Z663 109)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5017,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨Z2178,Z5739,Z2178,Z2178⟩,⟨Z2999,Z7005,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z141,Z3392,(R (R Z7174 u16 16) u80 80),Z141⟩,⟨Z1028,Z4596,(R Z7732 u64 64),Z1028⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5307,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6270 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z300,Z3683,(R (R Z7320 u16 16) u80 80),Z300⟩,⟨Z1149,Z4810,Z1149,Z1149⟩,⟨(R u45 Z1899 45),Z5449,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2663,(R (R Z6775 u16 16) u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z449 65),Z4028,Z7417,(R u65 Z449 65)⟩,⟨(R Z1305 u90 90),Z4943,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2060,(R Z5574 u87 87),Z2060,Z2060⟩,⟨Z2847,(R (R Z6918 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z750,Z4331,(R Z7577 u64 64),Z750⟩,⟨Z1490,Z5043,Z1490,Z1490⟩,⟨(R u107 Z2228 107),Z5768,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3083,(R Z7033 u64 64),Z3083,Z3083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3244 127),(R (R Z7066 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z932,(R Z4410 u87 87),(R Z7622 u64 64),Z932⟩,⟨(R u126 Z1549 126),(R Z5223 u87 87),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u43 Z2252 43),Z5804,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z184,Z3498,Z7215,Z184⟩,⟨(R Z1094 u87 87),Z4682,(R Z7807 u64 64),(R Z1094 u87 87)⟩,⟨Z1780,Z5352,Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z6482,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z348,Z3764,(R (R Z7344 u16 16) u80 80),Z348⟩,⟨Z1204,Z4856,Z1204,Z1204⟩,⟨Z1972,Z5481,Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z6813,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4102,(R Z7443 u64 64),(R u107 Z547 107)⟩,⟨(R u26 Z1326 26),(R Z4970 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2085,Z5674,Z2085,Z2085⟩,⟨Z2877,Z6942,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3300 127),Z7112,(R u1 Z41 1)⟩,⟨Z989,Z4518,Z7663,Z989⟩,⟨Z1586,Z5260,Z1586,Z1586⟩,⟨(R u45 Z2308 45),Z5847,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3550,Z7259,(R u65 Z226 65)⟩,⟨Z1110,Z4744,(R Z7848 u64 64),Z1110⟩,⟨Z1853,Z5379,Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z6713,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3829,(R (R Z7373 u16 16) u80 80),(R Z375 u16 16)⟩,⟨Z1222,Z4879,Z1222,Z1222⟩,⟨Z2008,(R Z5528 u87 87),Z2008,Z2008⟩,⟨(R u126 Z2769 126),Z6858,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z615 u92 92),Z4220,Z7474,(R Z615 u92 92)⟩,⟨Z1412,Z5003,Z1412,Z1412⟩,⟨Z2101,Z5710,Z2101,Z2101⟩,⟨(R u113 Z2928 113),Z6973,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,Z7155,(R u1 Z91 1)⟩,⟨Z1005,Z4562,(R Z7684 u64 64),Z1005⟩,⟨(R u28 Z1630 28),Z5282,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R Z2456 u64 64),Z6138,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z276,Z3649,(R (R Z7303 u16 16) u80 80),Z276⟩,⟨Z1133,Z4794,Z1133,Z1133⟩,⟨Z1880,(R Z5421 u87 87),Z1880,Z1880⟩,⟨Z2646,(R Z6747 u64 64),Z2646,Z2646⟩⟩,⟨⟨Z402,Z3984,(R (R Z7392 u16 16) u80 80),Z402⟩,⟨(R Z1251 u87 87),Z4928,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R Z2048 u111 111),(R Z5552 u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 Z2815 127),Z6895,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u78 Z705 78),Z4266,(R Z7538 u64 64),(R u78 Z705 78)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5023,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R Z2202 u110 110),Z5747,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7015 u64 64),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨Z161,Z3397,(R (R Z7179 u16 16) u80 80),Z161⟩,⟨Z1038,Z4604,(R Z7775 u64 64),Z1038⟩,⟨Z1731,Z5317,Z1731,Z1731⟩,⟨(R u113 Z2508 113),(R (R Z6286 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z309,Z3691,(R (R Z7325 u16 16) u80 80),Z309⟩,⟨Z1155,(R Z4818 u87 87),Z1155,Z1155⟩,⟨(R u109 Z1930 109),Z5458,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2670,Z6780,Z2670,Z2670⟩⟩,⟨⟨(R u26 Z469 26),Z4040,(R Z7422 u64 64),(R u26 Z469 26)⟩,⟨(R u28 (R u26 Z1310 26) 28),Z4948,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2064,Z5653,Z2064,Z2064⟩,⟨Z2856,(R (R Z6924 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4352,(R Z7587 u64 64),(R (R Z775 u80 80) u111 111)⟩,⟨Z1500,Z5051,Z1500,Z1500⟩,⟨(R u107 Z2233 107),Z5774,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3100 u92 92),Z7041,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7074,(R u65 Z27 65)⟩,⟨Z941,Z4474,(R Z7629 u64 64),Z941⟩,⟨(R u126 Z1560 126),(R Z5227 u87 87),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u107 Z2272 107),Z5817,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z188,Z3517,Z7225,Z188⟩,⟨Z1098,Z4698,(R Z7822 u64 64),Z1098⟩,⟨(R u43 Z1789 43),Z5358,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),Z6574,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3799,(R (R Z7349 u16 16) u80 80),(R Z352 u87 87)⟩,⟨Z1210,Z4862,Z1210,Z1210⟩,⟨Z1979,Z5489,Z1979,Z1979⟩,⟨(R u113 Z2726 113),Z6823,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4110,Z7456,(R u107 Z556 107)⟩,⟨(R u28 Z1366 28),(R Z4974 u87 87),(R u28 Z1366 28),(R u28 Z1366 28)⟩,⟨Z2089,Z5681,Z2089,Z2089⟩,⟨Z2881,Z6950,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 Z3304 126),Z7122,(R u65 Z62 65)⟩,⟨Z993,Z4528,Z7671,Z993⟩,⟨(R u127 Z1602 127),Z5268,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 Z2312 45),Z5994,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3594,(R Z7286 u64 64),(R u65 Z233 65)⟩,⟨Z1114,Z4748,Z1114,Z1114⟩,⟨Z1862,Z5387,Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z6719,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z380,Z3854,(R (R Z7379 u16 16) u80 80),Z380⟩,⟨Z1238,Z4885,Z1238,Z1238⟩,⟨Z2021,(R Z5536 u87 87),Z2021,Z2021⟩,⟨Z2773,Z6865,Z2773,Z2773⟩⟩,⟨⟨(R u45 Z634 45),Z4233,Z7479,(R u45 Z634 45)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5007,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5714,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u26 Z2962 26),Z6980,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3359,Z7160,(R u65 Z117 65)⟩,⟨(R u28 Z1009 28),Z4570,Z7699,(R u28 Z1009 28)⟩,⟨Z1655,Z5289,Z1655,Z1655⟩,⟨(R (R Z2460 u16 16) u64 64),Z6190,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u78 Z284 78),Z3656,(R (R Z7307 u16 16) u80 80),(R u78 Z284 78)⟩,⟨Z1138,Z4801,Z1138,Z1138⟩,⟨Z1885,(R Z5425 u87 87),Z1885,Z1885⟩,⟨Z2651,(R (R Z6764 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z406,Z4008,(R (R (R Z7397 u16 16) u64 64) u80 80),Z406⟩,⟨(R u26 Z1255 26),Z4932,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2052,(R Z5559 u87 87),Z2052,Z2052⟩,⟨(R u127 Z2827 127),Z6902,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u110 110),Z4296,Z7569,(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨(R u28 Z1433 28),Z5030,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u43 Z2212 43),Z5756,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),Z7022,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z165,Z3460,(R (R Z7184 u16 16) u80 80),Z165⟩,⟨Z1044,Z4626,(R Z7781 u64 64),Z1044⟩,⟨Z1755,Z5321,Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z6326,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z320,Z3712,(R (R Z7330 u16 16) u80 80),Z320⟩,⟨Z1160,(R Z4823 u87 87),Z1160,Z1160⟩,⟨Z1943,Z5464,Z1943,Z1943⟩,⟨Z2674,Z6788,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z492 78),(R Z4066 u87 87),Z7427,(R u78 Z492 78)⟩,⟨(R u26 Z1314 26),Z4955,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2068,Z5658,Z2068,Z2068⟩,⟨(R Z2864 u64 64),(R (R Z6928 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4378 u87 87),Z7601,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1514 u125 125),Z5198,(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u107 Z2240 107),Z5780,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3104 u92 92),Z7051,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3202 126),(R (R Z7057 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z883,(R Z4392 u87 87),Z7612,Z883⟩,⟨Z1519,Z5211,Z1519,Z1519⟩,⟨(R u43 Z2245 43),Z5792,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z176,Z3467,Z7191,Z176⟩,⟨Z1076,Z4640,(R Z7790 u64 64),Z1076⟩,⟨Z1771,(R Z5329 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R Z6446 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z330,Z3756,(R (R Z7336 u16 16) u80 80),Z330⟩,⟨Z1165,Z4845,Z1165,Z1165⟩,⟨Z1961,Z5469,Z1961,Z1961⟩,⟨Z2680,Z6797,Z2680,Z2680⟩⟩,⟨⟨(R Z509 u90 90),Z4082,Z7432,(R Z509 u90 90)⟩,⟨(R u28 (R u26 Z1319 26) 28),Z4960,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨Z2078,Z5665,Z2078,Z2078⟩,⟨Z2869,Z6933,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 (R u126 Z3292 126) 127),(R Z7081 u64 64),(R u65 Z32 65)⟩,⟨Z970,Z4496,(R Z7642 u64 64),Z970⟩,⟨Z1574,Z5249,Z1574,Z1574⟩,⟨(R u107 Z2277 107),Z5825,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z193,Z3528,Z7234,Z193⟩,⟨Z1103,Z4736,Z7833,Z1103⟩,⟨(R u107 Z1827 107),Z5367,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),Z6606,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z359,Z3817,(R (R Z7364 u16 16) u80 80),Z359⟩,⟨Z1215,Z4870,Z1215,Z1215⟩,⟨(R Z1990 u110 110),Z5503,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2756 u62 62),Z6849,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u28 Z573 28),(R Z4200 u87 87),Z7464,(R u28 Z573 28)⟩,⟨Z1403,Z4993,Z1403,Z1403⟩,⟨Z2094,Z5694,Z2094,Z2094⟩,⟨Z2886,Z6962,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3310,Z7140,(R u65 Z67 65)⟩,⟨(R u28 Z998 28),Z4540,Z7676,(R u28 Z998 28)⟩,⟨(R u127 Z1611 127),Z5273,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 Z2330 45),Z6058,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z263,Z3619,(R (R Z7295 u16 16) u80 80),Z263⟩,⟨Z1125,Z4778,Z1125,Z1125⟩,⟨Z1870,Z5403,Z1870,Z1870⟩,⟨(R u113 Z2612 113),(R (R Z6732 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z389,Z3866,(R (R Z7385 u16 16) u80 80),Z389⟩,⟨Z1244,Z4894,Z1244,Z1244⟩,⟨Z2032,(R Z5543 u87 87),Z2032,Z2032⟩,⟨(R u126 Z2778 126),(R Z6880 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4240,Z7484,(R u109 Z657 109)⟩,⟨(R u28 Z1422 28),Z5014,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨Z2175,Z5726,Z2175,Z2175⟩,⟨Z2986,Z7002,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3382,(R Z7169 u64 64),(R u65 Z128 65)⟩,⟨Z1022,Z4580,(R Z7722 u64 64),Z1022⟩,⟨(R Z1675 u80 80),Z5300,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R Z6246 u16 16) u80 80),(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩⟩,⟨⟨(R u78 Z291 78),Z3679,(R (R Z7316 u16 16) u80 80),(R u78 Z291 78)⟩,⟨Z1145,Z4807,Z1145,Z1145⟩,⟨Z1890,Z5444,Z1890,Z1890⟩,⟨Z2660,(R (R Z6771 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z440 65),Z4020,Z7412,(R u65 Z440 65)⟩,⟨(R Z1301 u90 90),Z4940,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2057,(R Z5569 u87 87),Z2057,Z2057⟩,⟨Z2843,Z6913,Z2843,Z2843⟩⟩,⟨⟨(R Z747 u16 16),Z4328,Z7574,(R Z747 u16 16)⟩,⟨Z1477,Z5037,Z1477,Z1477⟩,⟨(R u43 Z2223 43),Z5763,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u28 Z3067 28),(R Z7030 u64 64),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R Z7063 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z922,(R Z4404 u87 87),(R Z7617 u64 64),Z922⟩,⟨(R u26 Z1530 26),Z5217,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u43 Z2249 43),Z5798,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z180,Z3493,(R Z7201 u64 64),Z180⟩,⟨(R Z1090 u87 87),Z4664,(R Z7795 u64 64),(R Z1090 u87 87)⟩,⟨Z1775,(R Z5335 u87 87),Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z6470,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z341,Z3761,(R (R Z7340 u16 16) u80 80),Z341⟩,⟨Z1201,Z4853,Z1201,Z1201⟩,⟨Z1966,Z5476,Z1966,Z1966⟩,⟨(R u49 Z2688 49),Z6809,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z531 43),Z4092,Z7440,(R u43 Z531 43)⟩,⟨(R u28 (R u26 Z1323 26) 28),(R Z4967 u87 87),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨Z2082,Z5669,Z2082,Z2082⟩,⟨Z2873,Z6939,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3296 127),Z7107,(R u1 Z37 1)⟩,⟨(R Z985 u87 87),Z4504,Z7656,(R Z985 u87 87)⟩,⟨Z1580,Z5255,Z1580,Z1580⟩,⟨(R u45 Z2301 45),Z5839,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3543,Z7242,(R u1 Z206 1)⟩,⟨Z1107,Z4741,Z7843,Z1107⟩,⟨Z1841,Z5376,Z1841,Z1841⟩,⟨(R u113 Z2555 113),(R Z6670 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z366,Z3826,(R (R Z7368 u16 16) u80 80),Z366⟩,⟨Z1219,Z4876,Z1219,Z1219⟩,⟨(R Z1995 u110 110),(R Z5524 u87 87),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2763,Z6853,Z2763,Z2763⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4214,Z7469,(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1409 u92 92),Z4998,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2098,Z5702,Z2098,Z2098⟩,⟨Z2890,Z6969,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,Z7146,(R u65 Z71 65)⟩,⟨Z1002,Z4556,(R Z7681 u64 64),Z1002⟩,⟨Z1625,Z5279,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6094,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3635,(R (R Z7300 u16 16) u80 80),(R Z272 u14 14)⟩,⟨Z1130,Z4787,Z1130,Z1130⟩,⟨Z1876,Z5412,Z1876,Z1876⟩,⟨(R u113 Z2617 113),Z6742,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z398,Z3974,(R (R Z7389 u16 16) u80 80),Z398⟩,⟨(R Z1248 u87 87),(R Z4923 u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R Z2044 u111 111),(R Z5547 u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2797,Z6887,Z2797,Z2797⟩⟩,⟨⟨(R u109 Z664 109),Z4256,Z7507,(R u109 Z664 109)⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5018,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨Z2195,Z5740,Z2195,Z2195⟩,⟨(R u43 Z3009 43),Z7006,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z158,Z3393,(R (R Z7175 u16 16) u80 80),Z158⟩,⟨Z1031,Z4598,Z7769,Z1031⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5313 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6274 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z304,Z3684,(R (R Z7321 u16 16) u80 80),Z304⟩,⟨Z1152,(R Z4814 u87 87),Z1152,Z1152⟩,⟨(R u109 Z1918 109),Z5450,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2664,(R (R Z6777 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z455,Z4032,Z7418,Z455⟩,⟨Z1306,Z4944,Z1306,Z1306⟩,⟨Z2061,(R Z5577 u87 87),Z2061,Z2061⟩,⟨Z2850,(R (R Z6919 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4332,Z7579,(R (R Z772 u80 80) u111 111)⟩,⟨Z1493,Z5044,Z1493,Z1493⟩,⟨(R u107 Z2229 107),Z5769,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3089,Z7034,Z3089,Z3089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3246 127),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨(R Z933 u90 90),(R Z4412 u87 87),Z7623,(R Z933 u90 90)⟩,⟨(R u78 Z1553 78),(R Z5224 u87 87),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2269 107),Z5807,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z185,Z3500,Z7216,Z185⟩,⟨Z1095,Z4684,(R Z7811 u64 64),Z1095⟩,⟨Z1781,Z5353,Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z6486,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3765,(R (R Z7345 u16 16) u80 80),(R Z349 u87 87)⟩,⟨Z1205,Z4859,Z1205,Z1205⟩,⟨Z1973,Z5482,Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z6814,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4104,Z7453,(R u107 Z548 107)⟩,⟨(R u26 Z1327 26),(R Z4971 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2086,Z5675,Z2086,Z2086⟩,⟨Z2878,Z6943,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z3301 126),Z7114,(R u1 Z42 1)⟩,⟨Z990,Z4520,Z7667,Z990⟩,⟨Z1589,Z5262,Z1589,Z1589⟩,⟨(R u45 Z2309 45),Z5854,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3589,Z7263,(R u65 Z227 65)⟩,⟨Z1111,Z4745,Z7849,Z1111⟩,⟨Z1856,Z5382,Z1856,Z1856⟩,⟨Z2575,Z6714,Z2575,Z2575⟩⟩,⟨⟨(R Z377 u16 16),Z3830,(R (R (R Z7376 u16 16) u64 64) u80 80),(R Z377 u16 16)⟩,⟨Z1223,Z4880,Z1223,Z1223⟩,⟨Z2017,(R Z5532 u87 87),Z2017,Z2017⟩,⟨Z2770,(R Z6862 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4224,Z7475,(R (R Z616 u80 80) u92 92)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5004,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5711,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2934 113),Z6976,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3352,Z7156,(R u1 Z100 1)⟩,⟨(R u28 Z1006 28),Z4564,(R Z7686 u64 64),(R u28 Z1006 28)⟩,⟨(R u28 Z1636 28),Z5285,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R Z2457 u16 16),Z6146,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z277,Z3652,(R (R Z7304 u16 16) u80 80),Z277⟩,⟨Z1134,Z4795,Z1134,Z1134⟩,⟨Z1881,(R Z5422 u87 87),Z1881,Z1881⟩,⟨Z2647,(R (R Z6748 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R Z403 u80 80),Z3992,(R (R Z7393 u16 16) u80 80),(R Z403 u80 80)⟩,⟨(R Z1252 u87 87),Z4929,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2049,(R Z5554 u87 87),Z2049,Z2049⟩,⟨(R u127 Z2818 127),Z6898,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u78 Z714 78),Z4274,(R Z7560 u64 64),(R u78 Z714 78)⟩,⟨(R u28 Z1430 28),Z5024,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R Z2203 u110 110),Z5753,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u107 Z3033 107),Z7016,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z162,Z3399,(R (R Z7181 u16 16) u80 80),Z162⟩,⟨(R Z1039 u92 92),Z4608,Z7776,(R Z1039 u92 92)⟩,⟨Z1742,Z5318,Z1742,Z1742⟩,⟨(R u113 Z2509 113),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z310,Z3707,(R (R Z7326 u16 16) u80 80),Z310⟩,⟨Z1156,(R Z4820 u87 87),Z1156,Z1156⟩,⟨(R u109 Z1931 109),Z5459,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2671,Z6781,Z2671,Z2671⟩⟩,⟨⟨(R u26 Z475 26),Z4056,Z7423,(R u26 Z475 26)⟩,⟨(R u28 (R u26 Z1311 26) 28),Z4949,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2065,Z5654,Z2065,Z2065⟩,⟨Z2859,(R (R Z6925 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R Z776 u111 111),Z4358,Z7598,(R Z776 u111 111)⟩,⟨Z1503,Z5193,Z1503,Z1503⟩,⟨(R u107 Z2234 107),Z5775,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3101 u92 92),Z7042,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7075,(R u65 Z28 65)⟩,⟨Z957,Z4476,(R Z7632 u64 64),Z957⟩,⟨(R u126 (R u78 Z1561 78) 126),(R Z5229 u87 87),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u107 Z2273 107),Z5818,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z189,Z3519,(R Z7226 u64 64),Z189⟩,⟨Z1099,Z4700,Z7823,Z1099⟩,⟨Z1807,Z5359,Z1807,Z1807⟩,⟨(R u49 Z2530 49),Z6578,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z353,Z3800,(R (R Z7351 u16 16) u80 80),Z353⟩,⟨Z1211,Z4863,Z1211,Z1211⟩,⟨Z1981,Z5495,Z1981,Z1981⟩,⟨(R Z2731 u125 125),Z6824,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u107 Z557 107),Z4112,Z7457,(R u107 Z557 107)⟩,⟨Z1371,(R Z4975 u87 87),Z1371,Z1371⟩,⟨Z2090,Z5682,Z2090,Z2090⟩,⟨Z2882,Z6955,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 Z3305 126),Z7126,(R u65 Z63 65)⟩,⟨(R u28 Z994 28),Z4530,(R Z7672 u64 64),(R u28 Z994 28)⟩,⟨Z1604,Z5269,Z1604,Z1604⟩,⟨(R u109 Z2322 109),Z6034,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3602,Z7287,(R u65 Z237 65)⟩,⟨Z1115,Z4769,Z1115,Z1115⟩,⟨Z1863,Z5390,Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z6722,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z382,Z3859,(R (R Z7381 u16 16) u80 80),Z382⟩,⟨Z1239,Z4886,Z1239,Z1239⟩,⟨Z2022,(R Z5537 u87 87),Z2022,Z2022⟩,⟨(R u126 Z2774 126),(R Z6868 u64 64),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4234,Z7480,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u28 Z1418 28),Z5008,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5718,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2973 126),(R Z6981 u64 64),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,Z7161,(R u65 Z118 65)⟩,⟨Z1016,Z4572,Z7702,Z1016⟩,⟨Z1660,Z5293,Z1660,Z1660⟩,⟨Z2478,Z6198,Z2478,Z2478⟩⟩,⟨⟨(R u78 Z287 78),Z3671,(R (R Z7308 u16 16) u80 80),(R u78 Z287 78)⟩,⟨Z1139,Z4802,Z1139,Z1139⟩,⟨Z1886,(R Z5426 u87 87),Z1886,Z1886⟩,⟨Z2652,(R (R Z6765 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z414 1),Z4010,Z7399,(R u1 Z414 1)⟩,⟨Z1270,Z4933,Z1270,Z1270⟩,⟨Z2053,(R Z5560 u87 87),Z2053,Z2053⟩,⟨(R u127 Z2830 127),Z6904,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R Z4316 u87 87),Z7570,(R (R u78 Z722 78) u110 110)⟩,⟨Z1466,Z5031,Z1466,Z1466⟩,⟨(R u43 Z2214 43),Z5757,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7023,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨Z172,Z3462,(R (R Z7186 u16 16) u80 80),Z172⟩,⟨Z1045,Z4628,Z7782,Z1045⟩,⟨Z1756,Z5322,Z1756,Z1756⟩,⟨(R u113 Z2513 113),Z6330,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z323,Z3713,(R (R (R Z7331 u16 16) u64 64) u80 80),Z323⟩,⟨Z1161,Z4838,Z1161,Z1161⟩,⟨Z1949,Z5465,Z1949,Z1949⟩,⟨Z2675,Z6789,Z2675,Z2675⟩⟩,⟨⟨(R u78 Z496 78),(R Z4068 u87 87),Z7428,(R u78 Z496 78)⟩,⟨(R u26 Z1315 26),Z4956,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2069,Z5659,Z2069,Z2069⟩,⟨(R Z2865 u64 64),(R (R Z6929 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4380 u87 87),Z7602,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1515 u125 125),Z5199,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R (R u107 Z2241 107) u111 111),Z5783,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u45 Z3125 45),(R (R Z7053 u16 16) u80 80),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z7059 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u26 Z894 26),(R Z4398 u87 87),Z7613,(R u26 Z894 26)⟩,⟨(R u26 Z1520 26),Z5212,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2246 43),Z5793,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z177,Z3488,Z7193,Z177⟩,⟨Z1077,Z4652,Z7791,Z1077⟩,⟨Z1772,(R Z5330 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2518 113),Z6458,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z331,Z3758,(R (R Z7337 u16 16) u80 80),Z331⟩,⟨Z1167,Z4846,Z1167,Z1167⟩,⟨Z1962,Z5470,Z1962,Z1962⟩,⟨Z2681,Z6801,Z2681,Z2681⟩⟩,⟨⟨Z512,Z4084,(R Z7433 u64 64),Z512⟩,⟨(R u28 (R u26 Z1320 26) 28),Z4961,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨Z2079,Z5666,Z2079,Z2079⟩,⟨Z2870,Z6934,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 (R u126 Z3293 126) 127),Z7086,(R u65 Z34 65)⟩,⟨Z971,Z4498,Z7652,Z971⟩,⟨Z1575,Z5250,Z1575,Z1575⟩,⟨(R u107 Z2278 107),Z5828,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z194,Z3538,Z7236,Z194⟩,⟨Z1104,(R Z4737 u87 87),Z7834,Z1104⟩,⟨(R u107 Z1828 107),Z5373,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),Z6630,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z360,Z3818,(R (R Z7365 u16 16) u80 80),Z360⟩,⟨Z1216,Z4871,Z1216,Z1216⟩,⟨(R Z1991 u110 110),(R Z5521 u87 87),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2757,Z6850,Z2757,Z2757⟩⟩,⟨⟨(R u28 Z579 28),Z4206,Z7466,(R u28 Z579 28)⟩,⟨Z1404,Z4994,Z1404,Z1404⟩,⟨Z2095,Z5695,Z2095,Z2095⟩,⟨Z2887,Z6965,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3317,Z7142,(R u65 Z68 65)⟩,⟨Z999,Z4542,(R Z7677 u64 64),Z999⟩,⟨(R u127 Z1614 127),Z5274,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 Z2331 45),Z6066,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z268 u14 14),Z3620,(R (R Z7296 u16 16) u80 80),(R Z268 u14 14)⟩,⟨Z1126,Z4779,Z1126,Z1126⟩,⟨Z1873,Z5405,Z1873,Z1873⟩,⟨(R u113 Z2613 113),Z6733,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z391,Z3868,(R (R Z7386 u16 16) u80 80),Z391⟩,⟨Z1245,Z4895,Z1245,Z1245⟩,⟨Z2038,(R Z5544 u87 87),Z2038,Z2038⟩,⟨(R u126 Z2780 126),Z6884,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4242,(R Z7485 u64 64),(R u109 Z659 109)⟩,⟨(R u28 Z1423 28),Z5015,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨Z2176,Z5729,Z2176,Z2176⟩,⟨(R u126 Z2989 126),Z7003,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3385,(R Z7171 u64 64),(R u65 Z130 65)⟩,⟨Z1025,Z4592,(R Z7729 u64 64),Z1025⟩,⟨(R (R Z1677 u80 80) u92 92),Z5303,(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z6258 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u78 Z293 78),Z3680,(R (R Z7318 u16 16) u80 80),(R u78 Z293 78)⟩,⟨Z1146,Z4808,Z1146,Z1146⟩,⟨(R u45 Z1892 45),Z5446,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2661,(R (R Z6773 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z443 65),Z4024,Z7414,(R u65 Z443 65)⟩,⟨(R Z1302 u90 90),Z4941,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2058,(R Z5572 u87 87),Z2058,Z2058⟩,⟨Z2844,(R Z6916 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z748 u16 16),Z4329,Z7575,(R Z748 u16 16)⟩,⟨Z1487,Z5038,Z1487,Z1487⟩,⟨(R u43 Z2225 43),Z5764,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3073 u64 64),Z7031,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R Z3210 u110 110) 126),(R (R Z7064 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z930 u90 90),(R Z4406 u87 87),Z7618,(R Z930 u90 90)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5218,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u43 Z2250 43),Z5799,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z181,Z3495,Z7204,Z181⟩,⟨(R Z1091 u87 87),Z4676,(R Z7796 u64 64),(R Z1091 u87 87)⟩,⟨Z1778,(R Z5336 u87 87),Z1778,Z1778⟩,⟨Z2522,Z6474,Z2522,Z2522⟩⟩,⟨⟨Z344,Z3762,(R (R Z7341 u16 16) u80 80),Z344⟩,⟨Z1202,Z4854,Z1202,Z1202⟩,⟨Z1967,Z5477,Z1967,Z1967⟩,⟨(R u49 Z2694 49),Z6811,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z542 107),Z4096,Z7441,(R u107 Z542 107)⟩,⟨(R u26 Z1324 26),(R Z4968 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2083,Z5672,Z2083,Z2083⟩,⟨Z2875,Z6940,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3297 127),Z7109,(R u1 Z38 1)⟩,⟨Z986,Z4514,Z7658,Z986⟩,⟨Z1583,Z5258,Z1583,Z1583⟩,⟨(R u45 Z2305 45),Z5843,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3545,Z7246,(R u65 Z221 65)⟩,⟨Z1108,Z4742,(R Z7845 u64 64),Z1108⟩,⟨Z1849,Z5377,Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z6694,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z369,Z3827,(R (R (R Z7369 u16 16) u64 64) u80 80),Z369⟩,⟨Z1220,Z4877,Z1220,Z1220⟩,⟨Z1996,(R Z5526 u87 87),Z1996,Z1996⟩,⟨Z2764,(R Z6855 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R Z613 u80 80),Z4216,Z7470,(R Z613 u80 80)⟩,⟨(R Z1410 u92 92),Z4999,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2099,Z5708,Z2099,Z2099⟩,⟨Z2892,(R Z6970 u64 64),Z2892,Z2892⟩⟩⟩,⟨⟨⟨Z87,Z3328,(R Z7151 u64 64),Z87⟩,⟨(R u28 Z1003 28),Z4558,Z7682,(R u28 Z1003 28)⟩,⟨(R u28 Z1626 28),Z5280,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6106 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3639,(R (R Z7301 u16 16) u80 80),(R Z273 u14 14)⟩,⟨Z1131,Z4789,Z1131,Z1131⟩,⟨Z1877,(R Z5419 u87 87),Z1877,Z1877⟩,⟨Z2628,Z6745,Z2628,Z2628⟩⟩,⟨⟨(R Z400 u80 80),Z3976,(R (R Z7390 u16 16) u80 80),(R Z400 u80 80)⟩,⟨(R Z1249 u87 87),Z4926,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R Z2046 u111 111),(R Z5548 u87 87),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2808 u63 63),Z6889,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4258 u87 87),(R Z7511 u64 64),(R u78 Z702 78)⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5021,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨Z2197,Z5743,Z2197,Z2197⟩,⟨(R u43 Z3015 43),Z7007,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z159,Z3394,(R (R Z7176 u16 16) u80 80),Z159⟩,⟨Z1034,Z4600,Z7772,Z1034⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5315,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6278 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z307,Z3686,(R (R Z7323 u16 16) u80 80),Z307⟩,⟨Z1153,(R Z4816 u87 87),Z1153,Z1153⟩,⟨(R u109 Z1924 109),Z5451,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2665,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2665,Z2665⟩⟩,⟨⟨Z459,Z4036,Z7419,Z459⟩,⟨(R u28 (R u26 Z1308 26) 28),Z4946,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2062,(R Z5578 u87 87),Z2062,Z2062⟩,⟨Z2852,(R (R Z6920 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4348,Z7584,(R (R Z773 u80 80) u111 111)⟩,⟨Z1497,Z5047,Z1497,Z1497⟩,⟨(R u107 Z2230 107),Z5770,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3090,(R Z7035 u64 64),Z3090,Z3090⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3255 127),Z7068,(R u65 Z25 65)⟩,⟨(R Z934 u90 90),Z4470,Z7627,(R Z934 u90 90)⟩,⟨(R u126 (R u78 Z1555 78) 126),(R Z5225 u87 87),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u107 Z2270 107),Z5808,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z186,Z3501,Z7218,Z186⟩,⟨Z1096,Z4694,(R Z7814 u64 64),Z1096⟩,⟨Z1782,Z5354,Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R Z6490 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3793,(R (R Z7346 u16 16) u80 80),(R Z350 u87 87)⟩,⟨Z1208,Z4860,Z1208,Z1208⟩,⟨Z1975,Z5483,Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z6820,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4106,Z7454,(R u107 Z551 107)⟩,⟨Z1360,(R Z4972 u87 87),Z1360,Z1360⟩,⟨Z2087,Z5676,Z2087,Z2087⟩,⟨Z2879,Z6944,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 Z3302 126),(R Z7117 u64 64),(R u1 Z44 1)⟩,⟨(R u28 Z991 28),Z4522,Z7668,(R u28 Z991 28)⟩,⟨Z1599,Z5264,Z1599,Z1599⟩,⟨(R u45 Z2310 45),Z5857,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3591,(R Z7264 u64 64),(R u65 Z231 65)⟩,⟨Z1112,Z4746,(R Z7850 u64 64),Z1112⟩,⟨Z1858,Z5385,Z1858,Z1858⟩,⟨(R u49 Z2576 49),(R (R Z6715 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3831,(R (R Z7377 u16 16) u80 80),(R Z378 u16 16)⟩,⟨Z1225,Z4883,Z1225,Z1225⟩,⟨Z2018,(R Z5533 u87 87),Z2018,Z2018⟩,⟨(R u126 Z2771 126),Z6863,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4228,Z7476,(R (R Z617 u80 80) u92 92)⟩,⟨(R u28 (R u26 Z1415 26) 28),Z5005,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5712,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2942 u125 125),Z6978,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3353,(R Z7157 u64 64),(R u65 Z115 65)⟩,⟨(R u28 Z1007 28),Z4566,(R Z7687 u64 64),(R u28 Z1007 28)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5286,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6162,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u78 Z281 78),Z3653,(R (R Z7305 u16 16) u80 80),(R u78 Z281 78)⟩,⟨Z1135,Z4796,Z1135,Z1135⟩,⟨Z1882,(R Z5423 u87 87),Z1882,Z1882⟩,⟨Z2648,Z6758,Z2648,Z2648⟩⟩,⟨⟨(R Z404 u80 80),(R Z3996 u87 87),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z404 u80 80)⟩,⟨Z1253,Z4930,Z1253,Z1253⟩,⟨Z2050,(R Z5555 u87 87),Z2050,Z2050⟩,⟨Z2819,(R Z6900 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z4276,(R Z7565 u64 64),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R u28 Z1431 28),Z5025,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R Z2204 u110 110),Z5754,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u107 Z3035 107),Z7020,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z163,Z3401,(R (R Z7182 u16 16) u80 80),Z163⟩,⟨(R Z1040 u92 92),Z4612,Z7777,(R Z1040 u92 92)⟩,⟨Z1746,Z5319,Z1746,Z1746⟩,⟨(R u113 Z2510 113),Z6302,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z315,Z3708,(R (R Z7327 u16 16) u80 80),Z315⟩,⟨Z1158,(R Z4821 u87 87),Z1158,Z1158⟩,⟨(R u109 Z1936 109),Z5460,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2672,Z6784,Z2672,Z2672⟩⟩,⟨⟨(R u78 Z486 78),Z4062,Z7425,(R u78 Z486 78)⟩,⟨(R u26 Z1312 26),(R Z4952 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2066,Z5655,Z2066,Z2066⟩,⟨(R Z2861 u64 64),(R (R Z6926 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4360,Z7599,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1506,Z5196,Z1506,Z1506⟩,⟨(R u107 Z2238 107),Z5776,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3102 u92 92),Z7044,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 (R Z3262 u111 111) 127),Z7076,(R u65 Z29 65)⟩,⟨Z958,Z4478,Z7634,Z958⟩,⟨(R u126 (R u78 Z1565 78) 126),(R Z5232 u87 87),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u107 Z2274 107),Z5819,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z190,Z3521,Z7227,Z190⟩,⟨Z1100,Z4710,(R Z7826 u64 64),Z1100⟩,⟨(R u107 Z1815 107),Z5360,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),Z6586,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z354,Z3811,(R (R (R Z7352 u16 16) u64 64) u80 80),Z354⟩,⟨Z1212,Z4864,Z1212,Z1212⟩,⟨Z1982,Z5496,Z1982,Z1982⟩,⟨Z2734,Z6825,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z558 107),Z4192,Z7458,(R u107 Z558 107)⟩,⟨Z1397,(R Z4976 u87 87),Z1397,Z1397⟩,⟨Z2091,Z5683,Z2091,Z2091⟩,⟨Z2883,(R Z6958 u64 64),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 Z3306 126),Z7137,(R u65 Z64 65)⟩,⟨Z995,Z4532,Z7673,Z995⟩,⟨(R u127 Z1605 127),Z5270,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2324 109),(R (R Z6038 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,(R Z7289 u64 64),(R u65 Z239 65)⟩,⟨Z1121,(R Z4770 u87 87),Z1121,Z1121⟩,⟨Z1864,Z5392,Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z6724,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z383,Z3860,(R (R (R Z7382 u16 16) u64 64) u80 80),Z383⟩,⟨Z1240,Z4889,Z1240,Z1240⟩,⟨Z2025,(R Z5538 u87 87),Z2025,Z2025⟩,⟨(R u126 Z2775 126),Z6870,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4235,Z7481,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u28 Z1419 28),Z5009,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5720,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2978 126),Z6988,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3373,(R Z7162 u64 64),(R u65 Z125 65)⟩,⟨Z1018,Z4574,Z7703,Z1018⟩,⟨Z1666,Z5295,Z1666,Z1666⟩,⟨(R (R Z2482 u110 110) u111 111),Z6218,(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩⟩,⟨⟨(R u78 Z288 78),Z3672,(R (R Z7311 u16 16) u80 80),(R u78 Z288 78)⟩,⟨Z1140,Z4803,Z1140,Z1140⟩,⟨Z1887,(R Z5427 u87 87),Z1887,Z1887⟩,⟨Z2653,(R (R Z6766 u16 16) u80 80),Z2653,Z2653⟩⟩,⟨⟨Z429,Z4012,Z7406,Z429⟩,⟨Z1292,Z4934,Z1292,Z1292⟩,⟨Z2054,(R Z5563 u87 87),Z2054,Z2054⟩,⟨(R Z2836 u87 87),Z6905,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z4322,Z7571,(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨Z1467,Z5032,Z1467,Z1467⟩,⟨(R u43 Z2216 43),Z5758,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7025,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨Z173,Z3463,(R (R (R Z7187 u16 16) u64 64) u80 80),Z173⟩,⟨Z1063,Z4630,Z7783,Z1063⟩,⟨Z1768,Z5323,Z1768,Z1768⟩,⟨(R u113 Z2514 113),Z6334,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z324,Z3719,(R (R Z7332 u16 16) u80 80),Z324⟩,⟨Z1162,Z4839,Z1162,Z1162⟩,⟨Z1955,Z5466,Z1955,Z1955⟩,⟨Z2676,Z6790,Z2676,Z2676⟩⟩,⟨⟨(R u78 Z498 78),Z4076,Z7429,(R u78 Z498 78)⟩,⟨(R u26 Z1316 26),Z4957,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2072,Z5660,Z2072,Z2072⟩,⟨(R Z2866 u64 64),(R (R Z6930 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4382 u87 87),Z7603,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1516 u125 125),Z5203,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2242,Z5789,Z2242,Z2242⟩,⟨(R u126 Z3195 126),(R (R Z7054 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z7060 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z906,(R Z4400 u87 87),Z7614,Z906⟩,⟨Z1521,Z5213,Z1521,Z1521⟩,⟨(R u43 Z2247 43),Z5796,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z178,Z3489,Z7196,Z178⟩,⟨Z1078,Z4656,Z7792,Z1078⟩,⟨Z1773,(R Z5332 u87 87),Z1773,Z1773⟩,⟨(R u113 Z2519 113),Z6462,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z333,Z3759,(R (R Z7338 u16 16) u80 80),Z333⟩,⟨Z1169,Z4849,Z1169,Z1169⟩,⟨Z1964,Z5473,Z1964,Z1964⟩,⟨(R u49 Z2682 49),(R Z6805 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z519 43),Z4088,Z7435,(R u43 Z519 43)⟩,⟨(R u28 (R u26 Z1321 26) 28),Z4962,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨Z2080,Z5667,Z2080,Z2080⟩,⟨Z2871,Z6935,Z2871,Z2871⟩⟩⟩,⟨⟨⟨Z35,(R u127 (R u126 Z3294 126) 127),Z7098,Z35⟩,⟨(R Z983 u87 87),Z4500,Z7653,(R Z983 u87 87)⟩,⟨Z1577,Z5253,Z1577,Z1577⟩,⟨(R u45 Z2299 45),Z5829,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3540,(R Z7237 u64 64),(R u1 Z195 1)⟩,⟨Z1105,Z4739,(R Z7836 u64 64),Z1105⟩,⟨Z1833,Z5374,Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6638,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z363,Z3823,(R (R Z7366 u16 16) u80 80),Z363⟩,⟨Z1217,Z4872,Z1217,Z1217⟩,⟨(R Z1993 u110 110),(R Z5522 u87 87),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R Z2759 u62 62),Z6851,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z587 u16 16),Z4208,(R Z7467 u64 64),(R Z587 u16 16)⟩,⟨(R Z1407 u92 92),Z4996,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2096,Z5698,Z2096,Z2096⟩,⟨Z2888,Z6966,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3319,Z7143,(R u65 Z69 65)⟩,⟨(R u28 Z1000 28),Z4544,Z7678,(R u28 Z1000 28)⟩,⟨(R u127 Z1617 127),Z5277,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 Z2334 45),Z6082,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3632,(R (R Z7298 u16 16) u80 80),(R Z269 u14 14)⟩,⟨Z1127,Z4780,Z1127,Z1127⟩,⟨Z1874,Z5408,Z1874,Z1874⟩,⟨(R u113 Z2614 113),Z6736,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z392,Z3875,(R (R (R Z7387 u16 16) u64 64) u80 80),Z392⟩,⟨Z1246,Z4898,Z1246,Z1246⟩,⟨Z2041,(R Z5545 u87 87),Z2041,Z2041⟩,⟨Z2783,(R (R Z6885 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u109 Z660 109),Z4244,(R Z7488 u64 64),(R u109 Z660 109)⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5016,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨Z2177,Z5732,Z2177,Z2177⟩,⟨(R Z2996 u90 90),Z7004,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨Z139,Z3388,(R (R Z7173 u16 16) u80 80),Z139⟩,⟨Z1027,Z4594,(R Z7731 u64 64),Z1027⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5304,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z6266 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z296,Z3682,(R (R (R Z7319 u16 16) u64 64) u80 80),Z296⟩,⟨Z1147,Z4809,Z1147,Z1147⟩,⟨(R u45 Z1898 45),Z5448,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2662,(R (R Z6774 u16 16) u80 80),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z446 65),Z4026,Z7416,(R u65 Z446 65)⟩,⟨(R Z1304 u90 90),Z4942,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2059,(R Z5573 u87 87),Z2059,Z2059⟩,⟨Z2846,(R (R Z6917 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z749 u16 16),Z4330,Z7576,(R Z749 u16 16)⟩,⟨Z1488,Z5039,Z1488,Z1488⟩,⟨(R u107 Z2226 107),Z5765,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3079,Z7032,Z3079,Z3079⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3242 127),(R (R Z7065 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z931 u90 90),(R Z4408 u87 87),Z7619,(R Z931 u90 90)⟩,⟨(R u78 Z1548 78),Z5219,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2251 43),Z5803,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z182,Z3496,(R Z7214 u64 64),Z182⟩,⟨Z1093,Z4680,Z7798,Z1093⟩,⟨Z1779,(R Z5337 u87 87),Z1779,Z1779⟩,⟨(R u49 Z2523 49),Z6478,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3763,(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z347 u87 87)⟩,⟨Z1203,Z4855,Z1203,Z1203⟩,⟨Z1969,Z5478,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z6812,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4100,Z7442,(R u107 Z545 107)⟩,⟨(R u26 Z1325 26),(R Z4969 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2084,Z5673,Z2084,Z2084⟩,⟨Z2876,Z6941,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3298 127),Z7110,(R u1 Z39 1)⟩,⟨(R Z988 u87 87),Z4516,(R Z7659 u64 64),(R Z988 u87 87)⟩,⟨Z1584,Z5259,Z1584,Z1584⟩,⟨(R u45 Z2306 45),Z5844,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3546,(R Z7247 u64 64),(R u65 Z225 65)⟩,⟨Z1109,Z4743,(R Z7847 u64 64),Z1109⟩,⟨Z1850,Z5378,Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R Z6698 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z372,Z3828,(R (R Z7371 u16 16) u80 80),Z372⟩,⟨Z1221,Z4878,Z1221,Z1221⟩,⟨Z2006,(R Z5527 u87 87),Z2006,Z2006⟩,⟨(R u126 Z2768 126),Z6856,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4218,Z7471,(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1411 u92 92),Z5002,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2100,Z5709,Z2100,Z2100⟩,⟨(R u113 Z2921 113),Z6971,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3337,Z7152,(R u1 Z89 1)⟩,⟨(R u28 Z1004 28),Z4560,Z7683,(R u28 Z1004 28)⟩,⟨Z1627,Z5281,Z1627,Z1627⟩,⟨Z2435,Z6134,Z2435,Z2435⟩⟩,⟨⟨(R u78 Z275 78),Z3641,(R (R Z7302 u16 16) u80 80),(R u78 Z275 78)⟩,⟨Z1132,Z4791,Z1132,Z1132⟩,⟨Z1879,(R Z5420 u87 87),Z1879,Z1879⟩,⟨Z2645,Z6746,Z2645,Z2645⟩⟩,⟨⟨(R Z401 u80 80),Z3982,(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z401 u80 80)⟩,⟨(R Z1250 u87 87),Z4927,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R Z2047 u111 111),(R Z5551 u87 87),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2810,Z6892,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z703 78),(R Z4260 u87 87),Z7532,(R u78 Z703 78)⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5022,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨Z2201,Z5744,Z2201,Z2201⟩,⟨(R u107 Z3028 107),(R Z7008 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z160,Z3395,(R (R Z7177 u16 16) u80 80),Z160⟩,⟨(R Z1036 u92 92),Z4602,Z7774,(R Z1036 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5316,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6282 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3688,(R (R Z7324 u16 16) u80 80),Z308⟩,⟨Z1154,(R Z4817 u87 87),Z1154,Z1154⟩,⟨(R u109 Z1925 109),Z5454,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2669,Z6779,Z2669,Z2669⟩⟩,⟨⟨Z463,Z4038,Z7421,Z463⟩,⟨(R u28 (R u26 Z1309 26) 28),Z4947,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2063,(R Z5581 u87 87),Z2063,Z2063⟩,⟨Z2853,(R (R Z6923 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4350,Z7586,(R (R Z774 u80 80) u111 111)⟩,⟨Z1498,Z5048,Z1498,Z1498⟩,⟨(R u107 Z2232 107),Z5771,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3099,(R Z7036 u64 64),Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7073,(R u65 Z26 65)⟩,⟨Z936,Z4472,Z7628,Z936⟩,⟨(R u78 Z1559 78),(R Z5226 u87 87),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2271 107),Z5811,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z187,Z3506,Z7223,Z187⟩,⟨Z1097,Z4696,Z7819,Z1097⟩,⟨Z1784,Z5357,Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R Z6530 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3794,(R (R Z7347 u16 16) u80 80),(R Z351 u87 87)⟩,⟨Z1209,Z4861,Z1209,Z1209⟩,⟨Z1976,Z5485,Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z6822,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4108,Z7455,(R u107 Z554 107)⟩,⟨(R u28 Z1365 28),(R Z4973 u87 87),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2088,Z5677,Z2088,Z2088⟩,⟨Z2880,(R Z6945 u64 64),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 Z3303 126),Z7119,(R u1 Z45 1)⟩,⟨Z992,Z4524,Z7669,Z992⟩,⟨Z1601,Z5265,Z1601,Z1601⟩,⟨(R u45 Z2311 45),Z5863,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3593,(R Z7277 u64 64),(R u65 Z232 65)⟩,⟨Z1113,Z4747,(R Z7851 u64 64),Z1113⟩,⟨Z1859,Z5386,Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z6716,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3832,(R (R Z7378 u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1226,Z4884,Z1226,Z1226⟩,⟨Z2020,(R Z5534 u87 87),Z2020,Z2020⟩,⟨Z2772,Z6864,Z2772,Z2772⟩⟩,⟨⟨Z618,Z4232,(R Z7478 u64 64),Z618⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5006,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5713,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2946,Z6979,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3357,Z7158,(R u65 Z116 65)⟩,⟨Z1008,Z4568,Z7697,Z1008⟩,⟨Z1653,Z5288,Z1653,Z1653⟩,⟨(R (R Z2459 u16 16) u64 64),Z6186,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u78 Z282 78),Z3654,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u78 Z282 78)⟩,⟨Z1137,(R Z4799 u87 87),Z1137,Z1137⟩,⟨Z1884,(R Z5424 u87 87),Z1884,Z1884⟩,⟨Z2650,(R Z6763 u64 64),Z2650,Z2650⟩⟩,⟨⟨(R Z405 u80 80),Z4004,(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z405 u80 80)⟩,⟨Z1254,Z4931,Z1254,Z1254⟩,⟨Z2051,(R Z5556 u87 87),Z2051,Z2051⟩,⟨(R u127 Z2821 127),(R (R Z6901 u16 16) u80 80),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4284,Z7567,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u28 Z1432 28),Z5026,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R Z2206 u110 110),Z5755,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7021 u64 64),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨Z164,Z3434,(R (R Z7183 u16 16) u80 80),Z164⟩,⟨(R Z1041 u92 92),Z4624,Z7779,(R Z1041 u92 92)⟩,⟨Z1754,Z5320,Z1754,Z1754⟩,⟨(R u113 Z2511 113),Z6314,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z318,Z3710,(R (R Z7328 u16 16) u80 80),Z318⟩,⟨Z1159,(R Z4822 u87 87),Z1159,Z1159⟩,⟨Z1939,Z5461,Z1939,Z1939⟩,⟨Z2673,Z6786,Z2673,Z2673⟩⟩,⟨⟨Z489,Z4064,Z7426,Z489⟩,⟨(R u26 Z1313 26),Z4954,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2067,Z5657,Z2067,Z2067⟩,⟨Z2863,(R (R Z6927 u16 16) u80 80),Z2863,Z2863⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4376 u87 87),Z7600,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1509,Z5197,Z1509,Z1509⟩,⟨(R u107 Z2239 107),Z5779,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3103 u92 92),Z7047,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7077,(R u65 Z30 65)⟩,⟨Z959,Z4488,Z7637,Z959⟩,⟨Z1572,Z5247,Z1572,Z1572⟩,⟨(R u107 Z2275 107),Z5823,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z191,Z3524,Z7229,Z191⟩,⟨Z1101,Z4712,Z7827,Z1101⟩,⟨(R u107 Z1818 107),Z5363,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),Z6594,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z356,Z3813,(R (R Z7362 u16 16) u80 80),Z356⟩,⟨Z1213,Z4865,Z1213,Z1213⟩,⟨Z1985,Z5499,Z1985,Z1985⟩,⟨Z2750,Z6826,Z2750,Z2750⟩⟩,⟨⟨Z559,Z4194,Z7459,Z559⟩,⟨Z1398,Z4991,Z1398,Z1398⟩,⟨Z2092,Z5684,Z2092,Z2092⟩,⟨Z2884,Z6959,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3307,Z7138,(R u65 Z65 65)⟩,⟨Z996,Z4536,Z7674,Z996⟩,⟨(R u127 Z1608 127),Z5271,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 Z2326 109),Z6042,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z244,Z3614,(R (R Z7293 u16 16) u80 80),Z244⟩,⟨Z1122,Z4774,Z1122,Z1122⟩,⟨Z1866,Z5393,Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z6725,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z385,Z3861,(R (R Z7383 u16 16) u80 80),Z385⟩,⟨Z1241,Z4890,Z1241,Z1241⟩,⟨Z2026,(R Z5539 u87 87),Z2026,Z2026⟩,⟨Z2776,Z6874,Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4236,(R Z7482 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u28 Z1420 28),Z5012,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5721,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2983 126),(R Z6991 u64 64),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,Z7164,(R u65 Z126 65)⟩,⟨Z1019,Z4576,(R Z7704 u64 64),Z1019⟩,⟨(R (R Z1672 u80 80) u92 92),Z5298,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R Z6234 u16 16) u80 80),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z289,Z3675,(R (R Z7314 u16 16) u80 80),Z289⟩,⟨Z1142,Z4804,Z1142,Z1142⟩,⟨Z1888,(R Z5428 u87 87),Z1888,Z1888⟩,⟨Z2654,(R (R Z6767 u16 16) u80 80),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z434 65),Z4016,(R Z7410 u64 64),(R u65 Z434 65)⟩,⟨Z1293,Z4937,Z1293,Z1293⟩,⟨Z2055,(R Z5567 u87 87),Z2055,Z2055⟩,⟨Z2840,Z6908,Z2840,Z2840⟩⟩,⟨⟨Z724,Z4324,Z7572,Z724⟩,⟨Z1468,Z5033,Z1468,Z1468⟩,⟨(R u43 Z2219 43),Z5761,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u107 Z3045 107),(R Z7026 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z174,Z3464,Z7189,Z174⟩,⟨Z1064,Z4632,(R Z7786 u64 64),Z1064⟩,⟨Z1769,Z5324,Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R Z6346 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z325,Z3721,(R (R Z7334 u16 16) u80 80),Z325⟩,⟨Z1163,Z4840,Z1163,Z1163⟩,⟨Z1956,Z5467,Z1956,Z1956⟩,⟨Z2677,(R Z6792 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z500,Z4078,Z7430,Z500⟩,⟨(R u26 Z1317 26),Z4958,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2076,Z5663,Z2076,Z2076⟩,⟨Z2867,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4384 u87 87),(R Z7604 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1517 u125 125),(R Z5208 u87 87),(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u43 Z2243 43),Z5790,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3197 126),(R (R Z7055 u16 16) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36982 ok36982)
