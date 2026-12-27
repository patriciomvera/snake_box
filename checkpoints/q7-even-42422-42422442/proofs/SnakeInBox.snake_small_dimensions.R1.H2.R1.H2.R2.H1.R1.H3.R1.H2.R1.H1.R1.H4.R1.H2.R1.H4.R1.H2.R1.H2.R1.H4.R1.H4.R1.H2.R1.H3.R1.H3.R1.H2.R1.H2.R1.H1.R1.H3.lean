import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s39976 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980599027) (lf 9298276011418640646208) (lf 57349)) (node (lf 855771350710796430) (lf 878288798956634136) (lf 9445795896623801139220) (lf 855771350710796430)) (node (lf 1107989974220161174) (lf 819738698689249304) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777865) (lf 9150422816960100646942) (lf 1777865) (lf 1777865))) (node (node (lf 84122371432583) (lf 3285391) (lf 6124985639985762959368) (lf 84122371432583)) (node (lf 31338833174537) (lf 927833893154439208) (lf 9445804913718660546598) (lf 31338833174537)) (node (lf 35738356244511) (lf 7822230218754297856024) (lf 35738356244511) (lf 35738356244511)) (node (lf 8929278100447367282850) (lf 9371810772940340330536) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113810124972175) (lf 3408183) (lf 6272631652368769122316) (lf 113810124972175)) (node (lf 15906218125) (lf 17046986878) (lf 1062977062656868408) (lf 15906218125)) (node (lf 11953940565910645915652) (lf 1134999473395925020) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 7600878309163263246382) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235077) (lf 3285391) (lf 792711603501269006) (lf 117108257235077)) (node (lf 7084346957107568115856) (lf 7084324422609508073488) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1071971074416656582) (lf 16912449564) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 66528305913909) (lf 139650057355316) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1597579) (lf 141304224719085) (lf 138555109113976) (lf 1597579)) (node (lf 1351843) (lf 1116999920173121560) (lf 6567833613938326896676) (lf 1351843)) (node (lf 66524816023605) (lf 7084261376612771282968) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608356753915930) (lf 138549069316126) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379454313395251101828) (lf 3244303) (lf 7231871349203642138632) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 1144009973803499566) (lf 8560090987698906873904) (lf 97318121824393)) (node (lf 69823216672799) (lf 7822257240352062128152) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906676933) (lf 9372080988917983051816) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140973577) (lf 3440961) (lf 6567806579146423091212) (lf 1140973577)) (node (lf 91277957943850287122137102) (lf 6862873421732043227152) (lf 9445804926912800079934) (lf 91277957943850287122137102)) (node (lf 1646665) (lf 11677319196) (lf 1646665) (lf 1646665)) (node (lf 8523735119) (lf 9150449847353957941294) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671562903) (lf 3539321) (lf 6272631656766815633428) (lf 10671562903)) (node (lf 102816619585683) (lf 6862999522521609830416) (lf 102816619585683) (lf 102816619585683)) (node (lf 942163) (lf 92369580261406) (lf 942163) (lf 942163)) (node (lf 9298262528114529304756) (lf 109963377180726) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10000343173) (lf 140204578824383) (lf 950352990869733412) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 286748) (lf 1153011673150717988) (lf 6641602578041397330052)) (node (lf 11585104751532957909018) (lf 7822176175558769311768) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810645) (lf 95668786282536) (lf 1810645) (lf 1810645))) (node (node (lf 11476787339) (lf 3490079) (lf 9445525674049088651272) (lf 11476787339)) (node (lf 58827831894059) (lf 1144021519950659638) (lf 8707800048277673082928) (lf 58827831894059)) (node (lf 105015911243935) (lf 138548666662936) (lf 105015911243935) (lf 105015911243935)) (node (lf 15503777959) (lf 7600896322462261133356) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559503) (lf 3244363) (lf 855760899175546892) (lf 114910844559503)) (node (lf 131403384938639) (lf 900799095143366672) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147913) (lf 837769590141796380) (lf 128106595147913) (lf 128106595147913)) (node (lf 8657952873) (lf 9298113871936450363438) (lf 8657952873) (lf 8657952873))) (node (node (lf 5973155865) (lf 3539327) (lf 6494019607249497178132) (lf 5973155865)) (node (lf 64325255864341) (lf 7084387473004291375120) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 9371720695450234617886) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 7600923351756606799930) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10134560903) (lf 8658034753) (lf 127550328823864) (lf 10134560903)) (node (lf 127005875314855) (lf 864777994168983582) (lf 8560081975002093977638) (lf 127005875314855)) (node (lf 12550840493) (lf 6641611576436974796824) (lf 12550840493) (lf 12550840493)) (node (lf 843843) (lf 100066832859176) (lf 843843) (lf 843843))) (node (node (lf 94567463469188) (lf 3309867) (lf 6493893502061884063756) (lf 94567463469188)) (node (lf 59926403964941) (lf 1116998271643877440) (lf 8781505960878864318514) (lf 59926403964941)) (node (lf 4362543153) (lf 900806791724777500) (lf 4362543153) (lf 4362543153)) (node (lf 1049465172316979368) (lf 9150539918246993887276) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7748434236364146507923) (lf 3539287) (lf 666610813934665742) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 9150296708473952649232) (lf 4362477613) (lf 4362477613)) (node (lf 13893197963) (lf 900825483422728220) (lf 13893197963) (lf 13893197963)) (node (lf 13577380159482652917808) (lf 9297996781644673400884) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 12550660251) (lf 864780748316999696) (lf 9445534687845413175316) (lf 12550660251)) (node (lf 134702322458773) (lf 9371846788543219826704) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 9150395795362336374814) (lf 1728663) (lf 1728663)) (node (lf 136905641238745) (lf 109964048269376) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 155659) (lf 17114816699) (lf 116561655005256) (lf 155659)) (node (lf 2080579601) (lf 819744752580083736) (lf 6494001601647080685604) (lf 2080579601)) (node (lf 35737953558581) (lf 10200776728) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564270233) (lf 105563719991326) (lf 14564270233) (lf 14564270233))) (node (node (lf 84122371432581) (lf 3514795) (lf 8707529810309797806088) (lf 84122371432581)) (node (lf 26940786647049) (lf 1116987276527599660) (lf 8707655929791062081578) (lf 26940786647049)) (node (lf 69823350956087) (lf 7084369463003828371480) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047258149) (lf 9371846801737359360040) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 3178809) (lf 7010501415318493364236) (lf 96217938911367)) (node (lf 34637904994347) (lf 1135043458626453624) (lf 1071986461069115448) (lf 34637904994347)) (node (lf 954873085387358340) (lf 819749693805658140) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8389501029) (lf 9371765740242601426990) (lf 8389501029) (lf 8389501029))) (node (node (lf 954846693886673028) (lf 3457393) (lf 9445525677347623534606) (lf 954846693886673028)) (node (lf 864788446912512144) (lf 9297933711458680799248) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1071970524325265550) (lf 1144027563506122780) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 112434528969722038816768052) (lf 9372080995515052818484) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1089541) (lf 16980549869) (lf 9372062995410194464846) (lf 1089541)) (node (lf 1351717) (lf 107212987154460) (lf 8707655926492527198244) (lf 1351717)) (node (lf 35737953443865) (lf 7822131139562495524888) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810587) (lf 9298113863140357341214) (lf 1810587) (lf 1810587))) (node (node (lf 1138699) (lf 3375385) (lf 6494019600652427411464) (lf 1138699)) (node (lf 128104984289445) (lf 864790095440904244) (lf 882802288551723056) (lf 128104984289445)) (node (lf 106115691405487) (lf 7379562404179991855128) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369543845) (lf 6862999537914772619308) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175837705) (lf 3178821) (lf 8781415867995595816972) (lf 26939175837705)) (node (lf 97318524477583) (lf 7600743184681767469072) (lf 9445795942803289505896) (lf 97318524477583)) (node (lf 57729796874309) (lf 1135002771930857500) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438094895) (lf 7822320302841473335342) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282159251) (lf 3391869) (lf 7010501419716539875348) (lf 12282159251)) (node (lf 8929043885775664726162) (lf 7600869285471334072336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728659) (lf 9297915704756752678942) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 113261912113206) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 11074117765) (lf 1153061708850118846) (lf 116009885696042) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 113262784528412) (lf 9445588739837034741796) (lf 8412526040113556504708)) (node (lf 12819325107) (lf 6420241640352802766872) (lf 12819325107) (lf 12819325107)) (node (lf 1040479) (lf 9297942731852075089960) (lf 1040479) (lf 1040479))) (node (node (lf 7453250302387237781643) (lf 3195173) (lf 1062924286098341896) (lf 7453250302387237781643)) (node (lf 96218878664843) (lf 13087752250) (lf 9445777897618454413360) (lf 96218878664843)) (node (lf 140200551833775) (lf 9150539907251877609496) (lf 140200551833775) (lf 140200551833775)) (node (lf 8121032805) (lf 105564659515436) (lf 8121032805) (lf 8121032805))) (node (node (lf 114910844559497) (lf 3457359) (lf 1152998479011184652) (lf 114910844559497)) (node (lf 8781442908838841073806) (lf 1134986279256293392) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668971721) (lf 954863182198259740) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449747505) (lf 9372080992216517935150) (lf 7449747505) (lf 7449747505))) (node (node (lf 84122707067016) (lf 107212047613968) (lf 9445498659048394145812) (lf 84122707067016)) (node (lf 11363716797751741530132) (lf 9150422809263519252496) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 974937) (lf 7084333437505344225310) (lf 974937) (lf 974937)) (node (lf 70926621122617) (lf 109963645616186) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 13355835527) (lf 17249067257) (lf 1062977069569114216) (lf 13355835527)) (node (lf 8486322024707362447522) (lf 13087522846) (lf 801731996895559718) (lf 8486322024707362447522)) (node (lf 16980123829) (lf 95667712540696) (lf 16980123829) (lf 16980123829)) (node (lf 1990885) (lf 9371765736944066543656) (lf 1990885) (lf 1990885))) (node (node (lf 43432789811215) (lf 3457327) (lf 8559928838321111941132) (lf 43432789811215)) (node (lf 59926403915789) (lf 1144019869408149568) (lf 8781713126461723738162) (lf 59926403915789)) (node (lf 141300197744817) (lf 1116979577059786780) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315742795) (lf 6862999539014284247086) (lf 7315742795) (lf 7315742795))) (node (node (lf 46731190542357) (lf 3318163) (lf 6493992582353198022670) (lf 46731190542357)) (node (lf 4362477585) (lf 6641584550441164013584) (lf 4362477585) (lf 4362477585)) (node (lf 61028331806735) (lf 1116998268757737500) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577896691) (lf 7600923348458071916596) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329101) (lf 10939924496) (lf 1071938082557067284) (lf 1946329101)) (node (lf 31339772796967) (lf 138548129792016) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108004269683425430) (lf 7084369466302363254814) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1121531563521933528) (lf 9371846814931498893376) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1204357) (lf 114852675792889672658419804) (lf 9372081006510169096264) (lf 1204357)) (node (lf 4362313753) (lf 900827138058944536) (lf 8781397866791225835556) (lf 4362313753)) (node (lf 35737953558569) (lf 1134990677302804504) (lf 35737953558569) (lf 35737953558569)) (node (lf 761931) (lf 9298023791147809767454) (lf 761931) (lf 761931))) (node (node (lf 110511187370117) (lf 3293449) (lf 6493992579054663139336) (lf 110511187370117)) (node (lf 57727112224777) (lf 819750800632234030) (lf 1044928579018096682) (lf 57727112224777)) (node (lf 34638576148527) (lf 7822239225953552613400) (lf 34638576148527) (lf 34638576148527)) (node (lf 7852564549) (lf 138549740404776) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600842263877932630150) (lf 3391803) (lf 6567788564747913576460) (lf 7600842263877932630150)) (node (lf 61026184060967) (lf 1144052856904466556) (lf 1153052355081388088) (lf 61026184060967)) (node (lf 1630279) (lf 1116987273641295900) (lf 1630279) (lf 1630279)) (node (lf 1135037413930598572) (lf 7600896323561772761134) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 954862087250813060) (lf 3277173) (lf 1044913185855307790) (lf 954862087250813060)) (node (lf 63225610018867) (lf 6862972500923845558288) (lf 63225610018867) (lf 63225610018867)) (node (lf 5436465169) (lf 1144050653250650140) (lf 5436465169) (lf 5436465169)) (node (lf 136905641205973) (lf 9297996782744185028662) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4630585349) (lf 115457138711704186634616894) (lf 950352988990685192) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 107214463729692) (lf 8707664933691781955620) (lf 88255274414894044227608610)) (node (lf 94298575369917379513745432) (lf 6420223625954293252120) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056395) (lf 6420241649148895789096) (lf 2056395) (lf 2056395))) (node (node (lf 5033271307) (lf 3391773) (lf 6567833598545164107784) (lf 5033271307)) (node (lf 1044931881915957412) (lf 878307492667850806) (lf 1071953475719856176) (lf 1044931881915957412)) (node (lf 106115691372703) (lf 9150449835259330035736) (lf 106115691372703) (lf 106115691372703)) (node (lf 6912794663) (lf 9150395803058917769260) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398537) (lf 3293509) (lf 8560081960708442816524) (lf 44533509398537)) (node (lf 131403519221903) (lf 711647907975233552) (lf 9003083094431732973676) (lf 131403519221903)) (node (lf 99135754527527676485877828) (lf 864790088797028380) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1144045712696983758) (lf 113261375242286) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 6715326495144419672198) (lf 3506557) (lf 9445471637450629873684) (lf 6715326495144419672198)) (node (lf 31339638579237) (lf 6863008529720864587792) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 6862963501421172195358) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130803) (lf 139650191573046) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 13221798021) (lf 8658083965) (lf 1044951123436044330) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 136352529055772) (lf 9003074047650059616292) (lf 88858040197222780681601030)) (node (lf 12550758555) (lf 7084324427007554584600) (lf 12550758555) (lf 12550758555)) (node (lf 140752254075088) (lf 7379508369780556333096) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 9887652990688889487364) (lf 3326245) (lf 9445588724443871952904) (lf 9887652990688889487364)) (node (lf 8633913990596238000266) (lf 1135014320964337722) (lf 9003083061446384140336) (lf 8633913990596238000266)) (node (lf 9371810785588751548590) (lf 9372062965723380514840) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 66527500509225) (lf 9150485875051465343020) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 936845489248256136) (lf 3424597) (lf 8781713105571002810380) (lf 936845489248256136)) (node (lf 26941189365777) (lf 6420178585559972954128) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560226109437932765320) (lf 864793387331960860) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8657936433) (lf 7600878312461798129716) (lf 8657936433) (lf 8657936433))) (node (node (lf 118757524684936) (lf 783715955024183312) (lf 8560081965106489327636) (lf 118757524684936)) (node (lf 12148170901) (lf 105562780467216) (lf 12148170901) (lf 12148170901)) (node (lf 974871) (lf 9297942726354516951070) (lf 974871) (lf 974871)) (node (lf 113643749955258445950943288) (lf 136351925076026) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1122313) (lf 141304224751809) (lf 1153051255569743955) (lf 1122313)) (node (lf 1384489) (lf 1135014319085289502) (lf 1062940778772758566) (lf 1384489)) (node (lf 1135012671697354924) (lf 9297942723055982067736) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 1990887) (lf 9150422822457658785832) (lf 1990887) (lf 1990887))) (node (node (lf 81604190059559036492267526) (lf 3260721) (lf 6124985642184786214924) (lf 81604190059559036492267526)) (node (lf 11611234445) (lf 1135017070347386952) (lf 1062953972912341048) (lf 11611234445)) (node (lf 614467) (lf 810740295393411100) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 7600869301964008489006) (lf 16040960235) (lf 16040960235))) (node (node (lf 83417800140907063963435012) (lf 3228003) (lf 8560027918612425900046) (lf 83417800140907063963435012)) (node (lf 97318524526737) (lf 7379454313390888255504) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644900102929432590) (lf 927851479636181020) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 9371810779537410097204) (lf 16846315699) (lf 16846315699))) (node (node (lf 4228112399) (lf 1134986279256350736) (lf 8781505944386189901844) (lf 4228112399)) (node (lf 93696104730989123407855654) (lf 9298275985030361579536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385241) (lf 9150404802561591132190) (lf 5973385241) (lf 5973385241)) (node (lf 8523849851) (lf 138551351017536) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1204359) (lf 14020088513050675347548) (lf 139651802185806) (lf 1204359)) (node (lf 303139) (lf 13087473688) (lf 765702100364902436) (lf 303139)) (node (lf 66524279136297) (lf 6420178589958019465240) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007699) (lf 9298059819944828796958) (lf 1007699) (lf 1007699))) (node (node (lf 110512261177481) (lf 3244301) (lf 6494001586253917896712) (lf 110512261177481)) (node (lf 57728185999369) (lf 13087653934) (lf 9445777894319919530026) (lf 57728185999369)) (node (lf 69823216705583) (lf 7084387477402337886232) (lf 69823216705583) (lf 69823216705583)) (node (lf 16443580645) (lf 9298113868637915480104) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187857) (lf 3277119) (lf 8707610877302113878028) (lf 1187857)) (node (lf 34637770743847) (lf 6346364587667236257808) (lf 9003056047545201262654) (lf 34637770743847)) (node (lf 13893181639) (lf 819750793317302300) (lf 13893181639) (lf 13893181639)) (node (lf 138554371768492) (lf 9371783754641110941742) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 3691175955) (lf 3424633) (lf 8781713106670514438158) (lf 3691175955)) (node (lf 92487031301390908245950482) (lf 9150368766067990708240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027399313) (lf 6715371534432717832222) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618513108) (lf 7600923349557583544374) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 2483200005) (lf 141304358985967) (lf 1062965519932293132) (lf 2483200005)) (node (lf 99517413531813) (lf 107214866432028) (lf 1044925280483213348) (lf 99517413531813)) (node (lf 1531963) (lf 7084306412609045069848) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 6715398561528040243240) (lf 1810525) (lf 1810525))) (node (node (lf 10403029131) (lf 3522845) (lf 8560081958509419560968) (lf 10403029131)) (node (lf 1044931881915941000) (lf 954870335600754742) (lf 8707718983484380266544) (lf 1044931881915941000)) (node (lf 140200686117023) (lf 9371846792941266337816) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638257831) (lf 100067101294636) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316511015053) (lf 3424585) (lf 9445525676248111906828) (lf 97316511015053)) (node (lf 105015105904783) (lf 810727101253779472) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912455614661) (lf 954862082686615580) (lf 114912455614661) (lf 114912455614661)) (node (lf 1144045712428351662) (lf 139649654702126) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1677893641) (lf 3408255) (lf 8560036929110215540756) (lf 1677893641)) (node (lf 64324987412517) (lf 7600878292670588829712) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 7600833264370896437278) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 9372062982216054931510) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617319431) (lf 8658083905) (lf 1153037514493132842) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 139651063988252) (lf 6567833615037838524454) (lf 88859811120685952352403462)) (node (lf 9224227823600260169882) (lf 7822194189957278826520) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17181638864) (lf 9297969753449839362088) (lf 17181638864) (lf 17181638864))) (node (node (lf 774698310208405636) (lf 3260711) (lf 9445804897225986129928) (lf 774698310208405636)) (node (lf 26941055131661) (lf 12885450816) (lf 1062947375842525234) (lf 26941055131661)) (node (lf 9371806279240076607646) (lf 810734797835190300) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 136904835899561) (lf 138550008840236) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3422773267) (lf 3408215) (lf 6051198666989325418510) (lf 3422773267)) (node (lf 4362477615) (lf 7084261372214724771856) (lf 4362477615) (lf 4362477615)) (node (lf 1663051) (lf 954865381221548060) (lf 1663051) (lf 1663051)) (node (lf 7047094321) (lf 9371765743541136310324) (lf 7047094321) (lf 7047094321))) (node (node (lf 3959660571) (lf 819744752043212816) (lf 9445525680646158417940) (lf 3959660571)) (node (lf 134702322573461) (lf 9371810759746200797200) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023641) (lf 7084360459103108497438) (lf 2023641) (lf 2023641)) (node (lf 113643749955257345633878072) (lf 9371873833230728282170) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 79791760605864921497911300) (lf 3162371) (lf 630578718380752904) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 819747502097350696) (lf 9445588740936546369574) (lf 57727112241189)) (node (lf 138551351476396) (lf 7084360455804573614104) (lf 138551351476396) (lf 138551351476396)) (node (lf 1925315) (lf 105564391079976) (lf 1925315) (lf 1925315))) (node (node (lf 87420906365063) (lf 3424565) (lf 8707529812508821061644) (lf 87420906365063)) (node (lf 15906250925) (lf 14228676692) (lf 1153029265336860728) (lf 15906250925)) (node (lf 1613893) (lf 11274616860) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 9371756733043346669614) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190675) (lf 3211625) (lf 8707610878401625505806) (lf 99516071190675)) (node (lf 106114751766697) (lf 6420241635954756255760) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405666967695) (lf 1144024264971190300) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727329415253) (lf 113261777895476) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 87421510402190) (lf 1144003925214478352) (lf 9003056024455457079316) (lf 87421510402190)) (node (lf 105015642742935) (lf 756688302966538264) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777877) (lf 7379535385880762466334) (lf 1777877) (lf 1777877)) (node (lf 8523833403) (lf 9371873836529263165504) (lf 8523833403) (lf 8523833403)))))) (node (node (node (node (node (lf 155653) (lf 16980599019) (lf 9372062987713613070400) (lf 155653)) (node (lf 2080612377) (lf 783715955561054232) (lf 9003083046053221351444) (lf 2080612377)) (node (lf 1107986125593821334) (lf 837753097467166744) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2040025) (lf 9297996769550045495326) (lf 2040025) (lf 2040025))) (node (node (lf 92918464454791) (lf 3293443) (lf 6272559592575707807752) (lf 92918464454791)) (node (lf 57728185999399) (lf 864785697394393132) (lf 792726996664057898) (lf 57728185999399)) (node (lf 69823350956091) (lf 9150395792063801491480) (lf 69823350956091) (lf 69823350956091)) (node (lf 7315726437) (lf 109962437656616) (lf 7315726437) (lf 7315726437))) (node (node (lf 113811198713999) (lf 3424567) (lf 6493992581253686394892) (lf 113811198713999)) (node (lf 8707655931444491223180) (lf 17047249022) (lf 1071984262045827128) (lf 8707655931444491223180)) (node (lf 125908377215173) (lf 1144006672784883740) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224444023324234301610) (lf 7822239238048180518958) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136316053) (lf 3375473) (lf 7010555459613533536270) (lf 117110136316053)) (node (lf 864788446912544936) (lf 94567664025616) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 936862535504150670) (lf 17046683676) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727329300565) (lf 9150512901047276126260) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1335443) (lf 17249050869) (lf 139654620758136) (lf 1335443)) (node (lf 1368227) (lf 1135014318682636312) (lf 792723698129174564) (lf 1368227)) (node (lf 31339638497305) (lf 7379409281792660979736) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810643) (lf 139648580960286) (lf 1810643) (lf 1810643))) (node (node (lf 7379454317793297612932) (lf 3260687) (lf 8560036922513145774088) (lf 7379454317793297612932)) (node (lf 128104984289447) (lf 1144021519413788718) (lf 8707664940288851722288) (lf 128104984289447)) (node (lf 69823216607263) (lf 9150422813661565763608) (lf 69823216607263) (lf 69823216607263)) (node (lf 15906676901) (lf 7084333445201925619756) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854089) (lf 3473729) (lf 765688906225369100) (lf 26939175854089)) (node (lf 97318524510351) (lf 7084234350616960499728) (lf 9445831948510564352062) (lf 97318524510351)) (node (lf 57729259987013) (lf 927837185984806940) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523735087) (lf 9298023799943902789678) (lf 8523735087) (lf 8523735087))) (node (node (lf 10268893319) (lf 3187075) (lf 6493992585651732906004) (lf 10268893319)) (node (lf 133603213631667) (lf 7084360451406527102992) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 7600815249972386922526) (lf 1745107) (lf 1745107)) (node (lf 9298276040562678857908) (lf 9150485880549023481910) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 11074084997) (lf 1153061709118619886) (lf 950352991003951142) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 1335324) (lf 8707718976887310499876) (lf 8412526040113757855906)) (node (lf 11585104751532957843482) (lf 9150341748868272947224) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2072797) (lf 7600842277067709333544) (lf 2072797) (lf 2072797))) (node (node (lf 13624270987) (lf 3522847) (lf 855758700152291336) (lf 13624270987)) (node (lf 90068884532267570048622626) (lf 864793393975787578) (lf 9002947953457562779696) (lf 90068884532267570048622626)) (node (lf 140200551866543) (lf 139648178307096) (lf 140200551866543) (lf 140200551866543)) (node (lf 1908841) (lf 9150422824656682041388) (lf 1908841) (lf 1908841))) (node (node (lf 97316510998665) (lf 3293515) (lf 1062926485121597452) (lf 97316510998665)) (node (lf 131404458745999) (lf 9663905808) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107132035269) (lf 864791188308672540) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944145) (lf 9371900848231422787630) (lf 7449944145) (lf 7449944145))) (node (node (lf 84628054252196339615170568) (lf 734170311808974864) (lf 765693304271880212) (lf 84628054252196339615170568)) (node (lf 64324987297813) (lf 7379535378184181071888) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 6641611579735509680158) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372063017957968363702) (lf 7822284280641524072506) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11208302727) (lf 141304359002361) (lf 129756532932664) (lf 11208302727)) (node (lf 100617059360903) (lf 864777994370547742) (lf 8707655927592038826022) (lf 100617059360903)) (node (lf 16980074677) (lf 6715398552731947221016) (lf 16980074677) (lf 16980074677)) (node (lf 106994141370981130044981282) (lf 7822239234749645635624) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 94567664820356) (lf 3326251) (lf 6567680478356856487948) (lf 94567664820356)) (node (lf 26941055082509) (lf 1116999922857476160) (lf 9002866889763781591090) (lf 26941055082509)) (node (lf 11806492703664705568816) (lf 10603446300) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9150634525732254580904) (lf 9372062976718496792620) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1220629) (lf 3359067) (lf 8559955861018387841038) (lf 1220629)) (node (lf 3288702993) (lf 9297870661063897497616) (lf 3288702993) (lf 3288702993)) (node (lf 1053955576127045770) (lf 12885426204) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380158383141290032) (lf 9371783757939645825076) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 12550627475) (lf 878307490117713936) (lf 855765297222058004) (lf 12550627475)) (node (lf 1098977826827436180) (lf 113259361976336) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023623) (lf 9297969747952281223198) (lf 2023623) (lf 2023623)) (node (lf 9445854497302812360920) (lf 7600959383852160712768) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9372081034555501134010) (lf 136352864600136) (lf 77978150488493595035746308)) (node (lf 4362330137) (lf 878301993096364056) (lf 747687701855387684) (lf 4362330137)) (node (lf 31339772813353) (lf 927825091356753944) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711884953) (lf 7600923336363444011038) (lf 16711884953) (lf 16711884953))) (node (node (lf 92918464454789) (lf 3547567) (lf 9002677715489687502856) (lf 92918464454789)) (node (lf 57727649128485) (lf 1116999921515298860) (lf 801734195918815274) (lf 57727649128485)) (node (lf 35738356146207) (lf 7379517368183718068248) (lf 35738356146207) (lf 35738356146207)) (node (lf 7852630117) (lf 113260972589096) (lf 7852630117) (lf 7852630117))) (node (node (lf 113810124955783) (lf 3211577) (lf 8707601870102859120652) (lf 113810124955783)) (node (lf 26941189349391) (lf 1144050655733727352) (lf 1099008059235991608) (lf 26941189349391)) (node (lf 1026930679425286276) (lf 837764092583575580) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389500973) (lf 7084387489496965791790) (lf 8389500973) (lf 8389500973))) (node (node (lf 954862087250813074) (lf 3482023) (lf 801718802756026382) (lf 954862087250813074)) (node (lf 864788446778294416) (lf 9371720687753653223440) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1712209) (lf 1117009263874179100) (lf 1712209) (lf 1712209)) (node (lf 136905641320629) (lf 7084387493895012302902) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 872488965) (lf 9445872513900345131228) (lf 9372081009808703979598) (lf 872488965)) (node (lf 29140078370853) (lf 94568939094044) (lf 8781442902787499622436) (lf 29140078370853)) (node (lf 66524816023593) (lf 9150296712871999160344) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728715) (lf 9298275992726942973982) (lf 1728715) (lf 1728715))) (node (node (lf 1006739467) (lf 3490073) (lf 765686707202113544) (lf 1006739467)) (node (lf 128104447385737) (lf 954870335466537012) (lf 936845484885475376) (lf 128104447385737)) (node (lf 106115691405471) (lf 105563317338136) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047274535) (lf 7084360466799689891884) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288473613) (lf 3195205) (lf 6567833600744187363340) (lf 3288473613)) (node (lf 131403519221927) (lf 9150269686876188377104) (lf 9003083092232709718120) (lf 131403519221927)) (node (lf 44535120437257) (lf 1144009971319816220) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485263) (lf 9150485876150976970798) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671546503) (lf 3416479) (lf 8707601874500905631764) (lf 10671546503)) (node (lf 8929061900174174208146) (lf 9150395787665754980368) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1744981) (lf 9371702681051725103134) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 116560447045686) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13221601413) (lf 1148555360443678910) (lf 950363986388828202) (lf 13221601413)) (node (lf 1368103) (lf 116559171977244) (lf 8707908128071660404772) (lf 1368103)) (node (lf 12819325099) (lf 6641602569237720039448) (lf 12819325099) (lf 12819325099)) (node (lf 778271) (lf 9371729708147047514152) (lf 778271) (lf 778271))) (node (node (lf 1155085) (lf 3227941) (lf 1098953083654176776) (lf 1155085)) (node (lf 6862972516324592599178) (lf 954870335869190202) (lf 8781713125362212110384) (lf 6862972516324592599178)) (node (lf 140200551833759) (lf 9298113859841822457880) (lf 140200551833759) (lf 140200551833759)) (node (lf 8121032777) (lf 9150449846254446313516) (lf 8121032777) (lf 8121032777))) (node (node (lf 792713258540826760) (lf 3490127) (lf 8707718963693170966540) (lf 792713258540826760)) (node (lf 8781505959783715651726) (lf 1143993478645252112) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035209) (lf 1116992771199516700) (lf 128107132035209) (lf 128107132035209)) (node (lf 8657936489) (lf 6863008549512073887796) (lf 8657936489) (lf 8657936489))) (node (node (lf 972861642219094152) (lf 756694357259911184) (lf 6567833605142233874452) (lf 972861642219094152)) (node (lf 11363716796102272647188) (lf 9297996761853464100880) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 729111) (lf 7379481342685233922078) (lf 729111) (lf 729111)) (node (lf 66528306077753) (lf 9150485882748046737466) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11208417415) (lf 141304358969537) (lf 1071984262045827155) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 954870333990141982) (lf 855775192826708006) (lf 8486285992611741450374)) (node (lf 16980123821) (lf 7600842268271616311320) (lf 16980123821) (lf 16980123821)) (node (lf 1876163) (lf 7084387486198430908456) (lf 1876163) (lf 1876163))) (node (node (lf 43433863553039) (lf 3178801) (lf 8781289767206029213708) (lf 43433863553039)) (node (lf 11068532859376786292748) (lf 1144021520621748288) (lf 9445795913116475555890) (lf 11068532859376786292748)) (node (lf 17248559281) (lf 1134993975837704220) (lf 17248559281) (lf 17248559281)) (node (lf 7315742763) (lf 7084360467899201519662) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801155093) (lf 3514795) (lf 6567779558648170446862) (lf 46732801155093)) (node (lf 91880723694654925561987088) (lf 6715371526736136437776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100949364644900102929465414) (lf 1135012667535654940) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846332147) (lf 7822284277342989189172) (lf 16846332147) (lf 16846332147))) (node (node (lf 10478164980977407000588) (lf 13087408144) (lf 1098959680723943444) (lf 10478164980977407000588)) (node (lf 34638441930791) (lf 139647641436176) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 7379517371482252951582) (lf 1777753) (lf 1777753)) (node (lf 1153058410315186392) (lf 113262583201856) (lf 1153058410315186392) (lf 1153058410315186392))))) (node (node (node (node (lf 1335429) (lf 14020102025499227619436) (lf 116562057658446) (lf 1335429)) (node (lf 4362313745) (lf 10200834072) (lf 9445480653445977653284) (lf 4362313745)) (node (lf 35737953558553) (lf 1143997876691763224) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007709) (lf 9371810767442782191646) (lf 1007709) (lf 1007709))) (node (node (lf 110512261111941) (lf 3326217) (lf 8560027915313891016712) (lf 110512261111941)) (node (lf 31339370061833) (lf 837765199141748782) (lf 1062942977796014122) (lf 31339370061833)) (node (lf 34638576148511) (lf 9150404799263056248856) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852564517) (lf 139649252048936) (lf 7852564517) (lf 7852564517))) (node (node (lf 7600842271574581174410) (lf 3440955) (lf 747674507715854348) (lf 7600842271574581174410)) (node (lf 34637904994319) (lf 684626310076760080) (lf 1153055653616320568) (lf 34637904994319)) (node (lf 5302198343) (lf 1135001672419213340) (lf 5302198343) (lf 5302198343)) (node (lf 130307833233580) (lf 7822257252446690033710) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1237015) (lf 3252619) (lf 1071934784022183950) (lf 1237015)) (node (lf 32439150206995) (lf 7084333429808762830864) (lf 32439150206995) (lf 32439150206995)) (node (lf 5436416017) (lf 1144052852273938460) (lf 5436416017) (lf 5436416017)) (node (lf 136905641074869) (lf 9371783759039157452854) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1409392645) (lf 115457138711704186097745982) (lf 1071972718918615048) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 100066497314844) (lf 9002812838871671652388) (lf 88255274378863047984037892)) (node (lf 94300641436780481776877608) (lf 6641584554839210524696) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1663131) (lf 94569274638376) (lf 1663131) (lf 1663131))) (node (node (lf 5033287691) (lf 3440925) (lf 792708304966385672) (lf 5033287691)) (node (lf 8560081976655523119240) (lf 900827140072210486) (lf 1098975073886732336) (lf 8560081976655523119240)) (node (lf 140200686117047) (lf 9298023787849274884120) (lf 140200686117047) (lf 140200686117047)) (node (lf 16040927463) (lf 9371756731943835041836) (lf 16040927463) (lf 16040927463))) (node (node (lf 5436219409) (lf 3342661) (lf 8707655913298387664908) (lf 5436219409)) (node (lf 105015105904807) (lf 756683904920027152) (lf 9445804952201567518828) (lf 105015105904807)) (node (lf 99135754491495030974873608) (lf 900818886352863260) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1144045712696983726) (lf 116559910174766) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1253401) (lf 3539325) (lf 6494001592850987663380) (lf 1253401)) (node (lf 31339638579221) (lf 7084369458605781860368) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 7084324430306089467934) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114800375) (lf 9150512902146787754038) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 7231862348606289805445) (lf 70927023841345) (lf 1062965521945559082) (lf 7231862348606289805445)) (node (lf 88859811120685952419553314) (lf 138549404860444) (lf 9445795905419894161444) (lf 88859811120685952419553314)) (node (lf 16845856939) (lf 7379472332187444281368) (lf 16845856939) (lf 16845856939)) (node (lf 14765719760) (lf 98967321215016) (lf 14765719760) (lf 14765719760))) (node (node (lf 9887652997286160605188) (lf 3162407) (lf 8707908112678497615880) (lf 9887652997286160605188)) (node (lf 8633913991695749628042) (lf 1144021520219095098) (lf 9445804919216218685488) (lf 8633913991695749628042)) (node (lf 9371810785588751548574) (lf 9372080980121890029592) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 108807751456828358694338600) (lf 113261241024556) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 936845489248239752) (lf 3490133) (lf 9003074034455920082956) (lf 936845489248239752)) (node (lf 3288719405) (lf 6641539514444890226704) (lf 3288719405) (lf 3288719405)) (node (lf 8560262138234951729288) (lf 900822184887795740) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315529777) (lf 7822239241346715402292) (lf 7315529777) (lf 7315529777))) (node (node (lf 118757524668552) (lf 878297594512916496) (lf 8707655917696434176020) (lf 118757524668552)) (node (lf 16443154611) (lf 7600923328666862616592) (lf 16443154611) (lf 16443154611)) (node (lf 103367511432038938879508502) (lf 9371729702649489375262) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 113643749955258445950812216) (lf 138550948364346) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 40133852274697) (lf 17249050817) (lf 1153052355081388115) (lf 40133852274697)) (node (lf 26940786663461) (lf 1144001175226703902) (lf 1098969576328593446) (lf 26940786663461)) (node (lf 138551351525556) (lf 9371729699350954491928) (lf 138551351525556) (lf 138551351525556)) (node (lf 1892547) (lf 9297996775047603634216) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365067) (lf 3162419) (lf 6493920523659648335884) (lf 87420906365067)) (node (lf 15906218155) (lf 1144024269602144328) (lf 1071961172301299768) (lf 15906218155)) (node (lf 1614019) (lf 819747494782369820) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 7822230230848925761582) (lf 16846266603) (lf 16846266603))) (node (node (lf 83418980840614172431630340) (lf 3309923) (lf 8707601871202370748430) (lf 83418980840614172431630340)) (node (lf 106114751783081) (lf 92368640737296) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912858300559) (lf 954873077803057180) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 109963242962996) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572064459407374) (lf 1134996725959720976) (lf 9002866873271107174420) (lf 86441664369572064459407374)) (node (lf 93696104730989123407855638) (lf 9372062961325334003728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 9297978755151535980574) (lf 8120901705) (lf 8120901705)) (node (lf 8389615731) (lf 139650862661696) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 1335431) (lf 14020102025498824900700) (lf 136353669906516) (lf 1335431)) (node (lf 319523) (lf 927848735823216664) (lf 7010528450110397169700) (lf 319523)) (node (lf 66524279136281) (lf 6641539518842936737816) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007691) (lf 113260301500446) (lf 1007691) (lf 1007691))) (node (node (lf 110512261243017) (lf 3260685) (lf 6567788562548890320904) (lf 110512261243017)) (node (lf 97318121824421) (lf 954870335063883822) (lf 9445804915917683802154) (lf 97318121824421)) (node (lf 69823216705567) (lf 7379535382582227583000) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638241477) (lf 9371900844932887904296) (lf 15638241477) (lf 15638241477))) (node (node (lf 9346855575561) (lf 3350935) (lf 8781397853597086302220) (lf 9346855575561)) (node (lf 34637770711055) (lf 6420151563962208682000) (lf 9445777905315035807806) (lf 34637770711055)) (node (lf 13490512007) (lf 837765192095219740) (lf 13490512007) (lf 13490512007)) (node (lf 1957999) (lf 7379562416274619760686) (lf 1957999) (lf 1957999))) (node (node (lf 3691241495) (lf 3449251) (lf 9445804900524521013262) (lf 3691241495)) (node (lf 102816619602099) (lf 9297942718657935556624) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912791167120) (lf 6862945487022662680606) (lf 114912791167120) (lf 114912791167120)) (node (lf 9298276040563618513076) (lf 9150449851752004452406) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 4630683653) (lf 141304358985919) (lf 950352989393338382) (lf 4630683653)) (node (lf 125905692598437) (lf 105564055535644) (lf 1062939679261130788) (lf 125905692598437)) (node (lf 34638576115755) (lf 7379454317788934766616) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 6862972514117985091624) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476770955) (lf 3359007) (lf 8707655911099364409352) (lf 11476770955)) (node (lf 1400875) (lf 1116992774085738550) (lf 8781505959779352690736) (lf 1400875)) (node (lf 105015911309487) (lf 113259898847256) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040911047) (lf 9150404810258172526636) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059469) (lf 3457353) (lf 801717703244398604) (lf 114908697059469)) (node (lf 131404458746027) (lf 819734300642738192) (lf 131404458746027) (lf 131404458746027)) (node (lf 110514274869385) (lf 1116991671687872540) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976937) (lf 9150512897748741242926) (lf 7449976937) (lf 7449976937))) (node (node (lf 3825410069) (lf 3441023) (lf 8707610881700160389140) (lf 3825410069)) (node (lf 64324987412501) (lf 9150404794865009737744) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 7822194193255813709854) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880247) (lf 9372080996614564446262) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617368583) (lf 8658067577) (lf 1062965522348212272) (lf 2617368583)) (node (lf 100617059377319) (lf 810737553727979550) (lf 792724797640802342) (lf 100617059377319)) (node (lf 12953542837) (lf 9150359763266782461976) (lf 12953542837) (lf 12953542837)) (node (lf 843877) (lf 9371756729744811786280) (lf 843877) (lf 843877))) (node (node (lf 79174300680324) (lf 3326247) (lf 5460875833932270125068) (lf 79174300680324)) (node (lf 59926672416811) (lf 13087801408) (lf 1098976173398360114) (lf 59926672416811)) (node (lf 1581121) (lf 819741997224149020) (lf 1581121) (lf 1581121)) (node (lf 136904835670185) (lf 139649520484396) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10134659219) (lf 3424599) (lf 6124985643284297842702) (lf 10134659219)) (node (lf 3288719377) (lf 7379409277394614468624) (lf 3288719377) (lf 3288719377)) (node (lf 7181295691) (lf 1116994970222805020) (lf 7181295691) (lf 7181295691)) (node (lf 13577380159482921549904) (lf 7084387492795500675124) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 3959676955) (lf 878301992559493136) (lf 801722101290909716) (lf 3959676955)) (node (lf 12148056213) (lf 109960827043856) (lf 12148056213) (lf 12148056213)) (node (lf 1777815) (lf 7379508364282998194206) (lf 1777815) (lf 1777815)) (node (lf 136905775554793) (lf 9298276008120105762874) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 7010393326728413020168) (lf 79791760605869319544422404)) (node (lf 31339370061863) (lf 837761900606865448) (lf 8781695105466144456742) (lf 31339370061863)) (node (lf 1564735) (lf 7379508360984463310872) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 7600923341861002149928) (lf 1925283) (lf 1925283))) (node (node (lf 96216999387271) (lf 3506485) (lf 8781316788803793485836) (lf 96216999387271)) (node (lf 11611185293) (lf 16644595832) (lf 1044949469739221048) (lf 11611185293)) (node (lf 55531042054213) (lf 927833887449874460) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040943819) (lf 6863008546213539004462) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235091) (lf 3309929) (lf 8781397854696597929998) (lf 117108257235091)) (node (lf 97318390276241) (lf 6641602564839673528336) (lf 97318390276241) (lf 97318390276241)) (node (lf 113813078204559) (lf 13825064988) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 116560312827956) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 104464276209814) (lf 1144021517400522768) (lf 9445777882225291624468) (lf 104464276209814)) (node (lf 135802505322663) (lf 774702701744455704) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 102265185058846) (lf 14564368585) (lf 14564368585)) (node (lf 8255332411) (lf 9150539929242110165056) (lf 8255332411) (lf 8255332411)))))) (node (node (node (node (node (lf 90119) (lf 16980598971) (lf 9372081002112122585152) (lf 90119)) (node (lf 2080612369) (lf 810737553325326360) (lf 9445804903823055896596) (lf 2080612369)) (node (lf 1107989974220062870) (lf 864774695634042904) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777817) (lf 9371783745845017919518) (lf 1777817) (lf 1777817))) (node (node (lf 92919001325703) (lf 3350935) (lf 6493920521460625080328) (lf 92919001325703)) (node (lf 57727112241161) (lf 11544059948) (lf 7010555475006696325162) (lf 57727112241161)) (node (lf 35738356211759) (lf 9297969744653746339864) (lf 35738356211759) (lf 35738356211759)) (node (lf 7852597349) (lf 9150485872852442087464) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911371) (lf 3506487) (lf 6567779557548658819084) (lf 96217938911371)) (node (lf 1433647) (lf 1135023667417153620) (lf 1099005860212703288) (lf 1433647)) (node (lf 117111478853765) (lf 783720896249823260) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941613) (lf 9150404811357684154414) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283269) (lf 3408241) (lf 8707655914397899292686) (lf 117110136283269)) (node (lf 797232803100295312) (lf 7600833256674315042832) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071971074416656526) (lf 1117005965339246620) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727329169461) (lf 9371900851529957670964) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1597587) (lf 17249050861) (lf 139654889193596) (lf 1597587)) (node (lf 1400995) (lf 1144003925751349272) (lf 7010555471708161441828) (lf 1400995)) (node (lf 66524279119913) (lf 86871619387416) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810635) (lf 9150512888952648220702) (lf 1810635) (lf 1810635))) (node (node (lf 7379454317793767399558) (lf 3457297) (lf 8781397851398063046664) (lf 7379454317793767399558)) (node (lf 128104447402121) (lf 878301994975412276) (lf 8781451916583824146480) (lf 128104447402121)) (node (lf 96111964126363120197550110) (lf 9297996766251510611992) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16443547845) (lf 95669054717996) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288473615) (lf 3522881) (lf 7010528436916257636364) (lf 3288473615)) (node (lf 131403519221931) (lf 7379382255796850196496) (lf 8781695128555888640080) (lf 131403519221931)) (node (lf 40136939708425) (lf 954858784151683100) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 9371810776238875213870) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282175639) (lf 3219847) (lf 6567779561946705330196) (lf 12282175639)) (node (lf 6863008549520194945170) (lf 7379508356586416799760) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728707) (lf 7822176178857304195102) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 9298059833138968330294) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 1153061709118619838) (lf 950356289807319082) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 548892) (lf 8781505953182282924068) (lf 8412490009117514285188)) (node (lf 11585104749883086422042) (lf 9297915701458217795608) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980353237) (lf 7822203205952626606120) (lf 16980353237) (lf 16980353237))) (node (node (lf 11476885643) (lf 3277089) (lf 882780298319167496) (lf 11476885643)) (node (lf 90068884478223274941366282) (lf 878307492936286266) (lf 8707908134668730171440) (lf 90068884478223274941366282)) (node (lf 140200551866527) (lf 7822347312344609701912) (lf 140200551866527) (lf 140200551866527)) (node (lf 8121032807) (lf 9371783753541599313964) (lf 8121032807) (lf 8121032807))) (node (node (lf 114908697043081) (lf 3359055) (lf 1071933684510556172) (lf 114908697043081)) (node (lf 7010555477762724118670) (lf 927820693310242832) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455598217) (lf 900819985864507420) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944113) (lf 9298276001523035996206) (lf 7449944113) (lf 7449944113))) (node (node (lf 84122774184073) (lf 878285499884830736) (lf 7010528441314304147476) (lf 84122774184073)) (node (lf 11363446580124630417428) (lf 102264245534736) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 729171) (lf 6715398556030482104350) (lf 729171) (lf 729171)) (node (lf 2039929) (lf 9150449853951027707962) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13355786375) (lf 17249067261) (lf 130849266360376) (lf 13355786375)) (node (lf 127005875364007) (lf 10940039198) (lf 9002803832771928522790) (lf 127005875364007)) (node (lf 16980074669) (lf 6862972505321892069400) (lf 16980074669) (lf 16980074669)) (node (lf 1892581) (lf 9150404808059149271080) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3457325) (lf 639588116658765836) (lf 1171471)) (node (lf 59926672416805) (lf 1135012670153392192) (lf 9445588747533616136242) (lf 59926672416805)) (node (lf 12953575601) (lf 927828389891653660) (lf 12953575601) (lf 12953575601)) (node (lf 1117020816129196200) (lf 9372080991117006307372) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 46731190509587) (lf 3391835) (lf 9445399576558056931342) (lf 46731190509587)) (node (lf 4362477609) (lf 9371657637358869921808) (lf 4362477609) (lf 4362477609)) (node (lf 1695823) (lf 927847081589604380) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 7379562419573154644020) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550627467) (lf 900809545336029200) (lf 1044916484390191124) (lf 12550627467)) (node (lf 1499191) (lf 116557896908816) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 9371756724247253647390) (lf 1630359) (lf 1630359)) (node (lf 1153058410315284712) (lf 9150485886046581620800) (lf 1153058410315284712) (lf 1153058410315284712))))) (node (node (node (node (lf 1106053) (lf 2072701) (lf 138551887888456) (lf 1106053)) (node (lf 4362330129) (lf 878304192119652376) (lf 8560036937906308562980) (lf 4362330129)) (node (lf 31339772813337) (lf 954846689523630104) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 7822284265248361283614) (lf 778333) (lf 778333))) (node (node (lf 110510650499205) (lf 3178761) (lf 9445399573259522048008) (lf 110510650499205)) (node (lf 31338833158153) (lf 1144008874291871788) (lf 8707664936990316838954) (lf 31338833158153)) (node (lf 69823350956079) (lf 100065759117336) (lf 69823350956079) (lf 69823350956079)) (node (lf 7315693637) (lf 116559507521576) (lf 7315693637) (lf 7315693637))) (node (node (lf 113811198828687) (lf 3277113) (lf 8781388846397831544844) (lf 113811198828687)) (node (lf 34637904994343) (lf 1144050657881211000) (lf 1153051255569743928) (lf 34637904994343)) (node (lf 8412670170696942895236) (lf 11543085084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788191944845590572) (lf 7379535394676855488558) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230218758660702340) (lf 3506545) (lf 8707664921597154050062) (lf 7822230218758660702340)) (node (lf 1466419) (lf 6641611572038928285712) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 1144030862041055260) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028053) (lf 102266795671606) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1409359877) (lf 2089087) (lf 9372081032898448162936) (lf 1409359877)) (node (lf 55528894308389) (lf 107213926793244) (lf 9445525689442251440164) (lf 55528894308389)) (node (lf 66524816023577) (lf 9297870665461944008728) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056403) (lf 9372062969021915398174) (lf 2056403) (lf 2056403))) (node (node (lf 1812045835) (lf 3522841) (lf 7010528434717234380808) (lf 1812045835)) (node (lf 128104984289417) (lf 1135014320561684532) (lf 1044931877552980016) (lf 128104984289417)) (node (lf 140200686117051) (lf 7600923333064909127704) (lf 140200686117051) (lf 140200686117051)) (node (lf 7449927719) (lf 98967589650476) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288473609) (lf 3227973) (lf 792710503989641228) (lf 3288473609)) (node (lf 105015240155279) (lf 9297843639466133225488) (lf 9445804950002544263272) (lf 105015240155279)) (node (lf 57729259970569) (lf 819754091852234780) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452495) (lf 9298059828740921819182) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282224791) (lf 3441021) (lf 8781388850795878055956) (lf 12282224791)) (node (lf 8929061901273685835922) (lf 9297969740255699828752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610181) (lf 6641602572536254922782) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147447) (lf 136351656640566) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 11074183301) (lf 2105473) (lf 950367284923760682) (lf 11074183301)) (node (lf 30239724216359) (lf 116561319460892) (lf 8781695104366632828964) (lf 30239724216359)) (node (lf 16845889723) (lf 6715389545532692463640) (lf 16845889723) (lf 16845889723)) (node (lf 17248788689) (lf 6715425583125804515368) (lf 17248788689) (lf 17248788689))) (node (node (lf 24740957921293) (lf 3260709) (lf 8707718961494147710984) (lf 24740957921293)) (node (lf 8633913991695816810658) (lf 1116994973108994106) (lf 9003074054247129382960) (lf 8633913991695816810658)) (node (lf 140200551768223) (lf 9371900836136794882072) (lf 140200551768223) (lf 140200551768223)) (node (lf 8121032745) (lf 9371810775139363586092) (lf 8121032745) (lf 8121032745))) (node (node (lf 936828446616682632) (lf 3375445) (lf 8781505939988143390732) (lf 936828446616682632)) (node (lf 8781505959783715618958) (lf 6198817656675055681552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443769540) (lf 1135007169977434140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315726417) (lf 7084369478396991160372) (lf 7315726417) (lf 7315726417))) (node (node (lf 118757524684948) (lf 774708755769425936) (lf 792714902036152340) (lf 118757524684948)) (node (lf 11363716797751741415444) (lf 9371783738148436525072) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 974919) (lf 95668115193886) (lf 974919) (lf 974919)) (node (lf 70926621024313) (lf 113262180548666) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 13356032135) (lf 17249067201) (lf 1153049056546455635) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 1116999920575774750) (lf 882796790993584166) (lf 8486322021408760414342)) (node (lf 16980025517) (lf 7822203197156533583896) (lf 16980025517) (lf 16980025517)) (node (lf 1876131) (lf 102265856147496) (lf 1876131) (lf 1876131))) (node (node (lf 43433863536647) (lf 3211569) (lf 9445372553860781031436) (lf 43433863536647)) (node (lf 11879686315) (lf 13423370312) (lf 9445804920315730313266) (lf 11879686315)) (node (lf 140750441922736) (lf 1144001175226662940) (lf 140750441922736) (lf 140750441922736)) (node (lf 8255266859) (lf 7379508373079091216430) (lf 8255266859) (lf 8255266859))) (node (node (lf 46731190509573) (lf 3162467) (lf 738668407972724750) (lf 46731190509573)) (node (lf 97318524526761) (lf 6862945479326081286160) (lf 97318524526761) (lf 97318524526761)) (node (lf 100948774286038799349235726) (lf 1144019866924613660) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662515) (lf 9150449850652492824628) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 1116982327450206224) (lf 1153002877057695764) (lf 1302559)) (node (lf 34638307680295) (lf 9150512881256066826256) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385289) (lf 100066161770526) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410180968664) (lf 116561118134336) (lf 1153058410180968664) (lf 1153058410180968664))))) (node (node (node (node (lf 1597573) (lf 14020102025499227619420) (lf 136353267253326) (lf 1597573)) (node (lf 4362280977) (lf 10939990040) (lf 6494019616045590200356) (lf 4362280977)) (node (lf 66524816023607) (lf 6198817661073102192664) (lf 66524816023607) (lf 66524816023607)) (node (lf 761883) (lf 109961766567966) (lf 761883) (lf 761883))) (node (node (lf 92919001391241) (lf 3178765) (lf 8781388844198808289288) (lf 92919001391241)) (node (lf 57728186064937) (lf 878307492130979886) (lf 1153014971685601322) (lf 57728186064937)) (node (lf 69823216705591) (lf 9297978751853001097240) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778560549) (lf 9371873823335123632168) (lf 6778560549) (lf 6778560549))) (node (node (lf 7600842271574581174406) (lf 3506491) (lf 7010510422517748121612) (lf 7600842271574581174406)) (node (lf 61027123601455) (lf 5829855753602429288464) (lf 8707800055974254477374) (lf 61027123601455)) (node (lf 6912811079) (lf 1144008871808172060) (lf 6912811079) (lf 6912811079)) (node (lf 138554371817644) (lf 9150422825756193669166) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 2080579607) (lf 3375481) (lf 8781505941087655018510) (lf 2080579607)) (node (lf 63225878470707) (lf 7379481334988652527632) (lf 63225878470707) (lf 63225878470707)) (node (lf 14027448521) (lf 6420223629252828135454) (lf 14027448521) (lf 14027448521)) (node (lf 139104664330421) (lf 7379562420672666271798) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483134469) (lf 115457138711701987074490430) (lf 950352989259120652) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 107214597963804) (lf 9445534696641506197540) (lf 88255274414891845003001860)) (node (lf 94300641405253634983526424) (lf 6715371531134182948888) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2056347) (lf 9150359772062875484200) (lf 2056347) (lf 2056347))) (node (node (lf 5033517067) (lf 3473693) (lf 7010555456314998652936) (lf 5033517067)) (node (lf 1044928033423917192) (lf 13087719478) (lf 1153018270220484656) (lf 1044928033423917192)) (node (lf 106115691307167) (lf 9371810764144247308312) (lf 106115691307167) (lf 106115691307167)) (node (lf 16577798375) (lf 6863008545114027376684) (lf 16577798375) (lf 16577798375))) (node (node (lf 82209907429028706310520840) (lf 3375433) (lf 8781442889593360089100) (lf 82209907429028706310520840)) (node (lf 96218744414351) (lf 774698303697944592) (lf 9445831973799331790956) (lf 96218744414351)) (node (lf 99135754527527676485877768) (lf 12080021532) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1076488969238724782) (lf 136351119769646) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 31337759301653) (lf 3359103) (lf 747678905762365460) (lf 31337759301653)) (node (lf 64325255864371) (lf 7379517363785671557136) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 7379472335485979164702) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 9298086854736732602422) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1105927) (lf 8658083961) (lf 1071972721200316458) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 138551552344092) (lf 9445804912619148918820) (lf 88859811084653856798556166)) (node (lf 105015911211163) (lf 94568200896536) (lf 105015911211163) (lf 105015911211163)) (node (lf 17181671640) (lf 7600869298665473605672) (lf 17181671640) (lf 17181671640))) (node (node (lf 95117487743115) (lf 3211559) (lf 8781695088973470040072) (lf 95117487743115)) (node (lf 1417261) (lf 12885426211) (lf 855781789896474674) (lf 1417261)) (node (lf 9371810785588751483038) (lf 756691601501437980) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 136904835915945) (lf 116559775957036) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3422724115) (lf 3539285) (lf 9445795892225754628108) (lf 3422724115)) (node (lf 35737416622121) (lf 6715326490739862650896) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560262142083443769480) (lf 12482723868) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8657903697) (lf 9150404814656219037748) (lf 8657903697) (lf 8657903697))) (node (node (lf 1269787) (lf 810737552788455440) (lf 8781442893991406600212) (lf 1269787)) (node (lf 99517816152213) (lf 9150449830861283524624) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777875) (lf 6715425577628246376478) (lf 1777875) (lf 1777875)) (node (lf 113643491687329514818043960) (lf 139650460008506) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 40134926082057) (lf 17249018049) (lf 5239505895649074839560) (lf 40134926082057)) (node (lf 31338833174565) (lf 1144001175226966046) (lf 8707718977986822127654) (lf 31338833174565)) (node (lf 138551351525548) (lf 6715425574329711493144) (lf 138551351525548) (lf 138551351525548)) (node (lf 1892515) (lf 9371783751342576058408) (lf 1892515) (lf 1892515))) (node (node (lf 96216999387275) (lf 3227955) (lf 6567707499954620760076) (lf 96216999387275)) (node (lf 11879686309) (lf 13826023502) (lf 1098982770468175928) (lf 11879686309)) (node (lf 1630403) (lf 837761893560287260) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 9150395804158429397038) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840616371454885892) (lf 3342691) (lf 9445471634152094990350) (lf 83418980840616371454885892)) (node (lf 97318524493969) (lf 9297915697060171284496) (lf 97318524493969) (lf 97318524493969)) (node (lf 131405666967751) (lf 1117002666804314140) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528306159701) (lf 9150485879449511854132) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 105014032031887) (lf 1134986279256612880) (lf 9445588731040941719572) (lf 105014032031887)) (node (lf 93696104703966975552176150) (lf 9372080975723843518480) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973286937) (lf 9371765731446508404766) (lf 5973286937) (lf 5973286937)) (node (lf 8389615723) (lf 9150512907644345892928) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1597575) (lf 17249050875) (lf 138552693194836) (lf 1597575)) (node (lf 352291) (lf 954852741401444376) (lf 8707628904894762926116) (lf 352291)) (node (lf 35737953542185) (lf 6715326495137909162008) (lf 35737953542185) (lf 35737953542185)) (node (lf 614427) (lf 116558836432926) (lf 614427) (lf 614427))) (node (node (lf 6198790635083801870468) (lf 3293453) (lf 747672308692598792) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 1135002774548742190) (lf 801737494453698608) (lf 92919941079177)) (node (lf 34638307647519) (lf 102264782405656) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638241445) (lf 9298275998224501112872) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140973581) (lf 3375425) (lf 9445480640251838119948) (lf 1140973581)) (node (lf 61027123585063) (lf 6641512492847125954576) (lf 8781713133058793504830) (lf 61027123585063)) (node (lf 13893165191) (lf 864786790262095900) (lf 13893165191) (lf 13893165191)) (node (lf 8523735143) (lf 105564793733166) (lf 8523735143) (lf 8523735143))) (node (node (lf 3691175943) (lf 3473785) (lf 9445831922122285285390) (lf 3691175943)) (node (lf 100617462112403) (lf 9371729694952907980816) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728595) (lf 7084306415907579953182) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618382004) (lf 9298023804341949300790) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 4630814725) (lf 141304358953151) (lf 950352989795991572) (lf 4630814725)) (node (lf 99517145063557) (lf 107215269134364) (lf 1071946878650089508) (lf 99517145063557)) (node (lf 11584834533905444192282) (lf 92369177608216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241820701) (lf 7084333443002902364200) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624254603) (lf 3408159) (lf 8781442887394336833544) (lf 13624254603)) (node (lf 32438747504683) (lf 1116999922186387510) (lf 9445588746434104508464) (lf 32438747504683)) (node (lf 105015911309471) (lf 116558433779736) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911015) (lf 9371765739143089799212) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316511015049) (lf 3490121) (lf 8707664920497642422284) (lf 97316511015049)) (node (lf 131403384971407) (lf 837748699420655632) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035271) (lf 1135006070465789980) (lf 128107132035271) (lf 128107132035271)) (node (lf 8657952877) (lf 9298086850338686091310) (lf 8657952877) (lf 8657952877))) (node (node (lf 31337759285257) (lf 3473791) (lf 8781397857995132813332) (lf 31337759285257)) (node (lf 31339638464533) (lf 9297978747454954586128) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 9150359766565317345310) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783975) (lf 7379562422871689527354) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4765048839) (lf 70926889590849) (lf 1153018270220705840) (lf 4765048839)) (node (lf 96218610196615) (lf 819744752982736926) (lf 7010555472807673069606) (lf 96218610196615)) (node (lf 12953542829) (lf 9297933715856727310360) (lf 12953542829) (lf 12953542829)) (node (lf 827459) (lf 6863008542915004121128) (lf 827459) (lf 827459))) (node (node (lf 774698310208405636) (lf 3162411) (lf 6051171644292049518604) (lf 774698310208405636)) (node (lf 24741897609229) (lf 927847087293972544) (lf 1153019369732112434) (lf 24741897609229)) (node (lf 4362592313) (lf 837756396002066460) (lf 4362592313) (lf 4362592313)) (node (lf 1117020816129425608) (lf 9150512896649229615148) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403094675) (lf 3473751) (lf 6493920524759159963662) (lf 10403094675)) (node (lf 3288703017) (lf 86871082516496) (lf 3288703017) (lf 3288703017)) (node (lf 5302214667) (lf 1135009369000722460) (lf 5302214667) (lf 5302214667)) (node (lf 13577380159482921549872) (lf 7379535397975390371892) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 10671579283) (lf 837759150552727568) (lf 8707664924895688933396) (lf 10671579283)) (node (lf 16443154597) (lf 9150485859658302554128) (lf 16443154597) (lf 16443154597)) (node (lf 1728711) (lf 98966650126366) (lf 1728711) (lf 1728711)) (node (lf 141303956300009) (lf 9372062984415078187066) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 79791760605869320014209030) (lf 3227907) (lf 6493893499862860808200) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 900812295390167080) (lf 8781713119864653971494) (lf 26940786663433)) (node (lf 35738356244535) (lf 98966247473176) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990851) (lf 9150449844055423057960) (lf 1990851) (lf 1990851))) (node (node (lf 113809185431687) (lf 3522869) (lf 9445399575458545303564) (lf 113809185431687)) (node (lf 15906218149) (lf 16912769148) (lf 1062963868517138488) (lf 15906218149)) (node (lf 11953940559313576148996) (lf 954855485616750620) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 7084369475098456277038) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283283) (lf 3342697) (lf 9445480641351349747726) (lf 117110136283283)) (node (lf 106114751766673) (lf 6715389541134645952528) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405532717199) (lf 14227767324) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867061) (lf 136351522422836) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 104464276209806) (lf 107212584484888) (lf 8781713109969049321492) (lf 104464276209806)) (node (lf 855784546461073558) (lf 783709901133414424) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711885013) (lf 7600896314765679738910) (lf 16711885013) (lf 16711885013)) (node (lf 8255266875) (lf 9298113881832055013440) (lf 8255266875) (lf 8255266875)))))) (node (node (node (node (node (lf 155655) (lf 17114816755) (lf 113263120072776) (lf 155655)) (node (lf 4362330141) (lf 878300893584719896) (lf 9445831925420820168724) (lf 4362330141)) (node (lf 9076653868811560468630) (lf 900803493189877784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 7379562407478526738462) (lf 16711885001) (lf 16711885001))) (node (node (lf 110511187370119) (lf 3482023) (lf 666607515399782408) (lf 110511187370119)) (node (lf 31339370061861) (lf 13087637548) (lf 8560081977201117233194) (lf 31339370061861)) (node (lf 35738356211743) (lf 9371756720948718764056) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258181) (lf 9298059825442386935848) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124955787) (lf 3522871) (lf 738667308461096972) (lf 113810124955787)) (node (lf 26941189349415) (lf 1135043456478969976) (lf 1153049056546455608) (lf 26941189349415)) (node (lf 1026937276696404162) (lf 810742494416699420) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8389501035) (lf 9297978763947629002798) (lf 8389501035) (lf 8389501035))) (node (node (lf 810731505810817156) (lf 3441009) (lf 9002803819577788989454) (lf 810731505810817156)) (node (lf 864788446912544912) (lf 9150359758868735950864) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1071971074416623758) (lf 1135020364117164060) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 112434676557187077582389300) (lf 9372062981116543303732) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 7158066364012550996100) (lf 17249050845) (lf 9298276019115222040654) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1144021517937393688) (lf 8560081973902582349860) (lf 1466531)) (node (lf 66524279119897) (lf 7600770210677578252312) (lf 66524279119897) (lf 66524279119897)) (node (lf 2056413) (lf 9150539910550412492830) (lf 2056413) (lf 2056413))) (node (node (lf 7379454317793767399556) (lf 3277077) (lf 9002758780282980319240) (lf 7379454317793767399556)) (node (lf 97318121808009) (lf 878304193998700596) (lf 855780690384846896) (lf 97318121808009)) (node (lf 106115691405495) (lf 9371783742546483036184) (lf 106115691405495) (lf 106115691405495)) (node (lf 16443547813) (lf 6715425585324827770924) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140957193) (lf 3547567) (lf 8707628891700623392780) (lf 1140957193)) (node (lf 105015240155303) (lf 83572547584016) (lf 9003074085033454960744) (lf 105015240155303)) (node (lf 57729259986953) (lf 1116988373152940060) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438291535) (lf 109962840309806) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671546515) (lf 3375485) (lf 738671706507608084) (lf 10671546515)) (node (lf 8929061901273753084066) (lf 98965710602256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1990867) (lf 9150341752166807830558) (lf 1990867) (lf 1990867)) (node (lf 8121147507) (lf 9371846809433940754486) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 10000375941) (lf 1153061709118554302) (lf 950357389318963242) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 1597468) (lf 9002866882067200196644) (lf 8412526037914533249156)) (node (lf 94905178124557991190806554) (lf 9371702677753190219800) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778319) (lf 9150368779262130241576) (lf 778319) (lf 778319))) (node (node (lf 13624500363) (lf 3178789) (lf 1044909887320424456) (lf 13624500363)) (node (lf 102816082665643) (lf 900822190994817082) (lf 9003056039848619868208) (lf 102816082665643)) (node (lf 105015642808479) (lf 9150512885654113337368) (lf 105015642808479) (lf 105015642808479)) (node (lf 7047274569) (lf 7379562415175108132908) (lf 7047274569) (lf 7047274569))) (node (node (lf 114910844559501) (lf 3440975) (lf 1098955282677432332) (lf 114910844559501)) (node (lf 8781505959783715651750) (lf 1116971880478375952) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 12214255644) (lf 128106595131529) (lf 128106595131529)) (node (lf 8657952817) (lf 9372062977818008420398) (lf 8657952817) (lf 8657952817))) (node (node (lf 119307280490633) (lf 89619861569552) (lf 8707628896098669903892) (lf 119307280490633)) (node (lf 11363716797751741530148) (lf 7600896307069098344464) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 778329) (lf 6862972508620426952734) (lf 778329) (lf 778329)) (node (lf 70926621122665) (lf 9371810782835944980538) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 11208351879) (lf 141304359002305) (lf 130856044576824) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 10603749406) (lf 9445525690541763067942) (lf 6715398561535624495238)) (node (lf 12953493677) (lf 7084333434206809341976) (lf 12953493677) (lf 12953493677)) (node (lf 1925349) (lf 9297978760649094119464) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3359023) (lf 7010402336126691033100) (lf 25840603766799)) (node (lf 59926672416781) (lf 1135014321366990912) (lf 8707908135768241799218) (lf 59926672416781)) (node (lf 17248559295) (lf 954849988058529820) (lf 17248559295) (lf 17248559295)) (node (lf 1117020815994978472) (lf 6715425586424339398702) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 29139004497941) (lf 3490139) (lf 6125057700878335901710) (lf 29139004497941)) (node (lf 3288670225) (lf 6420223621556246741008) (lf 3288670225) (lf 3288670225)) (node (lf 44535523139599) (lf 954868679756480540) (lf 44535523139599) (lf 44535523139599)) (node (lf 111830139851395719213236274) (lf 105565196386356) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 837756402512576650) (lf 900827137522073616) (lf 1062930883168108564) (lf 837756402512576650)) (node (lf 34638441930803) (lf 136349106503696) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023575) (lf 6863008537417445982238) (lf 2023575) (lf 2023575)) (node (lf 1153058410315284696) (lf 9298059838636526469184) (lf 1153058410315284696) (lf 1153058410315284696))))) (node (node (node (node (lf 1138821) (lf 70926889558125) (lf 139651399532616) (lf 1138821)) (node (lf 1946361873) (lf 878307490654584856) (lf 8707610890496253411364) (lf 1946361873)) (node (lf 66524279136309) (lf 1116976278524887064) (lf 66524279136309) (lf 66524279136309)) (node (lf 761939) (lf 9150449838557864919070) (lf 761939) (lf 761939))) (node (node (lf 92919001325701) (lf 3211529) (lf 6125057697579801018376) (lf 92919001325701)) (node (lf 57728185999397) (lf 1144021519279570988) (lf 855777391849963562) (lf 57728185999397)) (node (lf 69823350956063) (lf 7600878297068635340824) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693605) (lf 136350717116456) (lf 7315693605) (lf 7315693605))) (node (node (lf 6420178585566483398790) (lf 3359035) (lf 6494001588452941152268) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 1144052854756982908) (lf 1099009158747635768) (lf 26941189316623)) (node (lf 1026937276495052932) (lf 954857684640038940) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 138554371817700) (lf 102266258800686) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 954862087049461892) (lf 3359091) (lf 8781451897892126474254) (lf 954862087049461892)) (node (lf 32439284441139) (lf 6715398548333900709904) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523123217) (lf 1135043453861691420) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104933028021) (lf 9150422830154240180278) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 2483101701) (lf 115457138711704186634747998) (lf 116009886015530) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 98966985670684) (lf 801730897383931940) (lf 88253503491431971867082756)) (node (lf 66524279021593) (lf 9371657641756916432920) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728667) (lf 9372080983420424912926) (lf 1728667) (lf 1728667))) (node (node (lf 2885787659) (lf 3375389) (lf 8781415865796572561416) (lf 2885787659)) (node (lf 792726454291169416) (lf 864791194952532022) (lf 1062946276330897456) (lf 792726454291169416)) (node (lf 106115691372719) (lf 7822284261949826400280) (lf 106115691372719) (lf 106115691372719)) (node (lf 7986798631) (lf 7822230229749414133804) (lf 7986798631) (lf 7986798631))) (node (node (lf 5435957257) (lf 3260741) (lf 7010555458514021908492) (lf 5435957257)) (node (lf 131404458762415) (lf 9371630615761105649680) (lf 9445831971600308535400) (lf 131404458762415)) (node (lf 57729796874249) (lf 837768490630152220) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773255855) (lf 9371846805035894243374) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12282159239) (lf 3473789) (lf 9002749779680795328532) (lf 12282159239)) (node (lf 1482805) (lf 9371756716550672252944) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 6715389548831227346974) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 138550679928886) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221666949) (lf 70927023841401) (lf 950373881993625642) (lf 13221666949)) (node (lf 56628540203047) (lf 136350381572124) (lf 8781713118765142343716) (lf 56628540203047)) (node (lf 12550824107) (lf 6862963498122637312024) (lf 12550824107) (lf 12550824107)) (node (lf 17248755921) (lf 6862999535715749363752) (lf 17248755921) (lf 17248755921))) (node (node (lf 80999653353768227677749252) (lf 3309861) (lf 8781505937789120135176) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 1116999922454822970) (lf 9445795912016963928112) (lf 8633859947400709554314)) (node (lf 7084410014100092207262) (lf 9298275989428408090648) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7047028777) (lf 109962706092076) (lf 7047028777) (lf 7047028777))) (node (node (lf 936845489248256140) (lf 3391829) (lf 9445588726642895208460) (lf 936845489248256140)) (node (lf 1450033) (lf 6346391609265000529936) (lf 1450033) (lf 1450033)) (node (lf 7969930299079227113608) (lf 1144014369366392860) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315726385) (lf 100067638165556) (lf 7315726385) (lf 7315726385))) (node (node (lf 972861642219094152) (lf 878296495001272336) (lf 7010555462912068419604) (lf 972861642219094152)) (node (lf 12148170917) (lf 7379562399781945344016) (lf 12148170917) (lf 12148170917)) (node (lf 581655) (lf 9150368773764572102686) (lf 581655) (lf 581655)) (node (lf 113643749955258445950943320) (lf 116560715481146) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 7305658333200028598407) (lf 17249050873) (lf 1071986467847127148) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 1134996726899245086) (lf 1044926379994841126) (lf 8486322024707295297670)) (node (lf 105565599989932) (lf 9150368770466037219352) (lf 105565599989932) (lf 105565599989932)) (node (lf 1925351) (lf 7822257249148155150376) (lf 1925351) (lf 1925351))) (node (node (lf 43433863667727) (lf 3244337) (lf 6051198665889813790732) (lf 43433863667727)) (node (lf 11611234469) (lf 954873085252239432) (lf 882809985133166648) (lf 11611234469)) (node (lf 565315) (lf 783718697226534940) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 98967723868206) (lf 7181262891) (lf 7181262891))) (node (node (lf 46732801187861) (lf 3195235) (lf 7010501416418004992014) (lf 46732801187861)) (node (lf 106114751783085) (lf 7084306408210998558736) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644900102929465358) (lf 13422362652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 9298023803242437673012) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563215) (lf 1116999919636250640) (lf 8707718968091217477652) (lf 2080563215)) (node (lf 93694038668630720082395158) (lf 9150539902853831098384) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901717) (lf 7600878300367170224158) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 136352327729216) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138823) (lf 14020102025499227553884) (lf 138552290541646) (lf 1138823)) (node (lf 10625612833327407104016) (lf 10201096216) (lf 6567806592340562624548) (lf 10625612833327407104016)) (node (lf 31339772715033) (lf 6346391613663047041048) (lf 31339772715033) (lf 31339772715033)) (node (lf 680011) (lf 9150485867354883948574) (lf 680011) (lf 680011))) (node (node (lf 110511187435657) (lf 3195149) (lf 6272640657369000624136) (lf 110511187435657)) (node (lf 57727649128457) (lf 11678277678) (lf 8707718980185845383210) (lf 57727649128457)) (node (lf 34638576082975) (lf 9371765728147973521432) (lf 34638576082975) (lf 34638576082975)) (node (lf 15906709733) (lf 9150539916047970631720) (lf 15906709733) (lf 15906709733))) (node (node (lf 7600842271574514024582) (lf 3522875) (lf 8560036924712169029644) (lf 7600842271574514024582)) (node (lf 61026184060943) (lf 6198790635077291409424) (lf 8707908142365311565886) (lf 61026184060943)) (node (lf 6912860231) (lf 810743593928343580) (lf 6912860231) (lf 6912860231)) (node (lf 1135037413930598572) (lf 9297996778346138517550) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3691192343) (lf 3408249) (lf 9003056021156922195982) (lf 3691192343)) (node (lf 92487031319406406334308386) (lf 95667175669776) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14027448465) (lf 6641584558137745408030) (lf 14027448465) (lf 14027448465)) (node (lf 134705544077493) (lf 105565330604086) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630618117) (lf 115457101795695841518534718) (lf 950356287794053132) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 102265520603164) (lf 855774093315080228) (lf 88255274414894044026257412)) (node (lf 94300641436780481642561560) (lf 6862945483724127797272) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1126020867216195738) (lf 6641611585233067819048) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 9597722763) (lf 3490077) (lf 7231916385199915925512) (lf 9597722763)) (node (lf 1044931881915957384) (lf 954863187500105782) (lf 8560145030894435418160) (lf 1044931881915957384)) (node (lf 140200686117039) (lf 109961363914776) (lf 140200686117039) (lf 140200686117039)) (node (lf 15638257863) (lf 7084369473998944649260) (lf 15638257863) (lf 15638257863))) (node (node (lf 79724190736521) (lf 3408201) (lf 9002803818478277361676) (lf 79724190736521)) (node (lf 131403384971431) (lf 783705503086903312) (lf 9445831974898843418734) (lf 131403384971431)) (node (lf 99135754527527676485861384) (lf 927840484519739420) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1144045712696787118) (lf 138550143057966) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1677910025) (lf 3383707) (lf 7010510426915794632724) (lf 1677910025)) (node (lf 29140480991253) (lf 100065222246416) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974708232082422267924) (lf 94568603549726) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130743) (lf 9298276005921082507318) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1006706695) (lf 70927023808577) (lf 1098994318964588586) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 139648916504604) (lf 9445831934216913190948) (lf 88859811120682653817520134)) (node (lf 138001528610987) (lf 7600833261072361553944) (lf 138001528610987) (lf 138001528610987)) (node (lf 17181671632) (lf 9150395800859894513704) (lf 17181671632) (lf 17181671632))) (node (node (lf 95117487743109) (lf 3227943) (lf 8781713103371979554824) (lf 95117487743109)) (node (lf 26941055131685) (lf 12886237248) (lf 882803388063350834) (lf 26941055131685)) (node (lf 9371810785588483047582) (lf 774706000279355420) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 136904835899593) (lf 136350985551916) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3422740499) (lf 3359063) (lf 9445831921022773657612) (lf 3422740499)) (node (lf 3288719401) (lf 6862900443329807499280) (lf 3288719401) (lf 3288719401)) (node (lf 8560262142083443753096) (lf 927843783054671900) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8657903665) (lf 9297978767246163886132) (lf 8657903665) (lf 8657903665))) (node (node (lf 2080612379) (lf 878300893047848976) (lf 9002803822876323872788) (lf 2080612379)) (node (lf 134702322573477) (lf 9298023783451228373008) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777863) (lf 6862999530218191224862) (lf 1777863) (lf 1777863)) (node (lf 113643749955258445145505848) (lf 9298086856935755857978) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 79790579942186610048679940) (lf 1157564759124410560) (lf 6493884492663606050824) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 810740302842593320) (lf 8781505954281794551846) (lf 22542605918217)) (node (lf 138550948823212) (lf 6862999526919656341528) (lf 138550948823212) (lf 138550948823212)) (node (lf 1990891) (lf 7379562412976084877352) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431691) (lf 3391797) (lf 7010429357724455305228) (lf 113809185431691)) (node (lf 11879686285) (lf 14228414548) (lf 1153025966801928248) (lf 11879686285)) (node (lf 1663171) (lf 900812289282998300) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 9297969756748374245422) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371656237060) (lf 3178857) (lf 747675607227482126) (lf 83418980840616371656237060)) (node (lf 106114751783057) (lf 9371702673355143708688) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912858267791) (lf 1135017065582231580) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306159669) (lf 9298059832039456702516) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 105014031999119) (lf 1135014318145765392) (lf 8707908119275567382548) (lf 105014031999119)) (node (lf 93696104730989123407757334) (lf 711652306021744664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 7084387480700872769566) (lf 8120901657) (lf 8120901657)) (node (lf 8389615675) (lf 9298086860234290741312) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1204363) (lf 16980599029) (lf 139652204838996) (lf 1204363)) (node (lf 417827) (lf 954870333587488792) (lf 9445498667844487168036) (lf 417827)) (node (lf 35737953542169) (lf 6862900447727854010392) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007643) (lf 136350046027806) (lf 1007643) (lf 1007643))) (node (node (lf 7379382255801213173892) (lf 3162383) (lf 7010510420318724866056) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 1135014320159031342) (lf 7010564485504485965872) (lf 128104447402149)) (node (lf 69823216672815) (lf 7600896311467144855576) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443613413) (lf 9372062974519473537064) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854093) (lf 3408193) (lf 6494019602851450667020) (lf 26939175854093)) (node (lf 61026049777679) (lf 6715299469142098378768) (lf 9445795919713545322558) (lf 61026049777679)) (node (lf 8486430125394151096454) (lf 900815587817930780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927759) (lf 7600923345159537033262) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268893331) (lf 3506553) (lf 6125057704176870785044) (lf 10268893331)) (node (lf 102816485367955) (lf 6715425569931664982032) (lf 102816485367955) (lf 102816485367955)) (node (lf 696403) (lf 7379454321087469649950) (lf 696403) (lf 696403)) (node (lf 9150688575524852891828) (lf 9371810780636921724982) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 9463472261) (lf 141304358887615) (lf 81370236256276) (lf 9463472261)) (node (lf 125906229436549) (lf 109964249595932) (lf 1098968476816965668) (lf 125906229436549)) (node (lf 11585104751532957909034) (lf 7600815246673852039192) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8389369885) (lf 7379481348182792060968) (lf 8389369885) (lf 8389369885))) (node (node (lf 10403045515) (lf 3473695) (lf 9002803816279254106120) (lf 10403045515)) (node (lf 32438747488267) (lf 1135014320695902262) (lf 9445615768031868780592) (lf 32438747488267)) (node (lf 140200551866551) (lf 136349643374616) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577781927) (lf 102266124582956) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 3539273) (lf 8781451896792614846476) (lf 114908697059465)) (node (lf 131404458746023) (lf 864770297587531792) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912455614601) (lf 1144013269854748700) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976881) (lf 9150539919346505515054) (lf 7449976881) (lf 7449976881))) (node (node (lf 3825410057) (lf 3506559) (lf 9445480644649884631060) (lf 3825410057)) (node (lf 64325255864357) (lf 9371765723749927010320) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 9297933719155262193694) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 105565599039546) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9597689991) (lf 8658067521) (lf 104459175182392) (lf 9597689991)) (node (lf 100616656707719) (lf 878301993499017246) (lf 7231916401692590342182) (lf 100616656707719)) (node (lf 16980123835) (lf 9371720692151699734552) (lf 16980123835) (lf 16980123835)) (node (lf 942183) (lf 7084369471799921393704) (lf 942183) (lf 942183))) (node (node (lf 94567664820362) (lf 3244331) (lf 6124958620587021942796) (lf 94567664820362)) (node (lf 59926403964965) (lf 954870336271843392) (lf 8707718984583891894322) (lf 59926403964965)) (node (lf 4362592305) (lf 864777994168942620) (lf 4362592305) (lf 4362592305)) (node (lf 1117020816129425576) (lf 9371873825534146887724) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12013707411) (lf 3490135) (lf 6567707501054132387854) (lf 12013707411)) (node (lf 35737416605713) (lf 7600770206279531741200) (lf 35737416605713) (lf 35737416605713)) (node (lf 12175328513094792527882) (lf 1144016568389681180) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380159482921353264) (lf 102266661453876) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 10671579275) (lf 878304191582781456) (lf 9002812830075578630164) (lf 10671579275)) (node (lf 16443154581) (lf 9298059812248247402512) (lf 16443154581) (lf 16443154581)) (node (lf 2023635) (lf 7822230222052832739358) (lf 2023635) (lf 2023635)) (node (lf 141303956283625) (lf 9372080998813587701818) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 79791760605869320014209028) (lf 3252619) (lf 9445372551661757775880) (lf 79791760605869320014209028)) (node (lf 57727649128487) (lf 13087604776) (lf 9445795906519405789222) (lf 57727649128487)) (node (lf 35738356244527) (lf 7600869289869380583448) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990819) (lf 9298023796645367906344) (lf 1990819) (lf 1990819))) (node (node (lf 96217938927759) (lf 3359031) (lf 6125057699778824273932) (lf 96217938927759)) (node (lf 130303739076749) (lf 16913031292) (lf 1071971067906097208) (lf 130303739076749)) (node (lf 97926681115941660810297348) (lf 1116985074618007580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846250155) (lf 100067235512366) (lf 16846250155) (lf 16846250155))) (node (node (lf 99516071190661) (lf 3244397) (lf 6567833601843698991118) (lf 99516071190661)) (node (lf 106114751733905) (lf 6862963493724590800912) (lf 106114751733905) (lf 106114751733905)) (node (lf 131405532684431) (lf 16643981340) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528306045013) (lf 138550545711156) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 104464276177038) (lf 734173610880778264) (lf 9003074038853966594068) (lf 104464276177038)) (node (lf 1107989974220161190) (lf 810731499300290584) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368537) (lf 7822257243650597011486) (lf 14564368537) (lf 14564368537)) (node (lf 17114833147) (lf 9371900858127027437632) (lf 17114833147) (lf 17114833147)))))))
set_option maxRecDepth 524288 in
private def p39976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12fca045483812e4daa4a7c5b5129e254c4d5896b132e26e44d887cf105e1cec4085481a6d2265aa3fc0890102009aa3ec7810fa551ee3d493f2a8f318240e6547787e651d62209473920251c64d58910a8df1fc4a02546d936e23fa9ccd39911fd51aea068994a8d3144c4abc9b712ae174aa33c6010ca124964938924a8cb26f44a4c98b1291518e3ff8844a8c31df43e9545f8f5a103c9a3545d8c7e516e3bd8814a8b32114a2bc5e703f55156439944ca8a70e3c9aa5451898a4d2aa27c865289b190c32a45bf830616faa25c5f30d961f5aa24c5cd0a69511e3db87e6a88b1a7412154438962510402f81fea88312c4a0c86c1287f0774013543d8bce50ee255934aa87319142df53318b464cc2a1bc1df03f1230e49388c2a86b07e4a19c13f03a150c64cd8902a85f26ac4d48816a7bf4f7c4da542d897250ae422863503f550a60238187284f007c07054259012131442554238b4616fa2ddc5a30b754f0e37893c2814f057c1d240a5814a003405354218d2e1b82a0fc7f71029507630581cca83710341f954198962505e0d681faa82b182c9f1541383be03cc0fc4907924e241aa08d3ef129d503e37b82cea81b26dc4da540b8f6e06b4a04c39b0801501e32487af091220c2a02c6490f5e128441853fb8bfa19049fd54038f5e12249f954018a3215529ffc9ab13514ff64d693f70b6925464a88815133626b29fdc8750ca924de4a789ab126d4fe630593e6a7ef266c4a853f5897a06b49a553f38c921fc442993db10624fc64d493ef935626e29f6c8090f6621ac2568844a7d7180c9f053e98c0621143138654a7cf06840e653e58d66210a9f1c1a5039923064b588c0916326ac45853e18c8621bc32a53df936e24729eec1a50f7e10029edc85327b31fc440a53d783424d2a9eac7b327a71e4c9e8c5fd0fcd1b060ef81fa846700f411946bf8d821afc2f453cf8dfa1cca9e6c80927971efc42247ed84461b043f653c9808e0382455c96b11554f1e023933f01b14f162f2854ea7871a5c3894139827203629e0c8290e2938de41283009c6338c471b84671c794e361b5938d11914eae1f586ad27554eee35c93baa77f20a438bc69f0e2d038e062863681bf037c00780e2a77b2da41078cf0a777019c13753b98bce073a469c219121224344d1898111a6233412982510cb6000411a53af844e4eba9dbc6a50f351e1e3e48786a76b0ca435c82a3271d4ece22484d4a763081460253af82be0f64995443384321a243e682310866242e46489a512154eb630386db0fd14eae10c8275063a094a9d4c00d030d14062778500a74f4cfc07048dd91ba231a498c96912614e9646b88c6a74713bc2d784fe823f02ac08f80cea74317ec2f4539f8d321b829cec04f0b72063a3f6c06d04d91f963f285d90fd94e6e0f281e3004d225e4d28896a73326dc4ca487990f2002a1cbc21b07d20e5a9cbc6ff0c6d4cde27786910b5e1402479c221009a4cda456c9a311e5222e44588aca72b20fc26853938256033a9c8c06d0bd1264635986e0925f1acc36f4881925e21ee4c089908a1f13cc287417382aa1d9410f8929125e21ec44088f3114e26441cc8789083605ca9c7c06704d54e364d288ec92df198c46a89a512dd235e4d188d290ff21fc46b42c385861bac4bac8e3110b198c4428974918b2604462457f89ea01a42bf86bb0a3d0b0e37582c2a7171bcc37a863691d7234c4d188eaa7130884353876d049200441d447df90461f7c3cd538784421a9c1ee8242a70b23cc4d18908a70713cc02886a90a154e0627980510d5214329bfc4f300a21aa428748dd9346237299bc3db049122764b4889ca66319042df492d932624b2995c76d07554c9e11080510d520912465c993119542b61038d0ca1531a3c01c8236a13f1c0406382d092e321fc4b886628e3319042fc865286030c0438ac7150cce1c6245dc9b71175045634d86dc8227044c00b8114a12f10ac20a842d186938d620c842f19111d063a08e3497df2eac5f7878517e11d063a093270e7a4cba768ced10f961f1c9884ed1a65a1f249814e358e824caa70bce350d9e3b423a0c7410e961cec99b4741a6621d0499a493b9276425c854830d215924ee49d909f0612426249dc319060e42d2444c2b7055e1a7436e48879332266c49046e78dce367c3668e168b9f26744cf8887111224ec45585350b9e070a9bec99d26f7262c49d53798c021664329537798461b2c6154da79bb61b2c6f046e78d9e1b2c6d346e58dce199437253758b4617e42f44337866e4dce37e87348ea74dcc3ac875326014dce956874d255d4dc69a8820126df077c0134557a25a0c3c88945518aae175c2a8536d8df61be431b536b8c1207429b4c9ab129d4d9e0ef80c8a6cb22244a553638a32161a9b0c5190b2a160a9afc809108d4d7684c90b3050642e29adc6fd05a51ce633886770ee21cd442547378e7219bc39b53598c1607429abc8c112d626fa9aac1d90881074e38086368393074c2ed81c8a6a7114406282d0a6a3069c0ee8200a69f0d04137534d8d321b729a5c1e103f54d26204847d268f0e3c1f95345871e0f229a1c5f708361f4a306c59f0b8e18342da5341a6864d047cd840d1ed94d0e6588c930812320a9a0c41f08263d5299fc0b9017a18da99ec67b0cce0134124533b82be0ea299cc2190465) (ReplayFast.packedGroup 6 0x26ac4ae48f7935623da3b3c9b70ecd257e4db895e921f26dc48748e7936e239a48dc91b12f924ce48d89328abf25a42af489192d2224248cc981123124364c0890c914f260445346639346198a43cc9a310f1227e4d1889e8ecf263c3b3466392da198a4b0c9730cc518864b3862092bf258c310495d92ca18822e9c95d0ba5256e4b085d292b3256c2e9494392be174a4a0c9590ba5157e4a1855e90fb25042af400b90fa002aa7ec6ab04af086c12b47df8d321f7aa7dc1a103f520d63248834a6871eb49a154bd8c1652f2053c227014d4cde01d9336a777088c9dd538f84464e3a995c22726554e261eb9388866f1af419b535b844a4d6a124c2210491091e11082468a0f13cc283450d89e614329a9c22526a505862d4816084870884121424584420912120c221048109b6111826c84df088c13742cb844a0b2a135c22304d509a6111826884cf088c13345c38b46170a2dec5a30b7917062d185c08ac713dc2b1450989e61422285c4f30a15147e27a851e85a7089416942cd844a0b32168c22505a10b3e11282ce8757089c1d543ad844e0eb21d4c22707510e9611383a4874f089c1d3533b844e4ceaa7cc1a526b152562599494a76b088c9da509f844a427aa7bc19f039553d63008654a9e7180c32a54c786ae531aa78c0ff29df078426081fca9db51ac3e954eb807e0272a74c4cb290d4f963de93e4a9cf1ffca0754e58bce0732a71c5190bd153860e681d102f651faa6fc5410bd14ff63c293fca9bb0d9c3b054db812e06849b553fd8b3e18fc9fe54d992a626c2a6bc1a5039d4ff640a816f27f95356a4087d4a9a703cc07c8026a91717dc31f948aa99b10643d687d2a98721dc32a54458f52213c3f8863f0efa26a440a48ff932e1f3a401c18329250e0e1c1860311fd0e0e7648e33288a200c47f83650bb21ffc1088c5b10ca180443086cd108a210c37283832591511630288fea7c3221c27150a58442511247fd44f10073b2447f8e33100642943018ec9100638cc47f93e1214b4294a61821118b6317c42b87a90c921fe424194cca9a3084462f48038c0a4f847648e33100610ac208841d1d763ac40d28a891516081c10981cd03a236f45c3817928fe077c4a554cf924a138aa66c365106253269ef84e290073b2410988031c66190ca268653109a3b6c3fc8483299226d64da89b7123a532e1b284e2a993192441888330f522e1c39085971db9200e47f8ebe9003200c4008680a98f093492d4939933624e245cc9271171531610982111631530e1088c4ea983084462d54bf8fae26544db8649136a20c247ac99311e94fbe3fc8649092a1ebc4184911a7de2442a5ec7b70fd552ee3fc849528a552ce0a881f9010202240ee936ea95721949ee5439883250ce3d687d68b7f17fc2df540f89964f2a9b1c10d26c516ce2cf85b2a7bb190c54148ff91fe081c76450a5885610a462d509593061d821c1c32f07053b3628985349d9717f4a1c4eb78f661f9a441c00b12d2220a6dcc4bf27b916fe3ca85be9b6717940e548ffa7d623fc6d98ea311fe36f47198eb70d9a36cc1b288651b82213421586431b72084c5a74db98c0a1ea49bc86531b6a162c2cb85f31b723b1e3eb87212966267275bc8ff1b66190c5418ea38422305a4a9c96b12a52a0e302865491ff4fac47f494580d2044249dd0d5212a09e48524903936e251247fc93b1c6623fc215841d08c63ac247fc93b1c663a8c0f08643042608449fa8c5b163231349bc87ad18a61b442f988ff269607f42ed819301ca03fc080944f0ca6312462b8c5f0b1612345418729120523fe9fa8c4d0f5a078423d84c50982317c624864910ae1f5c4ca89b711fe26d4541883503261ca40fc810118ad3a8e49d81e10c8638cc30281a127ae194ca27865503f211ec260858b109a0d9475582131d453aae0d094329d472e1c5bc86cd1716314632487a929752e06112940e927724ec9f58eca9277190c4028e33297a3144755893a9507127ca55493b95060784719820f1d6e4fd49a581fd1702176c0d5937901fe194c1338ec71d46050409f807512753ade54181e1041e4d2c0fe8b810bc203fc07986370e020b3a755d4bd18a210bc2fb864308f6131425e84c11d9a3adc75187a9032e09341fb88ff136e22a41078b8126f23b1c03a81c302ce118c75554bd8c8618149fa93d7289e194c32a8eb708f61304766858b109a1eb4751864906ae1b34a5dc7230ec220d4a5cd40d130550e62d19438a96f172c2e483f6a96b167c2f7816f0f0218f42da54b38ec226264c58988a963179c3f353dd87364f72a57c7b3108952b626293d6a8731e34a1c525da16a497413b92248b7f168c32285be929706840fc81d1039a03cc4a5535da4c20a649ae494b82f251fa481c649120a240c4b5899b129626ec2b7861b106d52ae12683f691d3262c47454a98b4616fa4d4c7d307ff0ffc4d454a7a7fe247aa52c5f70c7e167c0b4877b0b6a528ea4087d2a917167c0b4948aa94306140be8026a93f0784100549d8bca178c200494f8c76253a1ffc9ab132d0ff61fe85e707fd526e45b896b1361253e3f887a90b3e17bc3bd894ea9331fdca4bc77d10295126a2487cea92b1efca475493834a52462ff81cca91f219ca31548d8b3e522e3bd85b4a9131b2c3b053cd897e4f32089c5790225521e3149416a90b)) (q (ReplayFast.packedGroup 6 0x51d61c7849328ea5832b14c5970cad589e1028b26ac4321b4b1056258f5a1ea46a75623896a03fc0ff5621a8ae1954a16c5d90bb650b24cfc99f0fad587e32194f4ac3b18042cc8554a8af18a431384b928ae12e442254698c8e51a2b0dc85b2949586630085990cb1174e32385130ba553562f794d50b69585e08681fcac1b066cb0656158ac618dab09c0ef117f22fc0f956118e42557ab07c78523e55836249945eac1718844d856098b6a23ee47d83c89133232c44c560791f64d12b02c7ad0f523eeab01c5db0ca957963be95e48363056c0d856018ce21e7aaffc04d2b931a9c1245515aa2a128c24c8de6aa2b371424d8efa9153152424a84a11b8d1f56365898a8d6f1adc7c78fb909323c1235bc5491e2a124c6e74549893a124424f8e048a4f167c2a4894d12aa4da44ab888b132e070c29387d48c1b1ebc64945b78e42144ca8a45498b3e18342db8549038622a44458957134257222a4c5250a5a255c4ca87d48a7b152429e85e88d6b1adc35a85e8abfb1cc41a442ff8d460bfc12455fb8f521eb45df55f9a9b24f62afbc781175953b63f894ed106157d63d487ad192d241e48389c0abe717bc3bd863b2ac123ee4a988faabe3221446855ef892a517a665c7810efa332aaf6c5db03f557aea3593eeabd33d543bd8f56abcf50349f755e593525262af1c19728e70e3c24a87af297651cc1f955e1813606949b555df8fe2126ca8193f11061064645b891483170644008818aabbb106c6d755db8ef61f4aaecc6b904dd0e8e1d1839b0f41575e3019446abab4ffc40a55d38e4620d2ae8c35b0e461d8243ec97110f9573e3f893fc917f22fc2b855cd8ff2126441854eb80c653aaae5c4f70c6d558e3be9562ab93148c3ea55c78f0a507aae2c5e70401570e24c9548ab831ea43e955bf86e656f612d82b084bb097415755bb896e211275bc86b1d6d25864b0893109f956e61a087348db71b6c3f5472d92662342395c72d0e561a02adbc6a10a1556d601395b383be041c0fc55b1927a26c2ad7c7210fe25034ab688332b5b039423d81feab5726940e455a98a3e17a2ad3c605039956962d895a3a9021f3a4a0d3ff128156863fb895eab3f251c4dd953cab1324e44ac8535032656224cfc943133d56760cd946f2b371ebcaccc9591375565e34c934d2b2b19c43cd55938882245c4d9559190d23adaac7c76b0f35563620787d2ab172024425558980e2074228cc5190b01561e0d281d0ab0b1b3421287d8a887258c49c9442a77317649dc55838096142207ec0fd004d56060828109004d249e0338926aaff1b44a1c557d812a0722431c8630ffe55ee3d98842aaf302540e855778ae2048c3b04db38bae36caabac7af2a3555ce36c8680a89324e44b19448aae3179c0e8556f83420742ab6d40d12061fc4390882f0b9a15c2ab5c6f10e2555a603182b0aacf13e43b985baa9cf2194a735565899607eaab1c4270fa55586a5185b490235364408555f8c92065c3d78943137e20baaaec56b28ca20baaadc9a50571037605b80dcaab318ec0b587850b69555e3df84cb1095555636d86d90a15554e02f809eaaa3216c3f895458f525512aa7c4c52a95553604f8019030d552e4048844917f252445f55498e4620caaa3c5d10fa55516390882eaa87178c3f55541a81a24d2a9fc04701b154f62b5953b8c3620ba2e9c5d326f614d24ccc5f9133154e64dc93ff2a0554de2fb8427288954d63f887a9105d54ce2cf85550aa2144427c894126d216c2a98c01f030d54be1e983fcaa231a649a686710f314db60d495108afb4db42be8562a867106ca1954498ef61b2ca24552d816e03824c9c1af132554ae301886f0ca154a64b189390fae06fc29a552783724322a92d46d28bd548e2b89465106554862fc944ea6cb15ac3ad898da6ca2632a8fc1a7004d54763d4951b8fe220c2a8cc6330b11545e0fc81e109a14d3e30386db269e154aa8ac959137620daa89c6c30fd154461ce8160aa1f1a94285550d8a2615c23d1c7250ae11e763d186690f39542e4ab894c9107220c4b055098ff220c2a70c86529c1541e43293ccaa0b1a6c28555038c7e507aa80c25b0809510ea2187cea9ff1bf416846a980a21aa412454e18f7e518aa21c5cd0a6151063ff8842a7630e6c1fe534f8bc61fa2854c5bb284606142854e35809e142a628c723093e20d24dbc25b07f926ae3db87e8934b010402285bc934706bc4cdc0650bd126663208650932706a4013498f8bfe5382161c21d0585262e42a8c50930306b4a20497d835a510a0b9c3b502e510ce14784328b9f17d42e7494f90aa253a4b9c209276125b6204934484671a54119496b8c7e4f6a4b4c68d0a01259e2158e3492cb0864854425184360942493c223269d0e6610f839884ab086c12a425984360962129c21b04a50b1610e82c489fb13bc27e44ff89de13fa2dbc59f0b6d08c610c8230846f086411b456d8c8e15b22dac59f0b6916c62cf85b09063192441841f38c9607ca419c649106520be324882e906f192441b45718c8e15c22b5c6470ad515be323856e846b086411a422f843208ba48bc927122d23f649388fc8c4325ac310494392d6250a45bc96b116d24f64b5893c8017264c005492b934a24aa464c9a5119123964c588e4914b262c4524959933625624b1c99b133123e64cd88f892bb) (q (ReplayFast.packedGroup 6 0x8400e8afb2d7a2bb442d86cb0ef64cba543c70b150d435686a88750c064fec00a80250ce619acb9297272c321b8404a957d03a2063c1ef94b0ae4f291c10289eaae4b21d486a93fb0e2619f43358db10fca179c3d083df2b4d435650c8203148d24ee49d90d505320a4491e57238f6621ac6d856b9896e13b293dc721094222fa926c4f30cfa19ac2ff85bd0b76060c3cd51afa9b2204a408c77b10213b463058eb6949307142f44a1b82061ccc2c0481fa45e47ac1d891ae8e830a9c12247138c8613dc2d28025004207b422f81e70c6e207c43986431506292433c866b08d61c4c33994550bb2195c2cb924d0e6218049f586dd143617e43a084691da2080c5108a070f02287a926c6730ffe5ae44214ed194a229643908ed0942328843658a1095471c943908aa2a1ab435493d82772499292652489fd04122722524c203040a271250dca490406286ab25d64b26d5115622a8636ae4322e40f5571f8b4a13d4b8bc7bf2e2d5c764028636ae3744b48a182db22455c6630585a509ea1edcb8bc1a50bd15ad60d68404ac87181c36d52e1a5e649141d892e08de75ad438786f31085204631d88110b69423e84796432e2e48e41499092ae2f590c91357158c8216f2b89c0cd1b6d55ce2dc850c8c3f214ca03443f8986552a21ec43f0c3e10f236ac6d52ae51be635986f90d01206e1b197109027204c309881aae231c2c3af493381821bf449955eb8bee57aca19570f80961a84287570d89aa096c201570b979a124c5df57098d720a6c34e8245001a09aab83c4971b815c0616582cd001e5c02a75c14329d55c169ef8834ae0708941688679004d5c063338244adff1a740248244adfb152c05156fb85160b8c71956f98d3a0aacb7bc04304895ba615296e8adeb233c44880769ab335246ac84951b195bce1018a70ade3126c24a8df29133226411b56ef8d7209b2b6dd6db1c255bb66f48f9f2dd7126c7c5411f83d2047ab74c6b900c609b2b73c6eb05895b9649c8ecc9e7b1c8479e536d82f24db2b71c06704cd5b8602080a0adaf018c135560b80c61ae41354e438e461c84721411b8236015c03b46ed8dda1bbcb058818a74b4e94b6b56df891e12242418de69133226406756dd894212546fb56db89263f1ab6cc05904ad5b5e02d831f2da15b5671d8e4b09363652b69c1bf00ed5b463568254ad9f2c8cb66cb5904062cfab65c0c126b55b260dd8bf8ad8f1af49c7560f806a08ba6d8c60b0fd5174624c84a31b610fc60b7960e87df0fc42e883eead8b2e1c68896c3840a36f20d8c1c503615b060608335059d56e637886bd0af256e2b5fc035267124ce19e82ce912724cc44955e3881a578ab17c4b52c5d5af657c8af7004d5aee3d48855105d0cfe2f38843108a1af419f83f904dd5ae633c96772b761cc20fbc1f709d959f601f81372cf95ade1de83b3244148c6b5b83bd076648c2b5bd23b076e4b62b5ac6f10e1d5a7e03081c52d3d5ace2fe86450f1a16eaa8ec84f2a395ac638d85888a8f151c34d80450a195abe34b869f0fc55ab60ae80bf004d570e3fc95c2ad57019c3de56a9835a12c40ff54438be61b2ca2156a78bfe02240c081ca8db31b643f452fd8eca0e5a97dc0450d36151c28552aba5fa4aac3a792faad4b1b2c51f56a3ad46102c2068c42ad47320c20b8e56acb71ea4b2d56a186de1cca192c325059d590eb218275051a428ab21d0c704ee49ba84cc5210db942463668cf69ca31b2c728508fa1220a2c13f8297211d4246848829104f24262848d6432121385e71986cd1c2d5a7e02080a2ad3b079c31b569b87d210cab4cc6cd19e55a5e6aa9695819a2f12b47c7812d1d5a4e0668bb6ad234a74953843b25055a3ea5a816f12aa23f41e65295864a5a2a90fd2950762487ab46d09f0dfa4d4c31b568b8dfa0b32b41c085004d590e1429208ac1b0a9c120548f9bc2590c6f8528d83b658342499682a42f523c2ec9454a243448490b82df05ba44f290bd23105c24412890d28d242e0ba48905689803e063a919d2330836103c630523398c6109c773522fa45e5a2491983c123495a261df83bd23bd48be96d91db078648baa6ac78129a95a1e3518242ad0b011c0c75683920251c421e49278d7a249ab40c6410bf21952306c82d2bea1832a84c7a92a1159fe025967d816e036ab3dc04d0b8557b631495ed0b8159e602680510b7959de33986790e6959d633680130cfe061c3cd9422ace7199c39a47bd84de1ef435e884aace33dfc3858eacacdf185c2b5566d8e464aeaa9ec7210a2654f2b35c61b0ad559a60ff86330bca1622b33c9632895598e2fc86412cc21db499d9662accb1a7c3cd565f8b76597ca1156638f361a942de5661a84616ec0af965f809e061ab2ec84f0fe2596e3e9946b105d59662b08026acaf18cc1005655808e012c2de54d3ac8a534c9b7d64503fe07f40d5936eaca703d407d8026aca3022c041802685ff012417f564f816e0442b26c1e103f9592e2ed85e50aa55926172921aac8f19dc3cf55efa7de241caf7564583ba069c0fd5643871e3802b20c72d09f958fe0ed87f728e92416249819b2c1a076c48288c103e558f625581fcac77069ca1d56398fa60ffc40d5637a96a05bcb035635912225eab19d4bb12224fbab18c85b2645547e0d5951eac5f03fc0fe562d840638aab15c20f17e5) (ReplayFast.packedGroup 6 0x602e1fb87d104fe138a283c6a10a0d60263d69638b00f55cc9ef9748ab4b17bcad258058f52076c24d87f92f8e5cc44dc89bb28e2258c3e783b50881600e36687d0b0031c042b157ff891e5472bfec9632a8d5fee20a944aaff31b2c3b357f78cca1cd2bfac5f926613e163be8f849e9b109c20d8f4ca763096c9d857f38f5a2ecaab3c6cb1ec91f664b189390fb2559c29857f184b60ababf7c73f0ad55fb62cb8718afd71b2c7de57e982d62542bf3c8772d015f963f887f71f8d5f8e3d684150fa55f8634b86dcafbf096c1ba8344afbb19b433f879aab2b1994aca5593ab26507abedc66b0cfa1e6abd1c6652f455f66339867d0f865d6aafec2232bf95f5e33586730db95f5635a86dca7770abc9dd82b89f0b1dec7c257d38cda19d411182212fa31b7415855618bde5582be7c40507fa1eec1d557cd8a12141c9c180452f971a6c15c57c9884e106c7ab57c78f521fe424d94be888f0134123421f81320ada10ec21d043e111abe2c6670cd2202abe1c15f07555f0695797bfa4760b8c8a157ad8d965eb2bded3832e515eeeb9497b98ed21e6c33287c2af6f099c134806b0d7d5ed6a829383013d5ece2fc93312a1e5c52bd8c26b00d61002285c545134a142a98cd30b25661d3c982451b8a364e828cbd09f0c6d097698c81f1232d020e041825caa4f4224a9357af85720abc35c934caf5b0d6c4c557aba8d6512a728c6cd1ca154162a19504af5317bca4645738ae618dabd3c41b1eb15e9634b86dd2f4719bc38757a18ed6202abcfc5970ac55e7633386770f355e6e33b82d2af0b5e14b3257998ed6202c333958eae175c2c24d84a117615e5e43684b327955e5633386770f315e4e3fb87f11ce95e46980923b05224322844c1bb037e4222bc7c3fd080a06a41d5578da55e4c043a29308af170d8c95757898d4a012c2875787a3ce46ac1d891dcaf0b19a433b870eaa4f549c8f355a18c965682bc1c40f2bc95e0637b82cc81fb109caf240f781ee03f2bbfc6a7048d5df634f87988b0b040c2c2577b895a4d7abbcc9a7281a51ba04fc09f05715dde4b195c0aad31e748f5409faad2027abbac49b2a115dce11c82b0aee312b4aa5558d8f5a5632bb7c6a70f35591e3339646aedb12dc90b4093812608f4157576b857a110abb4c9a503955d9e1ff87d0aecb0d6423f872509c61d844c4892298930d641b08c48aec71b2cac457618d961b345b856df890e12047c952abadbe4aac70254018c021654a00575f86ca0d7c71954e186ca0d8471953b189764ec2a31c4c929c141be43294628b0f194c2eb8586a0d31eb43d48f9e9ed741a43be877b1ed541a67b787811ff9416e82d90690e8a41baafec675044a19ecafe575d84720ababadc4f50b4a17a2a7bc0d501ae009a1cfc5ff02f653da07dc32b064e212a037c0fb04c601ba0b0c39f02c144de89b85af21e505860cf8160ad0f17542f081cca9cb1764a72531bad0e090c353882aa1a3434498d829124915d66113822308055d5e2ef85a70756100a97cd31323da16bc97c406f8a3601ba955c481255515562aa854f0d36143abaac05f007e0282a3ec5ef28f95d4e4dc94710881292e5258a4d004d5d4651a8a33004d424636590909d8f1ea476341ef8f52240c0f7973c80ff060cabe407d80fa000403f47d18fa217243ec55a183b65682a80c1a52af120462f7881094bf13243df81a52a01297652e8a5f004d29be5378a71004d5d3e0d18087039537f63908dfcae9751342ec974aae9b13049a5560383fa07fc3149602ae971ffc26688448adb1ea424793f283df07bc2b6574986c2138aba3c6010b2a194aba2c48308fa353aba1c1ad098e07faba0c1030e5e161ab9fd4232e2a1dcc27c87d926fa14c2b4bd697179a12245d8496f92de0952b9ec649281a255c30c9730ae6f165c32985d70bb6160c31981f8adbb19d411182250cf61cc41a3569788fa120c5df52ab88fa120c6fa47538ea64aaab2ed6971d7d55b63d4965ca51b0e3c946547583b651d2a8ac8512ad915f6312857ca8671224b6e52fd876a4bf2628c7af18a1069e0d381f89153545441688a88ecf17dca1945a18b421d9a2afc4f10abd25ce1068972aae7215cb9b54eb8d4a55ca30fc7f10c3d0cfe15094ea836301ac19f406180c206c2192c6fd06495836021960cabaf21d4aeb55918c065642ab2c1ad2ac955662f89558846708641194969806e25a239cc76f0e71253e324894eae770684a1d57158bf25c52b9cc60528a957fe1f095feaa57190ca9557378ff2120cb985735834a569ab99c7212cd620cab98c7a9106159662c385850a3a59629d0c5a32741528e3bd94a30b615cbe31b857d818615f2a42c7bf290926a63d489a927b114ee032853b0a3d5cb60f081f8ae5706840e8941328fd5c9e2d284f50c161ecc2f44aad90e65a02543ca8715fd2aaeb938aab0ef62ab2b93c7810efa2c12a58c0950dc125463c28950a64b53642da495192a216d286ac9b920d74ffc9ec41b7ae4e435438994b110da19cc33c8a1b0e6219acb9286dd0c962bfc57d8aed16062bd436587a90be6163439085132aa241ac99289bb0c9e24e4ac489591d9a06dc50c57298bf219042dd4a1b89ee19e427a86730b2e286c2c1572589e613d4339866b0c0216642a6854f01321b7aa58c67d0ce619acb4096190f321b7457f8015004a)))) (q (q (ReplayFast.packedGroup 6 0x5236304818100a5101e1138223080d4df61b8814aa6f7123cb6f53318f2a5fd2837c4c315b3513c2ec906e933b1dccbfa495786ca1b34bf749379a7e05ac6c6422da94608b47f84929a6fa512a116d85f2946192c1168cab1fda18142cf877b0bde24a47f086cb126e3e5c0cd87ad0f9e265445d940d12ae51bc28885131fe63fac2cb97410ca63c74312849d0b06358c07281d703e524de365877b0c0a1f140d295011cf224dc32c88771ac626747b394b5290260c24cec5ef0ef618ec9f18db902c63efca4694d92a0524de302858b0b2e24dc7f549298ef618ec49498671f2d24a604b85990bde167c302864b03361eb4a9989290d865692494c0970f9e1b0c331d4830bca5872307c425288908b6c2f94a30c961c642cc859719563f847f586cb0be6144c998973f1ece08b47cb819b0f5a5634207899f132e186430795d4845b5cfc7b393310e3216647f085971fd6144c2f986cb15aa2b642c585f90b560694a8096a71cf2358cbd99585084a075c31f8163132e267445888f727fe4dec4c481eb079a204c40a85310a6a25a411682890e0e1fcc49487610e3e198ab9fc7190b323f842cb8feb0a2617cc365858b0c8217e403f8803030639e47cb84192e7d4cc62fc87730efa4cc40c18f66ab5719042fc81832b565ecac33c1a529055696ad2899509f2255c288854eb0cb032c0f55863873e009a350c6a10d3e16eac30c77d2b19617e101985eb04b163428980ef3049617ea518d62b0bb17dc20d87ad133d616ea4d8816b0b30dec0a5585792c61f3ac18c42530615046a8e94113065613e31d895094831c2c5205825892e1c9445f57ff8e0a5c6c17082e725051e8e28987a2afd318ecbf457a98116052aba7d46f2bb757544dc54c38e2a549aa51c06f29454ee643b96189b67017c013406f840e08340378b42822f1904a61406f80de5ffc4dc9369105a082c10384db0f8a5f9c08b8db302c660cc6be4db38c0a5ffc4dd89630f5255f49f198571afa35ce2f795da822f60ec606406f840e08345a198252f52081c037984f1ae6609430284db0f8a07b4abe98592c324de42cc80972e9e189432093b91b6658742a785550d36003c025814d10ee1b7c35985192b16130c08b5859840e5ea4c12957d30ae192cc2c8d832122351c3d68487033633e46b78d7d0be6512c2cf899f132a1444289946d1af60fdc2cb9741049a3482c2cd8252f6602240e44d73b04a5ea4103806f1ae6613e0b18183309d61562cc80970aaa1794a41584fb09e614620a8d46b09f351c3d695f31af935ce10397a9304a614430284db0f8a07b4abe984f30aa35ccb0c93790b32025cba786250c4e4ee46d9961d0a9e155434d800f0096054c0a688770dbe1acc28c884b065a045a6b9d857212235cac2bc42b082a33ca6b9d7ef09c6351c3bd89210f5a599c6b958558c0a1c64320971528461a94c29c50b0391614624084871a81613e103836519f161362f7863b0ef65f8c1ff941eaaff17ccabf57a9840e01bcc128d83100636e4bd48d7cb0971b2c60341e3805e08d20b0c1e302c1612621584151ccd611e1ac83691735611604a837b03a20ae415781a32bb1610e047984182fe0722c1fc77b283d5c36b868400b07b122c77d57a98ef618ec30293e302c65ea49fb89ad283e3552c1dc63b0ef615b2c1cc70b10251416b2a80da80a714144d296552cf2014ac1bc25b0f7e1324202583586d20d6458d406f80de081c69a58338c765ea2c18c6d10fa160be43b8a8280df528c3e284db00de5f9c3be82071b0635f431d856c926f18ec28985f3039a07440b180712f5224dc29a406f840e34d403794a3840e36024d1c58d0ec125beb40879d262501be03789a312dd29162f986cb0a26167c4cf496f840e25ba520c3ff102525be3be84210c96351c5208a451afa1eb4243819b0b3e17bc31d947d2c72528c4ca89a10d1a1c1ca368957124a0fdc1f9982f09c61ac402e839106ca25ba4d1d82500de268ac15cbb72c7e2f124d1c207041a2d0c38c858b0c8218149bc85970efa10846a38d6f1af6121c3ec89a2b053082c60458258416081c60457efa7c21f4252fc63b283d268e2898921128e26b427198212fde204a037c4210efa268c037825d89b611ca037c7c50f3a12fc037848b25e901be25f88090f8a1e741058207041a136c12e860118125c7c69081a5148611e45a182c706e216649bc80970c52054c0378459074253da12ec4bf25ea081c10584bf0f7e202442584df304a34843e28a5f0dca0974963c6cd0d963a0a12ec25d06624b1ac12c71b18d232dc39786cb304a32ea4d1c4210416081c10687190bf219042c5982930562484c1789a31aaa120427183651812348452f8cf8b05f122cc16c35909c560ae3ec8d6eb0531c642cc8b42934712fc4d18c08b04f166438c58258fa216342898995132e240c9ff856b0c36184440a5823816e054ac10c61b0c22525a4c6c761131a15c24d1c5f90e32168c3df81a5303e562c9ba86bb0a3e268c0e855478b96551ac0fc7bf034a562c2ba85e8b03b2d142ca8b40a76f16f49db9422b03726244d757fd8b965ff23ecc6cb0be6258c3ec85cd2895154627c8550b033058ca3c5817882a10842168c74b00b17cc3659804b02b1094c0156eb89425baac09c6cd0d9639dac08cba3081e2ecac07c239057160363df84bf2b15) (q (ReplayFast.packedGroup 6 0x764bb558ff8fee5daac7ec7f726a963eec7d98fd09ca4ad2c7ed2f731f7139c27592a6aa931fc4aa458f9a81e18d4ab2572fae5e212ac7bc3590fa963d61ed8302b17f1814c5f98948aef18140d687bf09965594a7498950d8218bc32985e90aee2512a04c7b7281101b6036826ab1e71dccac855938fee564ac78c7f7071e564a043c1a3010e4daac77d3df27dd63b632098eb934a5ecac1ec7f110a220ba4b0c499307913be2778960a74720fc1a187368a1b1a6c28644fd8a5613f2440c6050cb11e262d793a311021e223f6c7ed04da01ac2f453a5a74a08d2a8bd51709ad02e606c80b903f101be42e806eb1d3005c007809cb1cf1d941cc58e58d260f0c01c8234b1871a2411a48e387d2630a46dc2750469095646d88e304aa001416258e390a661f2a33c59928cd585e25a9616b1c312e490b456fa81a240c390856f03e25cca0c8c19103d55cae0d081d12e56637e09f81dd03f16376302894ab1b7017cb7058d9821a5d0a2c1c5970b05635e0d180f903f163560e4850b0e31634e17d96fea3c347841de83b725b947868f683b123c163460aa8170b19f09dc1449266b19b0f6499d479b8d321f6c3cd58cb8032007c08858c9ae422552b25c15d03cd143e04b837d0a1e16640a9450f812e4dac0d1819f0a1e5c94a7b450fb04e025c1be866d0cea004cc63850f012e1b7cb2558c78442088c15758c585720ac4031826eb187235c45696d90cbe0e62449c6870a5a01f444984fcb1831ea43d68f58b17f5ab40fd58bd820234dac5dc60b2d5b07440e6805f00825ab2c5cc0430d3a091ac5bce59242e396ac5ac0c1059562ce2d485a3031d62c633e80150756063ca728400aed317fc0c09768b15f1db41d354b3834252cab55c1db0336124c0f9444787c2111aae2c00f022152a6b9795c48f7b1ef4b5581ab040117ee2ff94a880a717ec02946ff8dfe0b422b7c903281a15bac56c86d2d0162ae30587e6b153016c1878254b14f488c91c827f24150eee8d383bb247d56a635f95a8b14b136cc0b9340b1471ebc1fb58a18dfe0b32c4fc6450ffe20aa92bd20726260ef492b589d82ba061ac4dc5a30b4e1e82c4cc48d2ba5625e0d09517312954ee26d8857045915be2b8856f0b9a54ea2c1c1012e6e189431485830bca07e2c4ac1a103fd624e24f824d24ed1a0e01586830a5a13f2c48c67104dd623e30581a529f250543db94bd288e4ebc156960b0805252e4a5988d83ba5caac45c60310d219524a8c78512a24fce2e493f2b1131c04167588780c60a841355885834a4dac048897cb107557430b9588af630ff433887bb2f615d2e0d287b72eb14dee432974aa5574dec955457d8c6615f2baac1372ea956262f995888a4f17d429355778b2255da93dc19b24f51bb637586ecaceb008cb3a55af90a256baa24c5ed28915676324959caa871db43d045d78bae550a245c48b171d544e3b99512b1031e14c1c46d58daa0ae2c3fc449080961f63f88816b0f716a42d383a8b0f31b1c4415733906a1734b9958778e423ceac3ace3d01de39eac39c37b0571020e1ba80829e9b3d3463c840f191161c624b8f8ab0df128ca8e55cb8b4a572ac01c42b300561b6365875ab0d31fdca30c70b102d25e62109460925724ac4bc58518ef61f3a424c7bf09662122bb1c6cd1ccd52063c094b529021f42ad1c3752b3f594c0a5553d899203ec202534da69a26e2a99d5a30b6908b6a9981ef045a192ca9e98510be63fb432186052956194c2cf8ff30b16165c3d48feb0a261c84bb1959eb0a307bc116864330bd54f6a9981ef045a19142ff98512a7a61a47cb94ab0e32103c7f9858b0b2e12843ec8feb128e26ec2899732aa7b08b40f7953330a217fc322950130d239e4a558719084a3fcc2c585970f521f647f58947137654f2c35c357131561a611681ef0c8a617e9bc8fe0b0a316fc7b346d18da210943eb4555839207442f28555009e153ac1ec7f9297d60c63669438afc3067c0bc81caae7b05a42da55a58026008c0c3553383de32ac10181ef1ac5170ea1185c30bf64e0a9a6d47108854bbe017868f046907be10381eea0bf4f94292d7e1269a20aa0f7c1ef2b4a17cc11698292956149421086430c0a540432995330b2e351c0cd87ad289626546c18d7b0a265cf2292c1ef30521814a808d3530a208b432198290c0a56940f794ab2a0254cc36580950a421f140f685bf2afa610c0bc81d10a12064c2f081a30a4a134c26b880506ea5634be98a47004d14962f9864b20be430c9778d830a4a1ea44cf57ef8c0a5402a75c04f29d55cfe210842d17fd55c620a842d1801121e243983caa1f1764ab848eb91d609420f7c20703dd4a1e2de950f2845161e0b194e483df33e4103973f2b4a161c11686430c0a194c2c5859703dd0b0e16182c706e24a1a0f7c42b0da217cc6c187a9091e52fc3eb861b132a35ec2f9851303dd5d06240848f1abd52fe3d494beae7f161ca55822cadbf144c2c6898c8b0f081c1058bf90416081cad2822d0c865b7c2f986d10856304c3d4848f0fae2654a0688350e361c8c3908bfd1816165c0818586adbf5694116820710ca14843e286e52e7e5b7c983573f8a424242b6fc42b085a2fe2aead3791add5696116864326f2081c6b7558d81ea4cfc0a5416182f20582ac2c0c3029554ce243848f1a9d528e20a84211a59) (ReplayFast.packedGroup 6 0x1ed43d8989d0d022004ccc59bf8ce21f04cdec3ab08015536020954cac6f1e04207963691f752d40b788faa51b139466b8d091a16341c1c7840f120a4a34185929c843f0dfc10f589f8f2a627ab03c78502d655642069606851749bc145925ab37717b42da59b98c4e622acdbc04f0a1166ce62f99b31a2966d61038dc0b367083c5c54ee5a7d63b92ccdd99b1a0d09a61c781db28ed099e13496e304ce19cc006936e83cf008401281e72b9553563d694d4b363080c6de59af841e2f92cd6c20f170553560b794d4b3572e1c1078c5ab353215476d54d58c7a5352ccfc167333d669e1028b18b34b0e0c68859a3970e084c68859a184063442ccfc1691d5d66761098b8698bb3174764999d0422344accec85f1d913176764885f18b9666e0b581671a1d66669c5882ab32f213454159959b7a081c6885993840e36facc8c20b1b79639e1da98e6b31f051c06f598d80964e9acc5c5ff0b75238e0aa88e2827302dc09c41738b5e00dc0b989688e83010c3a05989808a56dacc3cc09019a2c9ab1ac6d32c6a01eac6ecbe7019a35fac05cb390efa2d22aa3c3dd2b912c066c187772046136c5818b0127d6409442f980b2a8e4fd4cb38472b0171ddc811858316062c047d8980b0422330ccb38f8108126374cc3877720462c0c5808603040e388c07f821119860684c46d88d03f1661e80c84db1e72134439b872525e56376c05858320321ddc81194f11e720d6439284e3123a239c1088cc30342645c0728321049a3a4cc16c09526b1602e242847d1e7253c47ea47779b061ddc1038e228eef1ddcc055371ab024dc23e9d843004d1dde6c187d30db516860d09843328a07440e6859b010a05e4ada43918f5a1ddc1c885a08fa71f4c81286430c0a194c5818b012e551f4e6c187d32a8f084466147d38c7e217440698dd1f0210843be982d0fa63f547d894992a8e26b4749896330056376406806f1c462c0c580821331ba2faac16d0250efa10843e9806f1f624fd4711580b998608446c155478422084c66197ef17d51f4e1f295470fa63a4aaa3c80d00de388c42e9547305a3f52aa3c7ad10ba540c23e89a7135a26cca368963124a551cc05582d8f5a06849eb974d08f63ce41aa824d09c62474490946d12c6551c1fb47d39f621eb4406806f1c46068442e87d31faa4f5cba6847b1e72661c80785f32fc62684492982cb30f1814406806f1c46068431f885d09b61f1404d81cb02c65584bf3901e8fa71eb4406806f1c46068442e9503135a258c3e999450be6403a36dc21317d5181e30387b70db51cb63968232b30b21841165983a76a1f92b3dc5132a450146028967aaaaf559431a9556b30303fcba1597f8f6e182ca5e939f0fcd65f61bf80950295163e289858f0ae1548e3949522a9db1dec3d494ecb2f718149f3597989824f5acbbc1690b65552e43487b32a9565d64269680b2e703fca699655134a052ab97d451098a20242f3972f03f965c60f08636ae7b18f4b9e4053830a014acb7c8730cad65b630188750cb165ae3d988692a9d53ce43a94f2a9435284a1159698c8a18dacb3c60b129565960e494e50a9636c2a4dd49b03d5658e1bb84ecb2c3023c0e7595f893226e4a3899008d6b1a6435a86e0b2bb0684a0998df28fd656e1d683e2b2b31cbc42346fb8df6158acabc5790e6d6556caa8497093236aacaacd9b094639d2ca9c1a1317d111e3538446b2a32ddc42a88511d1e4fac5ba45418bd215040e853e98f664fa2ca7c22704460ff2ca6c009000a0fa41cc865f04ad5b4e09396d2b297215c3d488349097180c32c4631899a043442586310c6a16242f2820092570ed449559498f025582a3dc63b0ef651eaca3c80d00dd550e3db860b297a1f9c34c9542b28b026c9b5435786ae1c941905943833e05e4a0e59418f02109cab054dd8d9a5372c9fc5911d8d4c962f6863b264a60e2c91ce29324564f6113822508b164ee3658fa4b27306840fc57fd8e7e204aa92cbbd00de2d5230ac7f70efa10841c787ad2ffa1854a4b95e5134e172ca9257fd8f5a1104a3b97fd122564de3c298f0b26b5384764835d06c62dbac99c121216964c609090bab25f1e1480d592d9c523782c91d9231bc564ae8998127217564a606181109c5338a471587851c4d38a63be87811c51120624099291bce11fc6e2592988fa12146e35927a56e4aec39d92b8b24b048408e9076b2471dec6ef59218f7e17a24cdc1a31335121e9638e8f0d9e402a240c481090d502e055811d11330ba43478898a42b0b8490a4ffbaf2a1c5a5f7cbef28162f9228fcf6b20023fec3c28f6c80cb14fc032851e83c71a4c0f14349844608941a4507da0fa049c87055f79e1637242498efca8171decafb45738f5251f20fac1f50ae512f625e940ab23f1deca8194d9306506460668190b23b51acbba591b895a485a768cdb10d323b429c2c60b0f6606844348a830c46189c31485e92af615fc0fc492b886a4e14c7344ff805a1a1429685af09fe24ac36959198d1e0ba4b5f591783425cb2c8ac7b70801644e38d977ab22318fca30590f831647aac86d41529f201040c7590b8836512ab09c5132c2564269ff9868b20f182c0d287b72bae21d4b9a8a83110236c4a7c93af0c4614f434c86b508060a9437057b18f421db4bd85905af2e640e3138a82aea70e3cba993eeb203))) (q (ReplayFast.packedGroup 6 0x2e1a772c18b23d93b7676e8ee5338e249ab35c5130b1a1c84b3596ba9dbb3b944938edd3302664c94887a9060e515423485f916f631645f25993924e083c772c9271dba664ccc08b35060e0854764887308d25a046838ee50316109c8f65993924e335c104820b166a3b241bb88731d9531660b3863d3281249e76e8bfb124e3b2462c8b193302081c60b4c599dba2fecce589279dba2fec1838873095e664458c8927182e06b49fa846928aa59149f596811896062c2ec8c5b18b205bc3c0920726561002cc8c4af32c5249e76e8926a53709d49564eddae723b2476e820d253628b4515967b19ad4a6e76e973933953b7676e929b2f57273c4e68b4f2cf7131cca9529bae726604bf7838319ad3b76b9c83071dba08b4b3d4eddae723b241038b3486133b641848edd25354a46a628ec89dbb1f1475286431dba3154b9c86052fde4de476486531c66385c246858b30d5343e68785869dbb5eac5fd8b1925223b2476e8205182d3b764398ea50e4620b4321830709624fd476e8657189e655c24c9320af573a94b9c8ec90c0a190c2c386530b1663da94dced906125eac94d97391d924faccd157ab9db20c2494d967bae725fbc9f599a4a5374fac62d4d0f982e63dc2c1858d18ad0c662c998f686133b6468793eb061266442c38ea5091a0c1c39183189a1f3b641848ec908d23b6476488730b0e4facb4086491dca36dc0ca82031a22341c68787a90f02109c29343099d4a0c1c39183091dba3b24246858704224fac18c8d109dbb21cc258960286133a94184858b2a561c8c32183070b0e195c2c9858d10e63b242468319170e160c76e43198f5210b4bd5994a861303947528723105a190c183858727ea4facc5a967b1d9221cc258865732ae4c8494d849906120c6476192d325021b2c9da932cacf7161c1838215091a63dc7618b870ff2160cb3d8edcb1ef1234c7b4907920e506ac43c59f30b9506e0cb838f283562160c185c0874364341d09914aa7b1efca9e9886b0131e0429357f7899a5cce07f9894aad71e4cbfa5363a81a240c39085912e6536fe43a84ec950b026c9ac45879d9e36fc2c38a851d924d8c1098d0ca6c72a1476490ad1b6e536c5c14a85ae7636dc2aa8b83040a34322c3cecf1b7e4d8c686956b2fee3afc1029739060e161c320871927f64934ba3858b150a3b6476d8db71da60684c4287212b5e3ae44d384951222540c756945d8ee617ea2c3c2050b0e0814b9c8605060e3b6476d8db71daa3b4c3fb81a10b2256bc4d3945d2a063b5c3b9996d10ea0744a71c54b0fc9161eb9c8605060e1654ba388810c4621d476c8db71daa3b5c0d0991f0b0e538a2aad8270aa95fdebfb982717055fde5c185558c0a166404b8554aad721b4b10961933994d8e7678dbf1a1a4d8c764942784262e0a9b1d3790c8618a404b96191d924d8c6868207284e21a4a6d8dbca84f21dca7c8db7034207ec0fc80ff09a14d8e183822d29b636da973c47b32a53b4643a86051da23ada6dfcdbf18a94a862f7877b30114a46a628bfa9b7f36fc76482111a1947de0239427031136fe7678d0d1b7e31548fb8ed732da1664cd6528d866213b28fbd6211db61804a2a8ed9060e47dcaa895351da61c6c391859526c63a928fbc60128aa3b644dc936929163b54c1399ac9b7f36fc686519184122fea6dfcc55041e080c5a78dbf2c3221b46e04dbf8c0251545a78dbf2c32609c43a8dbb1b7a2e260b4894e860f2e2418399a897132e2476b4ee5b33e666a5c4cb8910a24fac76c4d13b3a22cd2493c20517f51496abc81b111110c1e183882d17123b5a183c85b060e3b62185c59711010c1e4168b89109a190c3ff8d131d92646cb9c94952eda485c7528525061658a4b40944d0bb25104234968b031613943e3882b315e0c1c49387570ea24b9c77291f6924f249c3a591d125423b960dd83b31895249e8e992c503761f3462d4307860e1d5c3a592ae8f8f1bc4bfb956a860f4a4418392ac861714946898ec92eda3a9490b94953236213477287c7289a1764a20968b25220c1c27292ac860f0c1c185926f124e46423e3cd131d925ce4b10882d17121f1c629cd113362316a3e3cee50c86344c76497392eda3a9490b9621109a1f1ca7a84e518a61d5c9594c53a42e11a4a4a991b315e4a343658c52ab9359e4ae44525905a2e2442687ff27ca190ca7a8524abbb083c5c355a9966a080c58c4ee5905a2e246898ec92c425ce4a4a8ee52b52669c5fd55a9b342106ca5dc2031a113b966de95dd182d36d66de86cb1b69344e4168b891a25314e6da820318a5344e42688611a224f74a604b89a9762e249f58ec910be344a62ed3912b512e26a5d8ec910be673c7728ec910be4fac5c48ec9109a664cb0c938518b9664e42f9992b3a3081c5a759cfa976672e1098ec8a97752ecce58edb109a588476899cd9a1a5c8e6db820517053b4642597231506189cabd93e9096e4f943d98ed12d025ce4b0c85970dc21cd4abe867707be1e82ce5cedb2c42672662a8d0d338f080c6db54bbab223b6a96fd2a309ca4b7a488c7af0ff252ec488883683a7074c22c59c58806582e152960a84d3066c13459c3895213b2ce0d20b076e49a2cddc63b337566664cd80a0b19b1db4c6653d1895e5b5a765c4af09d9200632285a32d661e3476587e527a213cc34d804f2b4a) (q (ReplayFast.packedGroup 6 0x11ec4b8990b18622e5c3638d209863087c25a8c3127d63cd2618c1b31dda2e6a4b8cf2927de26ec4b187af186212c425a84b908f625c47a187c5289641e40d097392b4e058c781507998e211a49194f439e8631bc9f58c709e875ce479b49719e524fbc4dc93ff1e5a087c25a863b2b8e61a4752897108ce2e324b8c47b1e523cb436394fe8e4f17b436598508d8f164c4dc93ff0c7661a44de8989129226ec49c94710ff219242f6859f03b263f4a81821d12ba205c22187650f0613c437480b5058a237c47089710abe145439386c72aee3b32796cc31096a3cca618cf29043e12d425c85f92d024feca2a884d18622e747a38f490be63cb46398f2f841e34aa796c4b1096a12e478487ad0342569c0c18d2b1df218fcbc14c31ad0221342fc945527f6190479484b1096a11ec3fc8c311e0e3d143d793ef0be61b2c4dd94bf12c6103c20d87cf1dee51746384c319e521fe4b4084e9109a4fec10f84b1096a11ec6188ef5896212d423d8f051e5a31bc0d095a70306349c6878ef49e5b12d410f8b99041e349a618d681109a1c642c585f90a4254742f987a90d9626eca5f896312721f3c3b997292fea13e4027853700e255bc6188c6300e62e3a618c41908365ed46184f29895612d47874ef39de62d9a789c18f001a5712786d12d220e0b5c8914f039e723cd479994111e6d3c06427841b29d93bce7798c309df70f74bbf4ef3841e33ba776cd29041e31c2722c84f2a3a1deca9c4d258306524254bc18327f10c261ed96f92dfe421c0f49078843f160c7968a97095612c425a84b908f6087c77d8f091e021fe44288721106626e44dd93ff12c60c2478284e72b510c269fd95d91e06346477385f127f9087e2c18f2d152e12ac25a84b908f60c2410f8d2510a23ce2692cd251c8a55d44dc936927fe3cd443a8eed2ab23ca2776c8752c323c34aec8eec9c8b3d1c79788752c3134960cb85f51a4a3ce42cf86490f5e55d44dd89590a263cc2692cd252aea26e49ff8e451e263cfcaf195d91de539169fd8f349a4b3d1c9fd8f42843f106c42d87ad294a087c7a184e72d01087e3d6841b10b652942fb819708f61fc4aba9537297e26e44dd86c30d9a1b2c9ff94311e526444c5184e91d4a092c69282b1043e08e47764d259c7e609c72243099a56346c42887af2aea0c244dc89bb1a2e4ffc4b195d91a4e17dc20d944b29da347cc138d24abb353cc31c846730d23a92796c4b509723ce479684b51e6e41ce25a93eb10aa3cd2796c4ab096a3c3c25a8f2d1e774fac79b4f2d8b061fe454b84b1096a3cb425c84b50e6e12c47828f451e7661dca2a887320e617ac300955f0a263caa796c47b0f5217dcb9889bb12c650c4ad488731e0e065c20d98310ece628ca258e490d86092c10f8f2cab53586477f97f91e4d2a5e25a8a9718d13ca6b4096191e512a5e25a8a99152e068430281d132ba139c44054ff896a3482a68c0ff29e258bcb118377298218bc0ef85db0bce1fb433786bd05a20d2aa60c0ff29e258bc1bb8345069a077ca7f47398e720ea2a5dc62929e54a469fd87a0a3230abcaec82b89d470684c164d0f83b22a3e3fc97528a471254184c7af120e4fba0f7ced906123a8c0f78d0d27d6161c2c1864326f20c1c2918a8f0c0a4a4468788652c423b7c76491911d831b2c9834d0f8b06148c9488a8f0c0a17ac2ed93eb0b0e343c76496231d4a3afc76d86cb060e258420d8c549a1f1eb48c88d0f1d823b12687c7ad08fa343ca685291a7d63b5a547d3eb1dae515476493eb289e42542c38415151e3b062448d0f8be60c1ca2586cb132a52fc481940d0ff259ac7604a8f8eee3b22291d3eb0b0e190ca788ad91d4a4b2476485230ca6162c76b98f70eed148e9648ec929e23a9456c93eb0b0e160c0f685db0c0a5cb407294c1060e2a3c1088d0e83df3a8c18481ef1db234342919291259351542ed943aa523148c56c858727d6190c76492c925221814cbc86531d4a162c10998f717152b662628ad88a474fac29194bb1d920e0c204841523223ac45458a89295618140d098bf03a20734c2184d1298b02140bc9437804e5604a1b54bbae7266ac207841b08d2312a291c58727d65314b1088732e72515484a96810bd666ac291820f060e313c62f84952975148e1838b7f17162c645f284950c921fe49f781970b3e18f4a5f89b9137e250c9b4852332ed53162c393eb060e3b2496485f3298a084ca558b7f17165a5ca5dc7f928c71b2ca5f52c9b33a3b228c8c413082a316a84ac7af0f5a3b8a82fc2131a113a8e0f78eb89a271c8484a430986123b649f581ef060e344c6d78ebb045a5ce4a5d8c4c9a273b6418493eb1b6e3b5c2c38643060e08b443997392c525a0462a86cb0336192c1838ed31daa144cc4343099db20c24b9c8ec9151b344c10689278426335a184c30919ae305c1078b4e861356a4102919083df3b641848927151a3b6ca4a88650ffe503c7518ec90f8a3a94321830706b2161c29086cb1dbe4b240f783869dbf1ffc82f4ea39d92335ca558ea29dbb1b2cbb24a8f9dbe0d6436587252dbd2a365478a8d292a3b249f59994951f539c546d3eb1dc5249ea318d15151a2a3c4938edd098e6604ca994c49dbb518c68a99b5124f518c764973918be080c1078dc133022e2a184ced90612249c76e93eb1a22080c1078db73302) (ReplayFast.packedGroup 6 0x190cb8e44c38986552a41ac72110b220d2514c63b247d036e06d8a7114fe079c5148213147128a653f8a290426517253fc1e713be28a44e282111391036e5388afb13d629fcb1081e701b62964569820f2e76289a06dc1e715ea1c84564860328aa19ac33c870f32da166c00a802101b619ccb10873110ea0074b9d943d2c86117404e8a8722a2049c86b4a7f947a278c0f38ac51452083c5074a7195f629c453f8b032c422b6a53fc6031e5e4fac0f38af50cf219cc416873115b62bfc5648ab5095621d4390885129e24c8424f8a9894e32bec538882d0c064fac7978aff156a54e48fd84891382249452382111432532c53f4a7196062bec0f38ac929e229c28fdcb030c3e2ad2776c7210f5e20ba579c6cf1d991f7616384c3101219f401284610fb910fe3d9843e95df0ddcce14a718f6659dca124a3f83c258f2514c021003a645ccbc81108fbb0ea422c41e78fba079c57d49fd8ff255120f3c1e70fba27f4514843910b6215451f8a55265a296251fc855087228fc9968b02947f215442d8a2316225884b794a29909a1814b9c8a8315de216c53849fd83ce28a43ee8a3f09e6005401289fd15f128feb9c8f4315f128a65148a19147e57145234a3f948e2bfc00a85ab004a28a40c481e70fba10e457a86790ce621cc99687311dda2846beb8af302d2289c5088a3e95e747ec90286cb0e422bca996c643265928a60f3973914522bfa538c1b714e128a60f38af529fe522452c894f02c606dcad381a1145153fe3bd87f72a06269ca06954516065226b109598a8af4fc440b532db1c256a2584c4b929f52bbe314945728325a5a576cab3307d29ae3bd88fe83cf1f740f3972514d52ace1ff8d7294d729ac5234a9b84262f92535cadb042627aa526c85929fd28fe390932c94430dec23a44f5835a60da0f3c7dd15b62bd42798015004a2bb427a81e713fb5c54b9483df030d079e0f38a2110c227f41088a1893fb5a944fe8a55149a10b43bd976714bd079e51088612fae10e43238015004a008400e86430ffe21940f3940f14d628fcb5289fd2ea2144c8368a6f832e6172535c86510c208445088a0b082a4c1a52ec4f3002a0094b8a97290f2a061a510ca2114a113d6a558b091e862bec27a85a50c0a5c5ca558a5d15e22accc268aee94bb13d42d286052e2e52ac00a8025004200742c685f30d9629bc52e8a4b15721054103976514d62a6c2668213312a03fc5f24a6f8d96163427a85a50c0a5c5ca558015004a008400e8a55157e1054103976514de2a7c2668213312a03fc4fb4a5d8c0a00540128021003a1fdc3bd863b11fe1e943d6806f2eb6068452e4aed8fba2bec56d8af5160655cc3d48721137626f44b1898929122bb2b5ec211144d5a5e0d097d8a9132184a2584e10b1a5222584c85f10c22c22a2ed45d13f9576607f99389443084451055cb88fe5daa8c9d19313c557160b4991eab531ffc0f35061a0c2267aacdc85504595246b8a95ff2e5148be0ed9824a327283c1078a3c91ff20549ff88fea31f0d04088481f881a0e3c8ed43bb903e48bc1da83b9077545ee8c7919307d245ea93bd27707d24bca3eec7dd29222b6aabbd96511015246a48860310ea2a0c44086292aee56660db8a68aaef008400e94fb034255bc25a81f9027e0442a48ca1915ea52443ee8adb20f255dc523820f13d555de43a86030c8e00540128021003a53cca2a96190c522bfc53496bd15da5064b10859f0be2144c55a8b0310a25042a48c7dd036e283c1018a3ca46708344e447dd8fba29a4796c207148d1f769198f2d0fb948fe3c294029e5b120c23e923f0f6652447968a0a8fbb48cc50c8af50cf219cca4887310fb9532e20894ca8fbb52449f595392e321f7455a553990b2217c58847dda7d62bfca9c8721148e4fbc4dc93ff1382249430581a12eb6084c31f98e32aee138c3a793110fba4c0aabbc41113d629fe7518a7eaa73524458154ff89064e82a48c1a12e4d517610a89c8a823065cacd93eea7431fe43908832a47f2b040d68f3ea467084452351238422293283cc4f3002a0094b8a97290f26061a79fc7b71e7d3cb63018f2ca0e720148394f418f263d02839c1e12b953d0e320924c9e8317fcc42481fa45e207c1d983b7247d3cfe301975a85570aacc5c4f3b893247c2797c7b71e5b06b4bad4f2ba20e448c16f91429e533fe43928f249e07595406e4ef5884a109c6234e418c8a16ea687c45f08ba1c524b8c0cd17d514be02683db048104be097852f00f921f617795468ecf65145b345158a26145443e421f896a25c430094551e6e25c430094551a1e1f1410f84b1096a12e423d8ef52d0213a4720876718e63cbc5ce4767ad02213438c8c690ece3bfa720c7190c020684ab78d250a7e1514bdd93a08ecf54744dd943112c6065c2fb841b26861d9cc1898a30ee61b0c12597290a8a0adc7204ef5896a12e479c8d0f1e5212d423d8f331c8a34824b8c971096a3c9a687c9711e5212d425c8f391a1e3c0c7958f3f10a23bd2795d3fb1e653c0e78193fb27d63d02687c4b512e2343c79d8f039e563d14776c60128a9343e31d84b9096a3ca479c84b108f6214477f9575137234849ff8d0f30d23bbc2338ea492e312d425c8f3912e212d44288f3720e625c2618c5132b3125c625884b51dfe3ca49f789bb12c61ebc796821f096a))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc23582ef05e20b54002831d015a46f439f91ba815b0b5417882ef08d60bcc23382ed000a0c74056920f0e7e4842056c2f1015a446c17882f30e7e4462056c2ed08ce0bcc09581e9015a49f40588b3902e212e410f8d3f062e1ca4c5e917882e349f493a83150e5d02c61de9270815b07a4095846708ba11ac17782d5057605c423d84b9096200241e183bd0e2662bc9394009807225946978d3d113234fc46687f7001202b40588649114e110c0ba89150b3e18ec310417183d204ac01c82ed08ce117417782d52c8a23c41d2871312ca34bc39788991a5a23340048491114e49ac0dd81708e270ef4ce0431da412443c93191b301a700d40f491b324b60ef40dd89651a7a2ffc46681a127f207344538d3b0bfe05dc3ce877b24c90016176846705e6117417882d5000a034c18e84b9043e12d425884e70e2647648ea873d23a51c4e26d8713063e242c46981e9226644b4870896504ea06ec06088cd05a6243433b8431074e0fa4895490b876e0f0c1de929d315e4aca469c7231a7d1c4e89a92b103d20ef40dd997b17fd0c76069800505da119c22e82f12c8a0c7489a91d503d24aec47892b1077a0fac696431dac8a034c00282ed08ce0bcc22e82ef05e20b5426d88f1074a242c18e912f254e4a7c0f483bd0e250c7618e8a07225a0ef41f582750376234c2184a0783d2281c46388d727564a74505c3ed076e34b2503ca0704ea4abc94e83b712c9281e01c822f323248c2485d1cf239a43cc8e593ab04ea00d41d888d5119208ba069c00505da119c22e82ef05e248ac88191a303d2034cb22922524460fac47883a52d6e34b2478c1ad2f9d034e176846708ba0bbc10f84b509620c7c911916901820b4c33b83a724425adc389400585da119c179845d05de0bc416a8005060a0c3418880d3248a493c273875124a9034e23382f308ba0bbc17882d509b609cc06984b109ce23c41d283a7003e5e6a478c67922a247f4984923125d207a4389c3e91a5919e6139868f0cf243ec8a2913f00720ef41f481bb2672242c218467984e600d4c8c88c7119e235c456889d0ea24bb48f09311240a653433c40d3a29a47c498e812b006a64640f488cf113a034a33ec13f1691001626d821f2c8a19f4002871322a247f409581e90e5e0ef4984471384e6136c389812b271a6462389c68f04e6136c87d914d00724ce4466890d228a0ef41f581bb0861001613996450d5a1c4c002873f112f09cc8f790f902565afc1b5869311de47fc43f932b04a60fb48ee400584e600e41179339077a1a3c8a1812b06d623bc476887f112e5b4400286788e271ab446388c911ae23b4129836b07ca04ac39f83a5227a0fb48a5467d843e07b4389867d0e7e46ac885812b03d21cbe68b8b3901fe0d32389c4db235a4434095871306d609ec91e4713825607a426d88f1118a085c0dd923c8cfb19f439f91aa8cfb1cfc91d923107824cac928467983d24e4a339ccf1049a34b2335c85f091a5522318c72f0c61178e39781a1099a043431882010bc6546227bc08d29a506de305956e81b7063c01381a3131d01beccb822c802b005403781b7040e2b6a037c1b7147a13dc00a80db00de295227bc01509ee19ac3398713147919ce00a80db0e260814575959b13c519ae00a80db040e136ccc2923289ef2b2433c867320de513c432873503cf1764a2041b7836e005606d87c503ce2bd400a8679004a19cc5348aff09ee28e433e8ad3140e190c52e8acb031219aca7a8a108cd72bfc0f384f7141a28e450388730cd5281e27b81e701b629a457f867d15a628e45068ad1140e2e245654a0783ce13dc06d8a6915fe19f45698a39141a54dc55384f30fbb5c541ef97288cfb28e450696210cd7084456244f794d24fd457a80db14d22bfc50785db03c213dc3e2866b0cfa588458187dd144627dc1078a548fbb286400a8025004200743ee8ac12ea22e2455c47dd8bee00540128021003a106c3ee8a5914961c843bd956c8fbb106c3d6961b15f119f633587dd15fe464a335c7dd15ea036c5348aff141e179c0f084f729e259dca128aa315b61f1400a867d004a19ac79687990312116c5558a1f261e282c2078a06943f2aac98781bb24051f7606d8aff153e29a40f084f70fba2ac426d87c510ee13cc00a867d004a19acb408189143e1e6497c4a1fa246287a3eeca69141e179c0f084f70cf219cc33584c52b1607f439a870f0fba0cc454384df89be137427092b889bf4abc26f92f09563217442b8b10941f29a4a288a0e953f10b420a8a0a941f29a40f084f715fe036c3e297d90bd617e454f943b2696283c5738ab115be2bac23d8f00956b16342b84a9f81b61f1453497d90bf218042f581e109ee2bfc57a974d269611ec54f885d156a2ae45058ac1085a53b255ac47b09b62ad420a885d002a0094010801d29da287c1088a4a953f191c5118b05157e2a7cb028af11622167c0cb87290a2625644dd994a95ff29a406d87c503422b24797860515fd3cbe53494ad1593079c56445bd928e26ecb3543e18b760f842de4f2da876176c57d8b0388b61702555c45f155517062798015004a061cbed85c095ff4fd4bec4afb8c8a41ca55acaeb2d7a296253fca7f28492aceaa78a7f8bce5142538c77b10ba1ea4559896a94231cc442a8a1081b7036c53481b71e5a2b6a27bc4f70b4a) (ReplayFast.packedGroup 6 0xf3c1fe8271264e09fc13893870dc21b7c29087c502e209ec13e828b050a4734140908485174acc14090be850b1d941458281255e0a14954428ba17642dc142c68b0f1109f694e8281216109ee138938704f609f418490cb218a430c84385af1ab105c61458285052649c48da926924da49cc3458170850b429c850909b050a4202145d25f2366496493282858d2205c213fc27f050a4d7414a829321450a1613f909d24b60a5c937427f85160a1413e827f218d0a1614590b3050a4ab2145c27b05060a0485c4273851609ccc53827b0506489a145c31505160a1c1479260862b482c9048295241909ce139827925350076112964500425c0c165801d02124dba177c6370bc207ea121c005006609c41d7824104860eec23b882310520bbc1d7824309da087c25a98b505965a2c05d800b019e0c1c8f04021844a003c01080c126dd090e112824305960b4425a86772c8a0eaa121c017001e007c01089810749090612182410cce003c16842f3800a13ac177c4e501a605d6c5a82cb03be07f2069c3232c05024e3be992e8067001401980d3316a0c8c060964502125c0c16886670cde024c0ba4259847a0f8a11bcc8d18123274b198cc28127024c23b821b90e613b2049c4ed10ea08f404997d082eb001406980c105a21bdc3378667006662d40868015064603fc49980e5044a38ccb1084ed109a21d443999531d1e1b7c23b821b07fa0f4cbfa823702ea0964107863f186e311c61f9869134e1644a8a42599a0633ec67e872106c61dec9684237909a2c5c5b68b3316ea57145f2421b84362c5c5ba8b6b08361c2cbc6421b82ea0d8c385992724c6474c95783eb037630d210bc85b259d05d6622820f1a0105c63b28788823f5e54cad40f18c1202440e540d3806600140fe86290c5e18d40ef968d05960d3427596028067001426d84e5043e12d425884e72f020b34c5a82cb2d16199c33b800f003e077c05d83ad03f20684019800b10fa092423480d301e2047c183817125020c5c8be417186220c3c8cd40d382e2034c931417182e249f418b917882e30c441879198823f03c4173811f06220c3c875411fa2360c5c86f40f181a646cc933910f24b649940f481bb101e3042069c0f1063e4ac48ea92d3254a034c96840f1a2ba46248c0917f230e034e0dd815507d21f2449540338066033e06782e505d2443c89a831f21c1033e067926325960c7c8c240cf85c64464188915080670c1c8f080ad00664b3c188933280674784347803323b24b4c8c48039274902b60b891be80670c4433c400b801602b4019830724260c4492a40ada41248ac18f916880670b9c87f83112219002e914920f061e45ca004c14f2dfa052a002c22505de117423382ed000a1c6c083800b0012033c019935b002e003c00f802103be26041d2936f03f211ec25c821f09ce02c42ed85e703420ac43f580ad01a6395c74f8e6519fe244473840d381a60c3c8b691750f9a45c2069d22d24461f3491340ad849a629c0dd827b2d6e31d2019c2ed08ce117417782f105aa08940f684db060a0b2425a97432c8a034c019910304f6441a019c03303d202b48b4827b22d9034e1d280d3006607a4056916922de45ac09583ed146a2cec67996510295034e8849103220a05d486e40cf8012002c22e800505da119c17982ef05e20b5408384db019e0cec10f84b109ce02c49ad82b1003e0e9406981e90ce60edc1de890b061e462a069c0d321c6439487690e9076e5a6a069c30f0aae44ac48591312d3644e2067c039020e08940f684db2c8a07f40ff862903be176c0d081ad26b60e9418280cf01a603c4897912b07da0edc63a8aa51a5a06e40b4936f20ee26947a940f184e604941b588ef119621fc99c865b3151034e87390e307da0edc63a81bb21c9033e01c81e9015a033c139812b06d623bc46599192c1e0edc8c640cfa306282c8bf40ad823a02ac02d80cf01e2227c44a40098016117400282ed08ce0bcc23582ef05e20b540049209221e034c9314009820e07b426d800921fe459c095803303d2047c44d88c5042e06ec9054009820e0024b2281ff035a0e9438981ff035a068401c80ad03d22ffc0dd9271281645da056d113222a44440dd83e718e9002608382bb08f60cec25c84b109ce02c49ad82b1003e077c1d281f90e26176c2f381a10fd602b40b880092226445c3e696a2801304ac0f4800919e20a1c9384171807249fc88e917d03d2502a056cf591eaa34b47ab884f03d24472005c00505da119c179845d05de0bc416a800b236602b48cf400b820e136c005833b043e12c427380b126b6007c1d2821b061e45648b0916522be05c48b1421ba346472c8e691d923a205c61f483b10865002e10d810703da136cb2281fd03fe077c0d6935b074a0c140b890f32346474c8ae91cf239600d4347811d0156016c1f680f11142228c465887f123208dc12c84a507261984005417189b605c48d490ef22b2469409580ab00b60fb407888a110fe094413d91a682e309cc0b890f721ea436c0bac3ed024a016c475836a82e309cc095803506d623bc46593393232196c44b4107867a5b2a058c6b3067612e49e740ad800a0bcc22e82f105aa136c87891bb025600d434791b5050e4ce4464874f0ea223b48dc91bf06d61acc2738305236e4d6c9b98313020e456a002c2ed08ce)) (q (ReplayFast.packedGroup 6 0x1e2d386990fbe626c82c846510520c1c17490528003092c0008007075e0ec418d82f30892411a003c2750b4600a44678891000e1a5434786930d124134829905720a25c3c2a39035206200d402c812700f201dc29081bd29d640f2003c0010b4e16a400383e507d2411c22483ac800f055c81a8029008a413401e88cf1122231c45688d7000209d41258229072e0d0c003903100b25b6412886ad20aa04cc81d830f208a139417b83870232051c02d4133a06241340998253061a4112129d0310c5e0d3c1578253022615e439b9565025a2daa129d031209a17742ea904f0a9e14ac0988b708267046409d805b80f214ac827400786860cbc8228007061e04cc09b903a800f094c128865f000e016c1cc903b208e089c48541338bbe178418783112076415402f890b2c9e15e4bac904f026627621a1c30504a60944356805b20aa0d0c81d432f89ca0bdc0a182ad07020c1419782530d5a41521cbc24b0bbe178482886ab29fa5b64129805b20620c1481d890b026e5d6453c82b1061b1394118c2f7070d055e0148045209a00f446788cd10f6229c46388ad11ae000413a8157046105de2d185a900820f640c741579262055c82b830d208e05dc81e81bb03d263420bbc04107be62ca0acc1b30f8a10d20abc47b049640bc2ce85df0bc205dc81e83970806411c1f498e70eca4bf40ab800702b210e412b82510d5a1ac418285010d5e41542d68943122a110c3fb878720b2139c9ca43978b4e16a422483d1075505de0dd81e90b5e05da186c5a70b5211241e983aa846300a4022904d007a233c4488275072e40c2022c8d11236233c44882750b4616a41189035006a01141f5903100b2049c4758077061a40f21f5c5a70b46151c82886ab07d6413c28485210da61d543a687c50f964164829905710425df2284c5a30a110fae2d185450a110e5e02c96d2808b01140279031207a016409388ea8463234448d88cf112209d42d1804b072e413c11890510a8e14348188521005e01640df807a872f012c2d1950520a25e2428486ab20ae14843e586d28463168cb87874d20a500a613a85a30c46175401488db046200f401a82d5209a40d4b87905305ca4114cc78652805309d42d18396800309d412585a30bbe1784202831b000223544648029072f1a543478693209a414c82b970f206a583c16a93c08053000446c890d11aa23242ef85e10496101418d904b07d609d42d185a911b600a401c903d09ba10c4186c1b3031100062ef85e10496101418d904b07d609d42d1830d115a231c00094fd04ae414432d88db007a00bc82685472061000613a85a30002016446d98c320621a54828854720990c6e1d783b130f6411a186d04b275641541f582750c5e18b431586230baa0e5c12996d9060a0c3418d9031208a40ec09e82ef0226194a1cbd04b07d6177c2f0824b080a09d4317862d0c56188c32f8911208e0e641cb800704a20c3424c847f092e411448c84eb108a0bbc6fa49198c5e17840fd8de892231aac828865b20960fac2ef85e10496101413a85a70b520eb41d483d107a6116c230903d20ae6394467893112220944182830d0636411481d8387023204f447590309223168c02c90310a8e4cdc826490b807e16942d480b71b6523be2ea863691d709dc01783bd037a5bd446d48d391c62232465d7ff2e360b6494948c5affe4aba451c8a305c60b9c16c921c9147228488582d7224d228616d82e52201111e9c184470b75227e4498ff2913710ac20a8d9891331a7cc4d48978cca199c399489590b2217c816457b8bba15ec31b48938eee408a43fc85d2be51f366c787851b151ed61038ddc821f006400f810e8f371a643cf445790fe25fa22ac45708a91da6786876924460b6490c476985c60b74941474785f20e1a39ec73d152a0d6c4f1473d86b20da44e9472f816e04ec2bc8067231d1ca624095f68c2b217430a47138062224a19dc8610675014601e8050823700ac08d46f78c7e638a36fc85513f91b4642a95448d1b1254488468b89b6661233cc5f132ed19ce2fc98ec89fb1a3427e466190b26262179c5a905e509ee34a827a8c4321a49f44609827659fa2c7c5f12e7915f642795348aaf1da43cd44bf94360052252c1012e6d10ce315857c818f031cc0043ed818e62221c9c335271e19bcb60434daa0261121a0c8551d8d0cf62f79532867710ac4ab431f897e607a18ec85b28910c5e2f986d0862b17dcab1430990ba25e2179c5e12ead0a5e42e949685172184c0142858c76571a13fc85d304109f624796ea84f700f42804243905e51942c7424187d24b92035c26f00d64e4211fc7472ff908ce35c82a527a25ba20b8c7b50d7236c2069c1a12d4e534a067c03f01b902c60de807a80a31a54b2082328067134410f84d880170d04b634009999e083c6c74005806609c4002805105e609cc00580ad01620b2c00b800f0176504c0d08008816312d4a6040ad81fe62d2005c05100660bcc139824304e2001400584e700420b44333866f10ea1b7a005c27304e213b410f84b501625e04c5a82cb03be02ec0fc800b0342033cc748307319e41fc056830f21810146121803304e20014b809387264e090425a8021003a0b440148043047e1bdc028817109d6034a0b8c66f04e213b413f827b02e10146af6805084f721ac36f41718cde) (q (ReplayFast.packedGroup 6 0x4e24823403180b2000482095ff207a00b42d193810d5214841d783d70162234c8234029807a000482085a30bbe175482b8051005209c414d82a92086412482887e90d0a1f2c9bf90510d5640c402c8001208217742ea904d0aa600c429686d312ee25ec46b889104ae01ec20683e91eea0f548234029800241040269057206217742ef85d5264e091482690490d3a41443f485530f960a640144051a09200f4818903d005a000482085a30bc217540de81cf00a209c414d82a92086414402c86ab0d0a1f2c27f904d27021484b1a4051807a40c40de8001208218b431585a30bba177c993904d0b5e3104140829920864144b8493b5065603ec82a8589199a1c84662403d80024104153803d0a5e000417a9040807b000482082f5207a4124000904100860a9c2d185df0baa1d04b7c93270d4e414482690570fd216bc3e58e970506410cb43803c808f05240a283028003000482440458b46016a01ec5a50b52088c03180270c5e18ac19f809d027a032201cc7850efa3b82003ceb10ef63aba000c001208618bc31685a30b52177c2f08007007200f417b804507a2011c82381390312014407d83272096100422c820107ce4aacb76862309d62a0a028c0450b4616a401e8047031200e417b8139000e0f7c82b83d10c5e18b42ef85e100a2116c27584e503f24164c55904b108a10043e486b680a300f4022804700720bdc2d185a903120e1c2f085d502860742022c03d0072188c2ea8045028e194a022c001208600e401e9687207a06ec19f9031008a08c431185d509d61952022c62f0bc20ca4193903b03f2412c09084dd03e22c541bb8c20807b00e400380450bc2175481a8035007a40c4146805120a2630c467889100aa40f40e781bd206a046c81d903d03d2049c09780571625015682890310bbe17842ea83df20ae1fa43e580552076074409381bf025e2cac02bc141209d014601e9031051a40d401a8039000e01140009043276a40ec02b80ab00a201560df811a80a30864446888f119208d40f1865d20ae21e41e983df208e055481e403d8072001c0009043044618bc316862b0b4a168c2d485df0bc2018c150803d051e414435c93b50a8e5ba413580c9209a54f4193802720960804200804107a60e6c81e90570b5e168c7e7901f0936387201ec0390002410c00382a100c6088c317862b0b4a16a401e83df0082009c02893b50191014682b85df0baa41443f487cb1d1d00f681a903d2d0e07a4b644039808a00048219045050e138401e903505c604acb0788c911da0dac182803900a241443a787570e8a1d64829905920aa413c35e95b90de240ec3998313107e412a01cd045206a0b8c095828709c20114b0788c911da0dac18288cf1122233448680350002410c81881bf007210c403b86b907ca0154137403da08a138414380070b4617742f085d5007a40c40e881bf025a01e461c84671c660b94829970f00fa413482885530a5a30ea03cd031005e4114143804504520ae403e905325de0b9446780791122015403b407d8002410c35c802f008a168cb878697209a1a5411a88cd119e2434448843700fa1f1484c4079850e08a411788cd11922434476843106d60f941829190807b41142708287000e0004821822300c6242c81d8125007a01e415290510e9e1d5c8298e3720b101e62d285a91c66119ca7b8b6e807b4114000904304461694031803f050e001c02282290b4e168c16a82e520a65c3c826803d0d2a08d4466890d02621ae434b80790d02152c378904f0e924152098d04509c24144098813303665a1c21b83df0f96415a099c03f0bba1754051809d028a1532098c1310266026406f4133807e188c2ea809f028a194a098c09501bd01e603186b9054a5ba434b80a30dc60f940ac405b8a4214b4ac1904c80a31ae4822903505c608a42d182a50a8e38cc82683030d2e1b8429080508073414482290350452168c81882b902525bec03e83030a4214b4283904c805314b4742400780b640f40dd805b2d0e000482180392062018c02d903d008a169c2d185a90bbe1784640802905420cfc6199035051e414435c85472dd209ac82683270b5e100482b8007075500a60228001208600e48189045050e30cc152905100f200a405bc74f20a500e602d903d008a000482185a30bc21754038828d037a073c6198c810072415cc7285af119e413444880790546411405b9035025201f429097cc816f168c025850d2a0a1484827813100f901e682b85df0baa41443f487cb190500e602285d500b6178403881cf207a06f41468c330072000482182290052414c97788cf1262224403c9035016e40ec02b812100ed02de8298071044618b431585a50b5217742ea8067016e009c025904d09fa413c397870302664ed482885530a5a31ea099c5a70b4a168c15c86d50f3501e6022828d0052414c97788cf1122016c81e81bd0002410c11480cb05d2046c756903b060601e49da86a520a21d2cc4d882320b101e68268695008a40d401a828d046a233c4988001208608a482982e90d063ab482893b50605016e2d1818b0bc217542d4818f00820742022c5a7075e0ef41df83b1207a415c82397c300b640d40039051051e016c81a85a72f8616a49ce8177209a0114818405b808e62ca022c02920a6001c828852d05d20142014c8291131) (ReplayFast.packedGroup 6 0x1e6cdc807883e3055c3c887e280f304cc0e7863f00f220243f7862703e23f147ad877d10b620544d889ad12a6258ca5a8fc3046237dc4048fc50bf2202431a86270caa559441d8f8b29f64d0c64c42319f8a080c64c820500de2f020f8c1f11012073c313962102e6375c1018c7683e304cc0e7862702e618fc40487ef03e21df442d88151362254ca5a82312c4262b46ff42319012080cc568ca083e320246519621040638020e7c177039e189c4368a8303e2622c60741f18266216c0f8422fb15a1e720f8c17710da189c54181cf17fe04cc4048c032c422fdcb1f8c01109212cc3be87c50ffe62b43ce9323092e07c45fe928d2339086643588070ffe575c0979290839f66e40998079100e1ffc40481cf1a5e34c469d886d2c42336411787bf09660864217978f19e2096c68b84972d021e7469c877b2c61086603c81cf1a6221b409987ff315a086469d422f839e01e4698886d1a7604cc3ff8d2d083662b410ccd390ef61e7442d9312839f05dcb1081ce83c7221412a41cf8ffe06f43ce81b3031604cc0e784270efa47ac0b58d7c839f04cc3ff81bd0f3a06cc0c5817710121fbc6c587cd19d218ec0b595590be25fa49fb8477135a20641048b4706fa1d448eb41bdb15a05da0aac16b1acd050e213816b0f0247aa094c129288d04ce0a187ff02660554608880900f235ac4369621027233ac1048b4882671ffc0a18155182220246ae80791ad604cc313883b096612dc25c8d4d1a5233accdc8d8f120a082407786571692165c6c341558c4e2a0c3ff814300f221b46b541438c6a05540a18b0902ef1ffc4048472828705543138a8302aa1ffc03c81770286189c434900100de06361028bd682ef1ffc3138e1102e721b454141578d361a642dd415582e60554436884902b2055c09987ff0c4e622cc56818b0f3a05dc213840d1f6d05de0b382031c5247aa0b9c15902ae01e43ff82031c2105663ff88092c4211ca0abc155026601e43ff8cb302ae588461641578ffe202465287ef0c4e21b44248c9528ea622c66741558c4e1ffc41c8155150633020aac83902aa21043ff8809027211ca0aac8390ffe2024313865508e650b40a3c20f04062d8a099c0790ffe3dbc09996211bc504ce3ff8d3d02661ffc03c8f6f028721b4c81413989da0df423b413384063212098c20d167104be3d986032b2204a634c87ea8237081c70f40fb8416303a05bc5f9276d02c62ff93b6813b18fc0ec949b2a0501f61038e0280f70844616407990121ffc12e4059812a0dd415c40579a1a016402b8e33082201e42c38521060e081c6db9979270a01ec5bf8b8b08fa4fbc4e0892529c2138a03dc05900ae38cc2c38521060e07bc1038db7270a5ccc23d94cb123a503430f8eda80f308342c3852100f24e14493407980ae0164baf8e33082207bc18382131a2a1224a64957480b30164106805920be0694ba58f3f2cf6249a03bc4bb2811016ead78d1280b342b402c8eb9330236da02cd7ab16f9015e6868057040e36da02bc1ef03423a8c9ac941d00820214a1381a1283a65e402b880d09b60ebc23840578342015c0fc8a2b021a0054ac081791a0d015e0ae81df145a28ac01340558ba25c1c7624051867262d2022c335316900f66848d150942335a01dc6230ca900c615882731c6500b646e96e68057233c44e80d080530a74b6b40018b460004820802b00525be4155854705f60bf41ee83db079e413481a905320ae412481e90470d2205ca014c001208200ac0189057007601548269051005241142d185df0baa41243f482950f9600b401e83db207a16bc5f28e97012a06ec664402d80024104018905720a241243e58029208a0a542ea85df0fd200b481a86a320a60b9c747823b1dad00f60009041005600c482b905120921f2c2ea85df0fd2010c123829d00b6411c1da8f7c8063169c2d185df0baa1a9c1ee8030807700b481a802902564112018c7a10f3e208c3f5402d800241040158029208a0884485903b007a049400090410056010c17d954720ae414402a904d0d0e168c1d783db079e412481e90470f9616bc01d876517ca1e240a28529209d00ae8249031000241042f085d5006240f40e781bd005641440168057206a012417d8051008a551c63d83c120ad015e016802b20a200048208029208a015c35482fd016d015e0149045206204a4015905100024104018903d037a0a4c389904c805b00ac828903100024104018903d037a17542f081cf0b46177c1ee90570fd21f2c02b8cc8805740c40009041006240f40de85d50bc2073c0149045052600b481a802b053e30f202bc5af26fe4132018c5a30b5217842ea804d07b600c2015d04300b200ac014904502520a4c0de8077111a015c02d90470766238a02dc5a70b52177c2f083ab30fe0ea202bc029208a0a4c0009041075e0f3c4719046805b0004820869d206200a482282930bbe17842ea804905f6634c12488f3053e0ebc1e7903d039e410c2019047005a06f4471805907d222344848c4d00ee0d7c2184055800241042d1937e807b00a4822800120820bfc01e905280a3168c2ee85d526fe154a01ec74f20a100c60e8818c8053000482082f5000241040149387007a40c40009041005257fc81e802d04e20a6c15490432092414402c86ab0062413429680b1111a235c12b83e507d2)))) (q (q (ReplayFast.packedGroup 6 0x1fac3f386990f4219c433b96a1315e13f422444ff96d239346cb872301ce45ea27ece53099f1c8c970444996ee340c1028daa82b310c40ac84490f6e1274caa81af10891276b2281ad03fe23c4cdf938e82b338ec0ac8e39311e3bca0acc4950926392c6ca8159295d11c6caa96d48893112424c84911cd1112672e849f1ce910dea7d84358c522a0a218c7b300f221121f8c3f1086230521f8c3f108622c5a1f8c20907e110c6218820904062cca218cb4d041e33521f8c20517f10fae3108e5b10a24fac72c43e990aa216cc5b43d990d201e49f2429387b20a34149922687b34ab4144923887af03aca9143d58ca6195c3018876879f103ca2243cb922e25521e4d47131f90eaec7f870b121e269c40c432b9ca60cac6808e731b52399cb1b819b081e3a64a398207040619047508e7f02e63112195c32b1cba366c67a885b040e39ac31f840f0f5a1df41d598ad1cde05bcab043abaf265d3c73a432b865633cc6cc863f040630d442d9499134e26c4a0689532eea52d47348e630c8205ccca38e5e86571df4b1f840f071e335447d8da532ea58fc207877d071e23ec6d2864103b218fc3d695e52c66564c2fb8dab08fa30540b98d9c84330e9cc57876f315504e6c658f1280675fbc09c803304320a06bf780950c0a55e41bf957d0346067c1d6919084331814bf78139012a55bc26741cf8fb226b209cc605079204e49f59455043104e61e482812fde02543028139039e55e478783ab09da55f40c981a3109a46441ed832b1e123d246e98f472c7e3be2195c8a91dfe1fe49f789bb28623bbca2f975303b6373a0e7d7ef079204e40e7957d012a0a049ac81a323220f6c23941cf839e0cac6e782071a4d0cae0e78dcd2a76651c7a441cf9b923c847918f25109e08b209cc2812fde025430281392afa07440d183db232104e631083c92fde073c4368138839f0cac1e581cf04590cae1958dc71b9237146e88dcf0c2a370a1e5cd27040e3c8205fc62f2c964cfc05f814a879302541d9c6052add0a0630283b329f66254314828087670dfc1d993eb04310ece1bf8a20875b0134c5683db031d0eae43a8ed1006613b21cbc6132cb50e060d081ca86d7087ca7d435fb07a52e43ad43439012116219fc8a324524a2416e91328673317420142cf89ca485a0f2c2cf07da0b340f28636865f4d4c8cb432b89021ca41958491093a37da195d8711bd10c9e193832b24360b84884432b85d20b7c8924327a296490c16e9296863733cc2158d4a86233cac17082e924310c3e2ef94a8861b10741aa84e285f35ca471a97f485470304088429b853630e484b8c4285370a6c72f841b1cf90a6e20990971cc90a46344829126710a060a08652845f190cba342199e6a3c743458dcc839f073c430885b1e45073e790885f1e8906f63cb94228267165c2c240abae52140c2cd407982ee01e43ff880908ee0dbc43696b880f305dc0de80790966653a03cc0ab037a05dc0e78079140a588414d4079815606f4ad282210cda089c0bb81cf026601e440387ff043216ac3d083ba84330864426822f315a2872117c22702ce207cb408ab68433076431f821902ce0884113886d23c246c210cca0314122874248899d31e106f605581bd03160be40bb8079039e04cc313822f0432080c1408c912c7e622c66442818c4e05bc15194f30502324a151c16f0f0a1fbc0154219840612cc3ff886d04321e74151816f18da332424b877d2c610a8e1518c6d1992125c3be91f285471e141f89207092e216c637422f815606f417c8177039e01e409982a3045e588410c8c29185605bc140422f82ee0a8c05581bd03160be411781cf0266201c3ff816710da588410c88491c521e7490391d710b61d443ab8a6d23fe47e434b86f8854702ac0de818b05f205dc0e780791012201c1d387ff2c4266e415142ff860600c217cc1772c4202ac0bb81cf0266189c18682ff10b60be2186c0ab02ee01e40e7813310da189c63e820331165a046f095c51bbd0bfe10182fe85f353cc641422f815605dc0e7813300f2201c3ff88090c4e0d3c0ac847709d60be427282f705da0df41bc82f5035e0e9c188830f1012201c1d387ff08ee0b540558177039e04cc03c831b061a0c9c19592df101e08bc971432b87620ed41179246864f202440383a7246e4b541dc822f25e90c6e779832706360e3c631820f171d0c6e94592d92276203c37581e9015e4b6c16291db11be062c49685ab0b7225a496b431186220c4c1868ef306364b74193c40b0846318a18dc43b243d0c4ec7d924907624b92188c299311653d46e18d97014a1b9418690d0861f0a6417f430d892e12445aa820f183906be40388090f7e5e3c42486bd04d600640d799bc85ff216cc458de085fb1b34141422f8ffe189cc45822e85e717e4b2f42a981ba0034b2742a38f3a38a41518c2b185258dc60e42a382ce477c8f58427291d0a6e1018a5a8533080c1028b1c852b083c5a9428f841e2d82141d7672a0502ae313817302ed00ae0ec863f071e124c10284411226245448788f9116e23044d383cb079207acb558819006a0ba420580ab00566462140c85b323d09d692083b32469095e130840484ab5a040c5425382de059c6574251801e54c2124c20f17650916b67820f040a308211dce0f046b08145ea4231aede5ef20f8c5fd03e1) (q (ReplayFast.packedGroup 6 0x1264a9146858a261c840ca849b03b648bc31a88bf1e6a26e44dd80e5095e51c449c844300ea0aecbef8e8e8d074fec32e93f51c3e32fc1018d7e8d03128c07795228cbf4fec38c85972029197638c859727f6609cb40884d0b160c5c80a87f10e423eb48058cbf0f5e144c2fa865baaba185caaf4317955a4fec18b90208c6b126c9d040758bea01d457943178e32165c2c59681109a62b455686410bf2609c812900d202e1ea42de89630fb20c5c213840f1d223304a808fae8c5b364c717820319a518ae315902b0e4a3d22315c7231e79177e0638636867f0cfcbfa86732f5d0cfe32085f90b460cfc00889a52f5e0bca19fd429030e627419f815f09ce114c0e983ea8bbb5ca433b876b07d515eeb3c84472efe170a1d4d5792afa067c0c080da874b19b4bee82f8870317e4bc286a105f10c46302838084f701a42ee86370af664a2129c72d04f500e61d483a530f61dc4cb840078072001a0aac25302aa301216ec31125263cac16e923a8ba3168cb2a93a68b7302ec9e445af8c4a18a406445ada732506a2d3c7811b19038600f80e0815f02bc8d145a58b4665a2119c0130046063a0acc233080503162348547018a05620e3c1c7316629222a3c4691a69141e0b7863d319252d227fc6cb290113f6ac0936e892f1e0419e4449b302534407f97a8874f096c4784341834a26dc12d97cf080a057ca72421b89fa141a0acd73918f9031610d846903660314101820f28aa2d4c2ed8448818b086c23480c5292a219c0d982031baa190c55693eb29ea062c6ef8de11b4e3b7c0b4841b23c903162a3821b08d20e9c062834f09d6080c6f2864327d653d432b8de102b2376a062c30508be11ac1a0909f05966284062864311de51521d3c497093237921a0c547057a11a41a981b3250606ec556818b2381086e2a3845f08d611a4c70973927d6086c10f84b509ca0af41d394550bf2176c0c5855306a647040dd928284370d0410d43a797fe321c6308c8303b21ea442a854c86834facb9c854708be11ac23484eb06820d3cc70864328aa17e4b018657031662d40a083a70cae162ca7a8c8718c231ec64184990fa90e9e1d384ff1a7e16761078bae89ff0af424c859d09fd0e9e68b820f17190d06275834f2c8a638422f846b08d20ddc1b985a511e2190ca2a94f52c06195c2ed85eb0dca029408683310b1607ec31a931b074e24ec1a08c870e4231fa1a0c5a7041e34b469f8d3b1a6e424420b83408b4f2eac5d78ba92ec210bc1a045a589d60ca4b01459d83764a3a2c4c589037206ec8554589a10606fc8e140b9807e033c05c4529914614a22c2c1d90a99154e16598b50a9f03140fc454d8ff20af424c934d2b99151e22f84691ebd150624a84a11bad14be32286a92b923902170c52f05b20b848e9452fa1e60b6c87c452b91962312294c33f05d314a417492148a53440c16f911e8a1b143477484951dcd143624c849f1e95141e283922481c3004407040af893a0b6c8d5402d815e00b4c8c4509b16618da13ad1e104ea46c21dec3b125d50ede28483bd239a0edc94e43bd877a0ec48e54509a4465adc8d14507a5720b7c9424503801e5a221e1c2e724750efe92b83c3077e0f048d843c3a3da0f0c92044ff857a12648e244fd89fa490c16b929689fb0b6cb2442e5a54e4bc41729236853f0a7c85244cf8c16511a25cc2df23a512768e391c105ca4682238d1cd23ce0b6c8e144499a6a31f477782032c4637721f5c251313a58521f4c6b92dae0fa20f3c1e728990fa60d294f926d61b921ddc7bf035a1014005d557001607fa1bcc183039109063658e86821f119c087837d06f22dcc1208da0821f043c274836f06fa0de4b4083bb11022a0c0d086050c52569c0fc81d10272010402f859501410eee1dd810f097212c4255837d06f20fa41f58c37041e33d21f5c37906fa043c25584b109720eec1f4821f08f60fac5fc8c47186a1c8c34643eb841e33cc68187af0e461fe4483883687d365445b68b7716d6148c58b43bb86f2394a1d3d3bd18650cae4c1875e84cf1df43f887232d7618fc86a4241840a33e20d7c7f121aa5cc2087c4eb021d05662c587d4821f0dbc1be8379069e0b5422e82f508d6043c0ac849d048206bc238826706563a7c42d8ea08657214442a8e9c835f06bc9e54267b1f6492418983bf077a4c8c9d791f484832da467882051b2d056626d8159074e29dc7268e5707d2393c19584912c8a099cc7d9279074a09021d3d6810f3a0e9c1958e8e874f5a04b228437074a062c1dd41599c62391c7248e39081e1df442d896e821f11ac22e836f06f20b5426d843102b2043c7188e4919de38ec7258e3910a258ca0acc7b72d02180caeb81292f61043e1bc837d06de1174235815908620bd41f585d90bce177c3d897b7074e13f422496811096043c0c584cf1b2e30cc1018cf0899f133c1dd88970f41043e22495a703a201040c78019021e02842ca873709fe390c97044fda97607ea1f5c37906fa0dbc22e846b02b210c417a84fd0a065a0428383eb1cb639a47508e751d36581c62345079096655cb0143eba9e6180c1f586232f6d140e30581b71b624fe40d0804131661504ccc43ebac8a0e94a7986030c721f9c26787731c9a33c472c83eb1c9e1c8c93b850183b2564a27ec37906fa0dbc22e846b02b210c417a96810c06) (ReplayFast.packedGroup 6 0x18400882310af50046b4084eb0021005e1208e9c8023609c9fd864100c22ab42fc80170146003c4d2965502960044320803108ba119c1c0979d06060cd416940318dca1c541c985291c66385c14990b9218e0a1c84940118c8217e405189a52caa052c0088017304e4fec03086e501aa09bc38c8597315a2ab4b4085a309ce0b3438a80310a52031c056845b089e02fa056c011001e1bfc056969c859b5a0427398ad155a4fec22e8467265602fe1fe80be830f031c22a40bf8dca17e42d1979d2b2a5ee43988f810fda423c72b82cd1ca9028ec1397b3002e035432087190b2e2ab49fd85a3014602fcbce83a8817f609cbd983df002d028e38c8597315a190433380170f2e1a7c33498272f66035413780a2802f1904c5684bf0e32165c55685f9304e168cbfa85bb05f2013c333866d002e061c1f0845b2f8a0fe405f86370ac64cfcac243f98962534a1f0c5f9002e1c642cb98ad304e0be433286670e6219a49fd80610dca168c3e187ed211e0184c568e9300c24fec74798270dca035438c8597304e3a2c166c721258e30f4730841b2605061e2fc8641304e0be435086690cce16ecbfa804f01aa09bc38c8597315a028e55685a307d6202c22e8ead2852114c29440178e32165cc568641304e0be433286670bf219b433485bb2fea013c03080d5097e2ab49fd969f014614ec9ba801700321f0c2b1897d2cbe168c22d97c52d39018606a8641315a12fc38c859727f617e4c1385a306fe5f4c0c3823107c20fe4bfa82f9009e05f433286670cd2055c15c81452ca2018422d95bd08ce25f45568715059a14a4ce4406186fe0ac4c6285dd00c2077cb1743f984621e5c28597ae87c31f740c3435f87f20fec62e433f9b6e080c62a4231a7060f820c3d8270c824fec1bf80d50e32165c55685f90b461a0c14497b306be061cc1385f90c8209bc1bf93fb155a1a0c14497b30702035438c85970b4608c4adf8251313a0cfc22e8047018e4e5c169433f8c824fec55683812d0211dc7569671067d061ec1385f90c820dfc9fd8aad0d060a24bd980d5315a1c642cb85a304620ac429985dd02b6061a2eecc5d0d7e1f0a299c5f90c820a24bd985a30cd219dc17c83a9ab1e0faa118c719304e17e4320837f27f62ab434182892f6603542cb85a304610d7e15c8231a706177411840d5955a4fec2fc98272b561a0c06a982727f62ab4c569681109a1c642cb826f2b5617e47c086490b163df47bf92c71ee63de43d487f10b7a1c842899882862f185caae40d586fe5404abc809501aa068c15c82b7312208c206ac377304e4fec55686410d060e94c5684bf0bf255e404a819f00b20a24ad183a927060354a484289acf2556a137c3170e32165c2c59681109a609c137853305121a1c34784250f524b1c745872106bd1a3ec138641075e1a1c144826f0a664fec556868307024b1c9804687851209bc29983170efa609c9fd8aad0c820ebc34183810e32165cc56837f0d1e0a2418b826f0a661df438c85970b165a0442685f9304e109c20786870d961a54a808fa08d0f1ea41af87210d2a54047d4428984de14cc3d483170efa1fc4c1393fb155a0ebc34187190b2e5a0442685f90d221a5c144840f1f421a1c7d44289b04e17e4b40884d0e32165c9fd8aad075e1a0c13783170fe214cc3be86910d2e1c2c14486cb0e763e842c3956d0b9657bc22e8fc88d2f0dfca8086950bee109cb2d873f0e764ab234ac7a9197632dc343c5f30d961a1a348c7a90efa4b1c14484251d163a0c2f98687b0ae16f2144c77d0fe21f444ca940d0da2401c2f994451af509be18b98272d022134c5686870efa09bc1448695201e1b2c3488e93084a360c141845d1fa91a4618b877d2d022134c5685f92a0211746618fd5084e0a0c6c1428984de0c5c343877d304e4fec5568641075e1a0c1c087190b2e62b4b4085f909d60a24a80868f084e330a144d8270c825a0438c93fb315a2ab41d783810d061a1c27583170efa165c2c5884d051201c434784251d123a542f986cb1d9a56c4409468fa6325e34bce95950e610a26c1385f90c820ebc2bd968127f662b455683810d061a1c13784eb2b0e0a2477a8e890d964c02137c3170d0e1df4c1393fb155a19041d7868307021c64c5685f90b4609bc2bd86910d1e05241be86952f223a4a144c6cd258a434c144924a8d2b1c2c76d468f8d221a3c98c4691884a103c734468f875e5654bdc87ed04e63a4a137c687304e4fec5568641075e1a0c1d298ad097e1c642cb9681109a17e42d1837f0d1e330cabc80950752068c15c82b7270608c4b9486710ed609ba347c5f7084e40647d8900f0c8e1eb40cb86cb0a264182137d58d04dd1a1e9fd98ad20451a164d2897c8d0719042fc95970cbf055c17c4533a7f61c642cb8533202919763f89457280914ceb408719304e4fec32e83170fe2162c42687212016144c2998fad0f5e3bb4aae89b90c3a18449ff94611dae4fec2fc96810e3262b425f9827155a0ebc1d2972b1c3e128418b87f1109a5d4c22e8fd08a674fecb40884d0e32162c18b98272016144c2fc8641315a12fc55683af074a1974b958e1f2b0e54046bf80711d1e18fc367856f126a269c29993d909f21dcccc5465d862e1fc438c858b2d0221349fd98270cba197c8058cbf0a261a0c7e886851c3e6604b548f3501ca))) (q (ReplayFast.packedGroup 6 0x1fdc1d546878c7e1df447f46698f5e196a30cd77927b1185e0b198648bd75b942de45ddb222606c40d457b821a07fa29dd3ff322114ce25b99628a5b087cc4a40bf8962653c05f42438e42090a292d95f2b85143e2c997ac89d3010c4be44a9b21226e222ad74b2e32659a1fdd6452b0207fa1fbc67b004d0f8604b94b08753068436087d2874303bc3d1429d853a0c0a1c9c4bb05250d563178c5c861f1bc41814293834a50241d0426f86f6603a120c10d0029069e0d684b10f6e1014c8a941903ba07fc438846909da4caccc140ad8936076c54740a386c603348964031814600c470e8241203a2be457b80ad10da21a47f6901b1afa069c65e8605052652b47d58fcf08fa18547bd821312962f920d3c0a3015a21b41f040ada03e028c0568fed10ea406c3d4884d00623874120901d1afa069c65e95371ef609bc7d581ad283212c49fa81ff03aa3f3c1878f330a9a0fea187cd7d0062387407f99ae84df407c0d38cbd006238741378495093e3f3c79994f1335d09be0d38cbd032e028c0568fed10ea406c20d8241203a407ca9b8f7b0bee1ea43f8884d106252fc4dc89bb0d861b349ff94311d1a64441fb8ed50496043cbb941a78482407431f80a3015a3fb480f87f1109a00c470e8af915ee181414981a12e763eac7e781d927de1254b1989b91ef622c4a3893ff0886644440b9953039a0aec76a870509d2058cc3298f4815b090480e901f0146136c0568fab0912187c4e089251afa084465e8877014621340188e1d29963a347518a9a82e7202418740a3814632f41f080a3197a00c470e8241203a588480f885102e665b432c86572036176c300862928764024a0c8fcf0d9657ac7d54173806238740518cbd034e3ccc10f960301fe05ca0d3c58b048240740188e1d2c42407c42880a3197a0c14391826f147e580c7e784b12b863eac4de852313123dec0d387370b062f9440d83fa834f00c470e960309623eac120901d2c42407c42880a3197a4c4420d81bb037e406c90290d929e6010431481a7031109be0188e1d04824074b10901f10a21c8c1829957014632f498881bf21b204fc0b940a380623874120901d15060a4c3148fab1afa028cb10973b06d6407c7e7872310a21ebc0ec868d0a9a0fec7bd40a3806238745418629034207e407288810b161814120901d15f22bdc7f6885f0146160cb0c995d01fe0504809900903963ccc2898725336e0d644c692bf0a5a4302051c0a31fd905ce22a8be4806300c41d48be480630d541378fed072632f4302864b04824074254901b0062407c0b9886d0c4e18e432c96192f2e162c2cb90091f56404c0cd850f128e261c4d685251daa1c2cc34986d32263f3a292d0090a26406c3d686cb0be60df4292899f081e119c7bd45258c2e41b482e856b2f4a1cfc838450fa012144c80d87ad0d9617cc4b1893912b250e4766906d1d1a01c49f2837f0a4900c66be84a920360d541378fed072632f43028241203a143c7d595872e6a5404c338e8d201217cc30792c71ef600c480985970ca6058c044863f03ae1fc457c8af708b605e47e7947f01ee126ca8489b9116251c40f5844301960aec2d7450f83ae1fc480d8af915ee066ca0284a1137226ec4df93ff12c62304c8881f31daa039428790090be655fcc308e8d1ef655e404a997d2fc2068ca7b44a986aa09bc7f68393197a090480e94f310ea212c7688d7d0c7258642c58597203e402480987f10a261a0479983771d9613b47d584a91f9e15bcb1989a71ef661a41fdc4671da90d561c98cbd04de3fb4120901d06aa406c1d48be51da2214480f43a9840a35f21aac24110b64072120c3551c3a09bc7f68873048232f40ca83a9203e1924321853317ca58a4a7994672026513480d90090e42163428985eb0f5221542de8959062f186418b435586aa0fec1208cbd085a109c7f684691ef50fee1d4901f10aa1ea4321853307f62f92299c241197a11561078d7c84835ce47f680a30752407cb9c8fed04823eac1378e1d27ba21bc80d8415109a1ebc32183fb8b064de4809900907f3599c2de43a9a95632f41d483e19fda08446be43a9a95632f4b108e1d0727080c6be430f83c21314aa7830f26bd0a1e2c68edc84830a1c65e824106ab4fac80d424184822f9442b86430bee10b41058e1d33024de49fa8f3320123f3c3658960848309041068e1c84830a4c120428785260a1a166c9b52a110a4e57b8af9017e3fb430281a532a659ec23d84cb1e66407c056901d0c864fac329901b0b1663dc1ac898b20121b34ca28e8c817f1814ac3897d00825cd2056c0bf015a3cca05fc0a333020a1a056c0bf015a32f205fc21504162f9405f8e1c815b0d6439180ad050f3874137c2071af902fe39180be8483085465e40bf95f22bdc6be8211197a181405f834f04823ccc07f972b2965090630283551d1a035604a956e817f35f41088cbd015b214c3f880ad10662704a6788530fe202b441989b927fe51c43028af915ee02fc06a8d7d1f9e084c9fa8be51f56252c2048f7a81ab181457c8af70ca618e46be941f042663f45f283b512963dea05fc60515f22bdcb9580a381462f92056c47b09064f5c7e740a3842635f203ac64332dd01862c6842f125201d2018c85b0b1a144c32387a90fe21c842de955d1272185c03a958919790046c1385f90c82) (q (ReplayFast.packedGroup 6 0x11d41bd834d318e020a1a4c2071c5d0bfe26d85831d460bfc812885901ee3ebc127d6331efd03de42c8fd71ce63e443908365082212243d7970509c503262b380bd01da16ac103824f06920694ba5941529f2520c0b183391bf6120c22680712fde214c3f88207097e18f426d84550b2e0f5431480c926da3772064c1d9011251fc07b85612cb21c6c41989b9116251c40f5844301960aec0644455840e385470d8da10bda1b3c2c68a4d2a823b321a4c24f097e0d24387820709b602543a58375318e11cc0418474869312fc26d85831d461154241844d0e5e0bfe0d08583097e182ccb3956f0cea088c33d82ff0e62625c0fc83490c5205241ea44559d46160c4298f8d1452187c24489c10e5e2494cb394cb14f50ce62c181a10c161edc22a9415321a536c2d4815f0671159e05e874d042233041088c9d040e08446128483089a076442987f10c92180c31e859f0b06185c3db81ad0e9e19ac1ac8723137226f4a3893ff12ba23a44c498fd12d60e343b98cbb08061fa412586c30642159c3b046178906076442987f1191a31f430f9403137227043b988b128e24ffc49298fd08861bdcc8894cb071a0aec3828c55187a08e41bd83030c2e0f8a3a7d98118d11d360768211040e2c046174713898e505a149c7e7273e1faa05ec0ed0b56081c38980bd27ea0a4c23d84bb1c42388c22687f110a6373433589b927fe64443a4cdb708c2377205ec713040e02f43a490251c4212fc26d989727ae3a8cb71847b05fe21647bf8f371f5e3a4462893df06191d2605e820729e2388205ec713097e081c1278749017a040c3a5c60b0fe2214c3a589b927fe25acc8887851bba0d346db474b8cd6187c6e240bd817a1c3e103810390a637b46d0861f09121c3a05ec2070c7a16ac04a8375318e4d640cf957d10a6136c05e818f2d0a01340a58153055e0394081858b066a11e4181870531c6269ca0695150c3e37ba05ec461017a1c2c02b4749897e136c2c194f1312e4f5c75196e308f60bfc226872f8fe2214c7bc8e531e9e3bb4387d3df29951136429863d0f0a4fccae742ff9d46182ccb394db2ade19b433a8221044a19ec09e97550e1e1b8429482fe849f081c5808e22817b02549ac819f034617841ba84613086093c02b8715004e594c9cd95a306c202f40a892cf089a193431b472da7ea3092389c207042233046618c2529e21c4a394c6f310a631a433589c1124a3234a658c3c8e271fc44298c690cd626e49ff896b32221e1463e846118a91bce246848918c5175eafc85b486af1edc0d29543080103b626d80ed0e261bcca558472849b0764c9b40ed81da1bcc126811b0c0a5c7c0d287bf2eb2132cca9424d8de652ac126835701da217c1098bf086af093442686f301da2a0c440862906ae121e30281a128690d5e42f82071c5509360768fad042603b45f3872f0e521bcc302834d01da3a3c20886f30e5a0684a5685d72996247479a824d2042239c2c18e8f0c7a167c7e8901503b21fdc323835712be03942b381f92eca18a49bc84868e8318141a6473b86b20d94723473386b20d940198e468e5f03b410382130de6387cbfb84cd13da27bcca9472d81da046a394c71309b611d2389c6f301da52b408d45d78bae3e3c2428f148e0705fccb046ff86b20da45cc46f98b5620343c295688de703b4378c211197d0e862c683a08d67084c5954631835a52122ecc13d2c99175e23f847d1e09153e3df84cb2d69130e26684c32c8a005427e44c3899a18c408685e703fd0f862ec85db28550f663599673125d091e26281e108b1089e1038b5282ef4d6c083854e8047091c1814013844e004c011822103120f8a076c0ed27d605dc26d83e108e505de10983e10b5604bc9f584c30f6621a426d81771086175c30595910fd61e841ec86770e6a0c2c349412f90d204ba375c35906ca36521f0c5d704260f84349c20716b90f863d988690c161fac0978a830c4e4f941f086930391175e434860b0f6606849c288811506188c2f4853d0bad0d1e15d83468dc713341fd462f8c5e07e22b8c62903f103b607683ee8abb30b41028b2c82cb084c0b244fb8422084c59643ef842205b61098b2682cb081c58a40ed87de65ac9f588690b06586431084cd09960844076885f198103b643486030cb2162cc4586270422188423d8c9d03b221a4abd871b0c7a56443b986e302ca05b42cf8cc118d2323465d8a17142632dc3fb8a5f2b260d6432385ed0a26269c4d889af072a240c4af8953131215c42ad855d0b621d8407684fb30f11b8e6608cb714be5364cdd46d5808e0aba349c3df2b21137e33b873487df08441038c24821756cc0858026833b181426594872aca555cc4a93790c5e15fcb8b4083847255f404a8083308605e40ce42bf97ca6604713424f86ea118438a84de833b53dcad14199849a52dcc18403583b212141c7934928a60f144b683ef087a06640ce86130ff61ff4349824f057e07ac01a88828da715e44a246b78b1a63da358c10d2cae4d82357c6470f5a106c365858d2896144c4ca8a6f120659ba356c4eb22651a96366986a8d47608c0a84351857a0d4488f43c9879226e234fc08930811a769f895c2869b08e41a6469b8336584a34cc4b732b107de0a081f68d2f165432c4691896a0434b01468f8f665abc37941918c7e07640c898fe8757) (ReplayFast.packedGroup 6 0xdd40fe862932e51dbe1b4835917391dae32085a326f25fb462e45018c7e14023b2c6412fea0bccb30815b08051c3e305879303063d040e494e50e1d1d6ea3f959e8c371c944d145398eb64d944c2861b285d07c6b59878d10de190ca9587b7035a4dd40f8853905f11d7e0d08f3f2e9659ea03ec7b7035a131c203879300fa0614bfa4757b1964d423a7c18502fa13f2399c63f280517f62fe879329411c469c183028e1f4bec3f446db82f60604ac040f789120f946608ea3152e03dcb1984111cb11afe3c990a902ae26aa1fbcf190e4a3f62080c1a128260784402810131ae18dc1fb85628d675d2cb8c898e8ac3088c112834480fb06b403e40f98f6e4f4a03ec7b700f903b69c58710800703e40768003042221644268cd127ba2252188c2110d650596108816481f3000c35f856106221d2c3a780f902de081c109863d0db62d845cc8bc90dfe0684ae181d90ff226e44e0947126d22494220830d09c63a3c1da99450b6a17b45ee46db8e9e03e435f80030ac20c443a586050e661b6ca808e8f083a18be271891d281a3f44ae18f3486231d3c2b080f9075e084c35f800301da16ac188862f13da27bc5e496332cf62eea317c4bf0c5d158607c86bf000615841038e1f27ea1b6e79a83991f5915863a799790623000c08d40f980063df410382130d7e000c31e84db0ac21b6c321874f0c0a194c2c5870f0e9603e44f689ef16c22e6437f8bc903421c8cae181d90ff226e44de88b128e2262422199010ebe0aec5c38705039a058c2d081eb0712032cc7a40f980061afc387874b0db6190c3a786050ca6081c07693791c3e12fc30284db01aa3a3c39d86e501f2561c4a581490446088413940f98c0a035426898972c8a03e409f81412dc60c44110925c8e1f1b6c321874f0c0a194c10382130d7e000c38789ed13de2d845e4967b09062eec20885a11d1d1c3e10380031c3e1d3c30286bf00060354b9999811d1e11ec7e884111f591b6e10380031c3e000c36d874f042603b438747558ae2194a387c1a10c0a136c43b8a83110218a4a7d81f909a2561c09f8be68db7000c1038e1f0e9e084c00180ed09b621dc54186292bb22f9a2b0c463040e084c001874f0ac21c3c5f845618db6081c00180ed09b621dc70f88810b16084c35f800327ea645c0728561134e11843aa45618fe25034a8a8561280e0c2c7d947558d7e1fc400199111dad1d3e1088003197d1b6e10382130422000c076874f32f22d8436d8e2a8e9f2caca788c2a8e9b5034a8d474b891a120c78a462f83421814317823303991c3e0b08e2b160e645c37bc0f906230684a098583002a0c4236dc80d09b621dc70f8a8301fe06842b846bf800603b4449462f8c0a068407f988c8acf65743294311a8fe009c0bf83108abf075c0ec8e0089f7084c5b1406d8976100cc4d806c889b17b4ae74003a7d6000a1f4c72325a5040608099168733123442c835918a20d3620494c8844f01c4ab740d180da100a064c16327c501f62638401080a0e7413193708007089c03e80ed0c7a167c00180c9308e13ec068834d04261fe424188590c92076430184db13e627dc5cd87232b8626e44de8207116251c44ae88e916c6110c220855903420aec1c6941d32a655bc0b184d1008207ac3db80cb0806092c031832101ca07e49b3943e869b084c5fa40d184262f2a064c003044e01f407684fb04262fd45e589f313ee03245de967b05fd0326241885913ee27cc30193ef2c6627045d68925040e532c5b18b7527f206849ac87032989000e109834d10be089c301807d01da000c0648bc5040e03441cc89b92b862e5a1ccd4f9034a1edc241947127fe63f44b5838d0ee60db620187e9054a0fa2068c0c90c06136c2688b5d312e53ec0d089eb13d25ab2001c07d0d7e000cba597192cf61a4a001c6bf069a089c03e820716ba1b6c241844d10be0db40018b9f08222da2001c1a109060c1442f860327f205e4ab7816302fe000c4dc951b0e1e1e94084862f1335000e241844d03b21fc4324885f0c7a167c458947127fe25740f598fd088625acc3480b50dde1de416288df11c223d444e855f01a2293400189c1073224942b3436d8db618f426d93f908e6058c0d09359010a023c0ec81790e1e26e44589865090607643f8885f28e24ffc22186f730d20aec382805706da63d2387c61f149a27644ed95b517711b6e42f8bb113ba277c51484890c3e2e844e08925040e532c5ab8b6d0342610c9ac9943010a50da35fc07d019119ae1088b2088ab021c0134227844e01f41098be886571644390936306550bfe1038b62844f0bfc03e834d0426089a03bc1a500ed089e22a866b0db61afc246844d044d1b6e36d85ab07251b6e1038b5514522d4a335d3d708f611345d344558fe2217c22a81a527ea502425d86bf0cd626e410393ff322211845a746bf840e2d4222ac69302c265e4c8b81a127f205fc2b089b927fe11522b3d4cb16e5158630f866b171d11563f8885f322211840728b7d1d4a27344e785870c3e1c8c08589bd170a25242c6950c80db17a435f806c869b01f407686da8693084c5974339841e2fd217fc07d07dd03261088b26817b084c1088b2e80fb03b42d580bd0ace032403e8339040e388203ec4bf05fe4aac1a4834d00fa081c6d48df310b21046c7794ca869b182c26d809508e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc1618e2080ff142c03f889a858700d426d80032d02213406d822d1bda09fc01a806f09b6000cb40884d01b608b4c1386410f8a37ec23e86151bba01fc2fd86e70ee60a0a13fc03509b6000cb40884d0586036e01a806f04261c6432085f9000654941038b6316ae11f430a821116a61acc2fd81830f2e614cb8a40358c8217e400187c504fe3d0c0d09769006a609ca099287030605ec1d280da806b09fc0d08213000600d469282b2806b01bc109864104fe0684bb480030f8a5a0442687190b1617e426d887702360c7c5de89f313e227d45e58bad0f5a130c23e98471736138c48e891f124251b448788b111ee1f6401a981917bd0c7e13f811b00de084c5db8003178a11f430a8ba684ff000c13f8415085a323213fc4db2d02000c3e283ef10ee01bc1088c8d04221c642cb8015304e5a04426858b0c8217e40018c9d04fe1f6465b427f88fa248427194cb06b2285463487711879014e029859a80df01bc13f81a52d021c642fc85a300061f1426d8877063e6034b8b86bb00ca0742359cb2d328e2c5213fc0032d02213403793f504fe136c161c22d0db109fe03793f504260b0c03793f50426000cca386d280df084cb40884d0006136c0378415085a09fca92822d0a16226c03f8c1c84ff1f1426d96810c82168c359406f8c82000c26d827f0d9e1b6c36e806f1c411b7610982fe8db709fc3679681109a000c26d86db045a01ea36dc21305872d8c1018b2c84ff000cca386cf1bda1b6c36e97ed304e000c36787ad2b56609c00199472d02213438c858b0f8a1a0c70a86410bf2000c3ec8947135a000c36585f30c7e10e45338e1b1bba144c3be827f0d0e60e42b596390fe636dc39f87250e3e1c241618dcc8dbb084c36786928db71b3c00199470db3084461246d384222c52367d6810c82168c00187c509b61ace1868876802f1b3400b46a98eda02c2282d33f0a0919c6246848318c917f6128875727520442285c41508423752245c63f27b2540c70242bf857e081c2428b50857f122c5aa42b3882a10845cf41cb979a2f0c5e381cb0b7909763549490839719042fc858d0fb1040612d83750565000e001803102021c6410386410bf2016470f825d034217ec0c181cb0f2e142cb8a425d80b21bc208dc1a11a49040602c8f7d00b20844b40884d0ce217e412e944f057e084c08d810104f617f40d08fd12fb21c64b198b0b2e5509ee6518c832c663342080c5f9289e1c6432085a3100a41cc0f08637197e4f5ccbc81a1322e5da406181f50ac619bc33b87c30bd209ec032839f0201097612e84db2d02016443b82070c82168c1868e1e8ce30afc02c8fac86230f441e997f4861b0784b9742bf80b2000c18683110426081c15f462f82ae1b72188c641061a016408d81ad098e660410983112e865914bb489ed13de56022fec05917cd046e02c811a8aff11b40f7430d800600c432085f90caa194c103830d00b2136c2bf81ad10ee1efcab2955709964dd40ef81ff094a1b4a2bfc0591c3d129626581ad26f2555c2bf81fe861b000c0188059061a1bc2223c7952e524cc40c2864310ca627ca7a95b6861b524c02c811b0b7e190c9ee94e7109a084c2fc86530b4601641868bf316163d1c58684a5304e5fbc069995d0e6e40a41af8e9f088e1b94392893a861b084c2fc865327ea05ec0c085a300b20c345678bc9159a3c5425298272fde034ccae87230e6e0d7c73884470dca24ea186c05927ea1d2c10985fd0bf20c347be862f034a10740e88e8f01365fbc2cd430da7ea1d2c0d285972b6627bc4f68bab1732009cae1851d13824dd4492950f061a021474745fd8dfe5fbc39d4405834a131c1fd40f7acaa59e4181407dad022f9202dc6db2e85016610382130422000c03e85fd00b601645ae84db02064fac07b8e2082071904c4585a30c061edc0d295010ed603449d9840481ef1904c458e23304e180c6f681030e6660b43b985e70db20be202cc05b040e084c5ae8617304e4fac103805b2d02213438c80f71c4201646f64617afda1c3c38c86030f6e0694a0a94f90ed64dd4202840300ca12ec33897c280b3122430f873313821dcc49297f52e52532c0c09505270601646d040f7840e1904c458e2280b71c3c9f584db08e64fd4109821100b603dc30b870f174e2e5c1cc8bb68c2f1904c458bea81ef4faccbc870f04b9016e32081a131161c6430184db28261acc02d8eab312d016eb99847b2bb2075438786410342504c35994f127d63a8cbf69681109a622c580805b01ee3eba02dc1a1304e5fb438c858b2d02213439786171cc23ea47d083650d9e016a30bc7f10c3e5d4c4e087871cd917f6001803080fb00c461287190b165a04426864131164fac30185fd0c2e1edc03e872916422cb4c1a8b1b165e18fc39195c3137226f49ff898927b2544c3b047298c824fac30184db304e1afc239407da0f24fac26d807d08e5185e2fe8b2727d65a0442686413116330c660863f193a08dc30b45fd8bfa4fd43c687890c82622c9f58cc30e5233023c6c5fd27ea1904c458cc318d232341cc8c7c8f1317f459387932fea0614b9493f50e32190430198270462555417c87e90cca179cc6281412e5917f69fa8641311641e49f594f109825d34a7789c3165a2c7c59796450356041431f94030bfa1dcc1794787924a532a3b8c0ff099a) (ReplayFast.packedGroup 6 0x55f437543d990ba1dec2f783af090a373215fc059000608441dd94ad10ba1dec2f78b5116aa0afc21943bb90ba1dec2f783bb07b2306460e848508670d641d743d990121dec2f784c503c2160c3de993d002a29fc559945103fa5914a69843303560bbc3268c8d088e0d3c62494f702a6022c02183d904e630f2223c85d075e121463443bb963e2c6c2429835075d0326064991e875f10541d7416182c21bda1d7d3e12fc50ace2c9831c845331940e5c7ad082a15da061c2070006108401a82130396218401885ef0c7a05bc3c0968f2c12520402d8229071a1b2c36687ad0186084415986050c861eb4a5583af26f23a24a808fa6875f57ec5f095e116ed0ace32183af03160acc6178c2310ca53d2159c64305664de464594e719710ace15994e7165d0ace5df886504e9030e00181cb00b200d4018842110c2016c3d694810d9a1b2c0b782130566030c1dd8ded2fde36821ddcb5b169a57845aa40c3875e136c061847327ea52b49dc8fa6818710841d784db08e64fd4a5680c285670ebc01a80590f3a000c01884210f0205bcc8741cb8006108401a88570f52016c01841018ae22a0a061cbf52bf621fa034c035006101960c5956880b718f40b79948806b081c109805b006a04042df864100ca4de45d340658bf6000c08080350b7e019402d82131ebe55cc4dd89630f52215c32084db1bba068438c97690b165ecc0bd80690b0627544eb8ba5021663dca259895171a131c15940698202000c01a85bf0bf6016c6ee87190b1601947af8069018666047b998f71ddd030e00195731376258c3d488571e9e5fec7b9405b840e000c2fd87a910ae108408086410426016ca4693790462030c0ec83bb2ae6120c4e09747124a00542718365176e57845b389cb080a2d32061c64100b64de410980651789016e10980030bf61ea442b8421020217e432082310e32162c06181d9077655cc24189bb13821f6449284e306ca016c5ad80d39bd65fbc6cf405b8c820684bb497b300b63e84cc097ef1c7d016e5da89e713ca016c5ca40c3842601946fd8719000617ec3d48857084208c44168065020217e432081a12ed25ecc0b1817b03965fb425f80c333023c3a061c0030f52215c2108231105a136c069973308f6136c41680030f52215c210823101a657640ea80ff0342504cbb4858b01860d26563972a8187000c42b882d084217cc36587d9297e184c06140d389a2034a0e5c7190b16215c41685f90c82277c5e189dd03960bfc3ec95b3021611ec4dd802703f2652c28e86332d61034e54980d285ff277c4ee83fb1721030e00a800310c2108449088b309c607ac1a780cb2bfa1d6a034c59b0e31019610380690c824de4109806516b901a60808065006a16fc3da8207000601a4210821300ca1c6406197ed16b9030e2c58e1510c217e4061423186b2198424694c882db1c843b0898312065034b35406980d200d400195070eed01a610380650426190403493790d2501a6001810100ca00d42df850b0bf601a470a85f92fda1c642c58861018719043ec85bd1c3501a603282130d25019601a8805020217e432085a300b22bec0d081e127ea4f5cc8b94ad2ed218dc38c81f50186158c2d1866f0cf619dc3e185e900d20194c3141018422081c61282130c8204049bc8b26820319042fc803502da1e542dd9331030a1c6400182ff042654142c5834910c213e411884470b0632dc2f986cb0d6663dc2158415193a55cc4dd89390a6214dc2898071191e31ac0808c3e888f162c4308b210b362c943fc84830be61b2cc7b94bf16361054c6c8b1e869300d4231816c85ff00d40b682ff088e1b3a17fc0352a42084c5808b2e82db084432082ff26f205b217fc21106920bfc1a4800308420594369800310ae17e432082070e32308c2c585970fb216f461346d3806a17e4a2783490d9f081c617434998fa00d42fc800308420d24a26884d0bf632dc359c7190b16160c2fc86410fb263dc4dd85bd2ae6327ca788c6a8bf700d42fc944f0b731ddc0014349806a17e4a278003084217e4320834910ae084c38c8b250b16166c3ec98f713762c6cab9810d29de2c8217fc207183501ee4308ec080df553433940358006016426d80352d022134037807b10ee0bfc11684a5833a388217fc0592d02136c43b807b0c8200d40d297691e8601bc10989f305fe069417884cb07f501ee0379681109a00d4001805909b621dc2fd822d00f61efc2fc86410b4606b425285e880df00d403784db0b72200c23945b98006651c2dc86d88bf705942dcd681006a17e432085a300b2136c0d685b910ee1294c9045b9806a06b4b4087190bf2168c02c84db10ee559426587bf2aae077c0ff85e90aea01a4088983705bd15de31d86b284d3124c13443bb8ff217ea13fc27f32590ace159981085e306742bb41a7a7ea069a16fc4cb077500b616f802c85d30ba417388a082531edc09442c394e2000a148c63b0585091e404824683cf0bc42dc413790ca079a017c02f0521033e09b80ce8cf318f433c40598f8a0162198c3310282044a363c8510d8d168606a85a0804b0094c58451589e2145235dc855327d1ace42e8aec8c2b18ec95042698fee09a22fdc4952ea50c7e42d872685872174c1f427f8f8a648a06dc5f12fd101fe0b59940806b5a04426800309b600d406d822d04fe)) (q (ReplayFast.packedGroup 6 0x8c4a5f8b950d9a1d9a114cb9117861234352994516d908461098165006a00cc06a80310c7a000c2f7859f0c861814329858b03421ea442b8649018663dc3658211045210540e68163067a1dd43bf824103b21fe4ab98483137226eca38895d2b12087422186ef016a1452120c9df13ba59ec5d842298006059410987a910ae512c4ca940d2ae62f12108c60510ae2a645c889d1171a1fe424194bf085616845b341779eba6514727416d898e653c0cc41658066035432186050ca6645c7558033006a030c32180d50342645ccbc8213000618140b68463174a5d1c0b2416d8c86194c2c598f7172d059609c947881ab084410980d50066190c5939379196d035600187a910ae0fbc2c1821102ee0354cc081652896105427081a9191d05964ca8963281a16f4ab98c9e81ab000c01983ef042205dc2c187a910ae2034061867102ca05b40ec87f92ae6512c4dc841509c251c406a8443035231ac15e857e8353163403441778b061ea442b94f127ea1bcc0b6944b082a13846318c8f0b1a1f520b6c7a9132a258ca0685bd0cc231aa0b2cc9f0d6e319206ac58318fe31d42c6998131ee318205ec9630b7901a6365816c80b300cc001805929561dda02cc6d90006016403480330c864de405e8439160221943ff940f289e04dc9bd8edf0bb605dc10880d50d9632da06ac861101a4a6406a846d03de0af463440d5b02e4c1a05ec033017a2b641088c9c817b2c04034c03300d202f4a55821302ca0354108803326f62c520b2c03329ce059206ac0d50426000c01a8031006608442f787ff10ca190c26d8b1b306a2c7c23f841510c20ebc3b9882b0e8e4ad206ac2130cd502f603480c3006a000c06a80bd0c0a00c42f78213179a2d944fc8baf13f60684b3d8bbf08fa03c45bb87032ade53140e64199b12a0904ca9416188f6625206ac0690066190c40680c309b602f4302876f01aa0e1c0f78213179a2d945ce8baf27ba068423f82bd0aa64a1400084d1104a20749f19289278e0f6c17440d58066030c109846d175d01a601980c3042601a4a558463175d01a610882130066059456c8b2e8067081c03480331c410326a43982e8067084c01980690192035426d8059105a0afc5f440f58bde1dec2eb40c9818601a406a8605019203d46e88a9d1dee2a644a540f581aa03240348033105a000c02c84db10ee2204b0c80f50b1663dc70c40f58c0a030c2c180151efe2bf44a540c980d2032406a806909f600cc2468059105a136c43b86050186000c440858b04262eb44fb89f30b421a945ba40d580d203d2064c213173501a60018033006a00c416184dd28f500ce10381a90192016426d803300d2035471040f190c20dd206ad7f7057d01a603480030bde084c06481a9006605840618bad17ea27dc4f98bcb16c60684b3d88610dc62ef40bf984301e21eb420a847d16ea5d841a287d6806706a406480c303320bc425280c902c206a403480030bde06640198dd1090237cc1ac8861082a08a4271403383520bfca6d8583035218140b080c9000601a42f78fd300660354806403380663c1c724847d06eb60c41a2c88729950356365835908fe0354c2484e31242248c4b189892896186c3d68fb485ff213417eca83110218a424342f18c0a0bf20ccc003042603240b081a917ea2f2c5b18b9b308e11fc0d082f110c22ef43d6841509c62474490946d12c60664a258b75328a2f7a17ece2f161e2c444a58f8882c3081c0d480c902c265e47104161818603240d4816127ea38bc6dc8de282c306a406482130186136c0b094ad1c4108a63d6891d124251b44b181990fae512c6d486c31c320254331416197ea38bc5878f8902c2625a0d4c0c901eb084466040c9840e000c42e80690426030c11485b901ea18140d482fd07b2032217ec7bf0992069420386052e3e59ea0d4c00310ba030c0d497f71bda1eb420a86150aee37ec38587488353000c0618b5d060a21743bd85ef099a52b42f198952c8a005408481a9052226b44b197e3051627645cf83a916d506a630294fb0c52194c0d08ba105fe05fc078859a81eb16e411480690422000c3bd8213018610cc26482fd3302306c50089ff0776307c0ec87f70522269c4d6890f12c60a2c60a983704b60dd40d483fd071a111415d834501ea594cb288435847a5fc21ddc85d2762118460a8c1714820a2a17ec00310ba2c541dd84f516422c5c21582fc886710cc61294f10a163232219c85d163a2c7c2198461082a18543858b18857f576443b84348453000c42e80690b720afc11484470c0a0bc4064c0c91bf5111e03482130b720afc1148211088e30941088003035a132c2c1955729d207fc38d937901ca327414889a7135a240c4b18cb7063e32ec2e68ab4888f1efc108800310ba1dec58a8b1b164206b4265847f0a020e342004229800621743bd85ef0452111c2408ded075e1eb420a857706b2371a223c605000618f428e800310ba3e34223991e8a3b181442e877b0f5a1054ab0844782c64f9a114c003042208a41ac8446845308a4631450b8f5a10542bb8c9c888f08440018c8d10ba1dec2f787ad082a0ebc2bb848518c910ce58f81cb16410afe2dc80690422084c06182bf0e5a52b41eccdb91bb90eee58e863116290afe108800310ba1dec31e8059077652b415f8ded0f5a10541ec956102c6) (q (ReplayFast.packedGroup 6 0x380c3d487f9093220c44dc9369296a00c4008871916c6162c28786a51c3257846d44029b20e387c31f973502c61814ac381a50efa095c07a848b08f600c44d389ad00221c640bd940d0b165f3ccdf857d2dae0a84152802904e2026c3918dc716a2372c04e812b0d96510c1299226804b069425880bf1e7e3d0c0124267ab9e0a142e4874d134d090610c800304ce31e460d8c6118ee321c6429419093218a40ee94f31906090417a81ae84cf086410e82f1185a30bc60c8c1f04ce30acaeb87730d3a122a178d419035a12c431481df03ba07fca79823705e232946388ccf0ff21264b9889b913764da44b194b50062004438c82f3165a1dcccab98150e460d6c08792ba85e353cc31f82f1194631bcae189b927fe4f6414282f58ee60bcc01842f18c7e53cc3be93d9134e26c44d6940d12a6258c2be94b5006217e42e082f32cea5e74169872318ca605436f810f18d6042cba3838101ed08dea0c862929e606b425881ff03ba334c5138a25194e33443be8059136226b44a98963296a00c42fc82f3265660540878c4711e2100403385570512260210cc45d27ea030e0018e088047008c23982370186136417888a906920d146f88dd510ea0864276834f05ea0c4a1a2c0c305e20d244548ddd2c660d147014349915202ac6f98de32c66095c70142f19c5e37d46e98de51c0a18fc2a481d931e21df43c282071c59030e17880c306923ebc7a7863f0fe23eb49fc887527f6058c21b8031309e11ec10f87850b924354ae9434981860bc41a48f7f0a1a18fc3f89575137222c4a3893ff27b2205c3b987051ebe076422182bb1efa4fe40db88750fca058c21b82ab03d6032c2728302869358cc1a48fd3068b58cc31f83452aea00c44dc878520d50d260d0847b093e53ecc4a8f1515322a4cc5d4345a7f63f42061c2f1034218143e297d901863d3c0bbc7a9034205dc7c88f072b9a12644dc9369068a52d4018434580221c642c58bbd06b61f544c58fa5328a5d8a0bbc63f0efa06bc9ec847b134e50342be87231522654a061c1a10c0a0d1428681771ec23bdc9f789bd13120d2401885ef01863964abc9945175a143c7bb43498e46004438c8bad0b16143ca6e8f77328a39620bbc1a10c7e1fc40d795750ee61dec4dc8031116251c49ff968100221c64bfa88170b16058c382817703b2110c0f582bb019613ac181822109ce654a0bbcba11dd21a942878176868b1ea40d096330422103c018864100221c64bb4858b05fe2f2c78b835b093e63ea17fd633034218fc3be81af27b211ec24f89a7312a591454995af02163c42178cfb1058b3e041629025034218fc17480310f0a3f540ec838f2b2611ec24894fb312a2a647a38aa131750ba69fd9022858b1eb4108840f006200441618bf51fbe3d241ad849131f50b0e31f877d1faa0764c7884911e7108de0118236858330746178c1b2c66307a11bc23718f90afe24c82578efa06ba120cc771c8a3212103d3fb006105966f48df71c2658cc6ec402388ba008a055c1af0efa3772011c0031c12000c0b2821d27ae645c23d80230b063fc431f8ff30fe209044dc93ff27b2205c3b98705040e02aa011c00304523fc49eb847b000618fc3f8824113724ffc40b93d90e0a1dcc7f7802301573d9c3c2803080470684c8b93d70c821c64bb497f5331605ec279860900465d1c085866d05f1008e32097690e32168c0c3859b01562a141c4802284831fc4aba88330e463bf2114c0031fe508760018caa82cb1f140b293d708f65f9c00190691ed6084c0d78ffd1ede08447ce41af8c7e06ba109c00320d23dc47cf8fff0423103c02d42078b46190438c998b304e061c0a0813b0e2105960018cb318f2319c6448cb50c7e1df406ac49f21aa55d2069c7c104ad030e3d495d328d660c205ac7fd0582110a02cc63f293100d63f899108007081c00140338c7a00c2001c0330c8600d400180590c92215c06a80310b3e18f40b28605018608449bc86530b2e37ec0ec87f92ae6120c4dc947112ba110c10e84f10dde02d412084e10856105406981a91b465fbc6f740c38066016406180d508c63772108c05901aa084c5ae416580b21b6406ac82d0c9200cc32180350006035430286530062167c31e816504224de425f8229069207643fc9573090626e4a38895d043a110c27886ef016a0904215956f2e56025453e4241aae6270449289bb12c6120c2f787a910ae1f5c11895c12e921b2436282be8453160c2f7859f0b1618143d488570c921b2c11487f92ae6120c4dd94bf2b1210ac289956f2e56025454042298c0a215c114842b2ade5cac04a8a7a8453160c3d4944b12c616f47e6421182ca00d401980d5006218f400185ef0b3e190c30286530b16068442b86490426084411482c5082a0734120816303b21fe4ab98483137226f4458947126d225744c481eb043a110c2da85b30dde0b0a162c0d50c0a068401986430ca6162c01a803102ca084c1088229060a18f400185ef0b3e215c3248bc503b21fe4ab98483297e26e44dd89c10d921b14a38895d12c6249410e844309e21bbc05a95c12e920afe3ba8975058908a631e80030bde167c42b8649045207643fc9573090626e44de88b128e24da44ae898908861bbc15f821d039a058c2da81eb0b660b0e3ba877f0f9600dc27084ef0e3a1d8215fc7a910ae) (ReplayFast.packedGroup 6 0x5d0cb22810d0212005456e937082cb1ea4bec834507f611ec0b281d90ff254244dc89bb28e2258c012844082cb000c7df40eb8f521c840758513062d0176b9c86050c8620340f7800300ba37246ec8e131c1e1ea42328df702ca07643fc84992b9a26e44dd947112c611040128e070ca657842c586a51b3903ae3d486490d9616f4289958880bb5ce440681ef000611940bb80eb00623fbc31e97390c0a000c3d4805d1dd605bc3c0805b067a1094365956f1c7a026c78d405d8f525ce4321880d0006017411384992b8626e49b494b51ed2160c11781e2844f18f40018f5b016a05bc3c086cb06790176001805d2b8626e49b494b51ecd078e5d1850f1ec901763d480031eb652d410893f71f1616f402e40ebae72000c0758fee82c3000c7f740eb901a07bc23281772e72000c0f18f1d0c861814329858b2e722034001816100ba02d424c86a501d608bc7f040eb9fc6578473d40b59f8208bc7de405d8c0a194c2c5800330be0f940018fbf03b21fe424c95c3137226f4a3888e9131202d45e886a50e460d6c07583d72ba20cac190805d0d921c3422b94fc82c30684bb486050ca6162c2908227049a160cad997b302f6058424c86a50faa143c39e8b6f13c25a0cab741618b0606845628ac31782042c0b0850e849b00547e08add09325cac2878bd2844f1b2c2f985bd0a2624e4113853483c7068430284d12fb20d14ca94177ae72227a02ac46b043900962f9944b0d960ed43e7402380463b640018ec9004a0c140f1887500aa5a0454186290b0e0dac0bb41e39db209342c3852104c636f46d681e31b81098ecbc8476849b000c7648c5b18be305c62584b50b0e59142f9860f079e38cc62693f5019100960118ed900063b24752802510ea0154b40858702ee0906b9d847682ef36b46e0844d1b7501560018ec918be00a662593fb0b0e113401840259db200a412080251b7a36b46e0805504ad00960018ec90b0e3b640128177006217b412695cf1d6214347228ea8849b000c7648025058a3af20bbc0031d9200942c3801102ee3ac47598b7b0a1a143a0bbc0031d92009430281a12fb23b6412682632c6605dc75d42638e32162c32081a12ed23b0c17f8eb4849b000c7648ebd05860ba2120cc5b189e317c15f8c4a8053000c76480292e76161c6de8dad1b8214840f1c5f30f521fc46da86868053316c62f8c171896095c9fa849f1899008e014802283331fdc9fe40c9896a0e9a055c4c70342521cbb48404805302ac0cc802908e60dbc43a8eca805300a41b784af0192078c30281a52e6a561c1a08163008262cc11b803104fe063c31e815f08021e941208e2b1bc636a421295608483122c4d889533066387a11bd7350c0a561c02084af0682653c1b781a50c8200447a1871902f65f3c13180272dc20b242a297292f325e1477d933f0605078e60f8c2d185e306c61580590efa269c4d889ad281a254c4b194b5006219040089551302a309c1f8974704b61a0c03782b681930dbccc080252e861c4c08681d50192045c018818b0f3a078c31e8c85199e2cb40b78ccb296a475c4aa812b2e41078e31f87f103c6320c63f8219a8b6269ca06955083c71e14ae7816f23ae17bc6518b2b0256027208bd743021a00542579645290e00940d6836f0bf259d417983fb26561004be780f78f760cd4b3280f68193009411b8c868053000c0148c211bee37647088e0f0c0a01644d88953296a045a014c00300522b9c572967b196500a626380c90006326463c8cb100b226c44a994b50051066610c80ab860a0904189836f04f602ac43a93fb09da00cc018847b043e06646ee81e31be6099c6f341e3ac66380c3f887852bb655d20ccce051c5e37d41268de48157078c0cc82791baa37846f18541015509e613c8df31be2379c3f887a900b2269c4d8940d12a652d401886412aa237bcba38deb058317cc365868684f31ebcb198e031c0218fc3f8877d04220f3c40a80310be6269c3208df9281a5d1c6fe882e83c70c140cc8e051c5e37d45398a751bca38b40ec87f7071e016431f840f0f5a1df44d389ad2bca0a0ca36890f072223e42e385cb0b8a11141e383f50dda1a2413c86ab03c50666182852d096a0434b6e819884f70b0425a8dbf04f60d1c1dd863f0fe20e2401885ef28b6573c4d38c752bce31da13dc27b19250eee6528c952c6632121c4c4b52c8a190417987730c1a1fc413889a7281a20bc38d83a907764fbc1c48c768777324caa88c8e875312d4b0b810d2cd10e2613d9633079e17ccaa88c9b2e8e327a1a3c4b52c8a334c64b8ca7190e334431f81d90fee0e3cafa8211081e0164af28031134e172c2f9864105e651b448783f519725654bce844504965d1c398834686270904189822886eb000c7b343498f0a09c21a2c00315862abcb198aa88627000c178c2f505e23d9a17ac0031f2d0bc600196331f7d0a16b198f9a84e318fc9ec416580060592120c24108ba65e40614117822e3832120c45d0481094e10880308483000c6448cb318f232d4610863f0fe21304a77964501ca04346568253195e1e1412093d884a718fc320871905e6162c3b993d92a2a269a120d3f11dd900a6bf38cae804700a401140bf8bfe4934b564029843209040148473004a641c6eb8de31b8637946f08499015500a62398025320e388c0148e2b1ba2)))) (q (q (ReplayFast.packedGroup 6 0xc00c8dd91ee2190c02a93eb0b064de47b68f691eca17dc3d485130d961634a9485bc80ab000c02a401980b2008c00180191d910a5639187211e3d092600181f1841e2f4200cc0030032384c0f88e0d04f64fac70741f1ad02000c0d986431046207417997f5003e05742d2820f16b200b69bc871905f2199cbcf4019805a00640f8824927d60a52151c35b07d10a560d9818b084e108c0d6864302ce000c73e8ae315c2083c0df865717aa0a16846941331be5942124c019084e000c4378fee83e30064213800303e23fba00cc1670366000c14282490032062c018827b041e2f542c199811fea1cdc39091e88033190c0d985a30032160c9bc968110462074b9497f505f2013c33383ea80335a040d985a3035a190c411881d05e6006400f81dd0e261c64b2281f903ea0442124c1b302ce0924142c86f10023b92124c6430006400c121858326f266047fc8fe90e6e3c94365858d0e4a5204988930325fe3ffc411864f0cbd090e001820f17b100b601680c28427000c103c20f16b102ae0d98427268100b6321800308ca00b405593eb0b064de408b85231f363e647ca9069084e0fe208bcf8b1f8a3f047de87210d5d02ae232802d000602ac29182488157000c053c20f178100b632181670366000c7cf8fc7081a0e3c053886f104a208c80182130bf20bccb3092d92c8a17dc0019069071e0764206819702ce11ec268941b28ee0c14480946d0c2622c447b9471132a07ac1e2843d306200b202cc02300b202aa053d1ed014e4b7202cc059022e377402c81171c42016408b82430fe2036c10342439b824fec01880db08ba1fdc702411783664fec018818b02d2083c08b8242849f093c7b0424390ea53cc3148f81174e160cb178737240a1c8c3908ef0822f21d49fd803102d2083ca7986292832045c76c845d204a090c2c1962f0e6e18ac902411790ea4fec0188169041e17c4a7986292b9e613c3fb81170b0658bc39b920507ee117476d4117971611745e6405980b2045c6f08de31bca18fc126803102d203d2126c0110529045e02c81171c5638bc13d80310022083c5b1411782ce01640d9863f022e00c40c5879d04fe17c42eb81431c59045e02c8011051e03f6a9b80b7841e2d9202cc0591efe01640d9863f01fa14842c3811709624fd405b948700624de42f88169049a175c1078bee822f045c0188f7d04f305a431f98c101ea5e9ca5241178022083c5d340fd8c7e01640d980fd27ea083c08b803102d20934129c0f51ef909367c3991f1ec5045e2589645290e4fd400882f317562dec5d78ba10ee606bc08b8499171903f602c80fd0fe218fc107824d0062167c2f8816901ea3dd47aa8bab0b063e0c2899610849b00445d340fd9f0e3d64c60841b294a00c4008859c80b306cc02c8ed9049a03f4258948726f20ce405b803104f6083c5f840b78962521cba39379035a1b040ff93f5022e04442fe851b0f7602da07ec1b304a6083c07e4267858e0a8a129c20f04a509360b381b3041e099c25893f504f20934018818b04f62fc47ed85833302409c39b8f450e423cea13dc7a918b109e6816901117ea109c00884ff0061099e0d9825301fb099c018818b0f3a050c22e80fc84cf0044131cbbd2c6611745e54253a05a3eec5fa96050422094a126c4b12c8a521c9fa81b30022045c1798bf117962e6c3b985f7084e1fe4391965a84872ef4b198bca81fb3edcb198fda80b301642908587041e098c07e84b1290e4de45f541cf8fe2090a02cc20f039e161c2fa8267049a12c49fa948700b1099ea9b95cf170e094e0088030849b3b8c5c58ebd0022425412941cf8c7e06cc13384b127ea521cb2280590fe254dc06d80310022045c1798bc917321dcc34e941e80b306cc12685f900221c645f98be1179a162c21381cf00b1099e07e82638fe254dc06d803100222f9a07ec63f0366117407e8011049b00c40c5879d01b6050c121c7f71fb903f65f995fb179a17dc07e417780222faa055c02302ee02aa113c58d016905de0018e09000605dc7b340b58bea1ebc05a4177800605dc7f882290fe2036c018417782ee078e0018ff082ef19040018177041e089c11480030486078c0018fea84871c642c587b7035a1fc431f85a30c0606cc2b295af18ba269c40a87730ec905de11486410006083c0bb8227a6f22f420bbc0031fc2000c0bb81e38b062f420bbc0030e32162c7f581238bea1fc400187210a2619a47cb40b58e42144c32d40ab804602ac0018dd91c22384ca9b8e0e815702ac9fa8472815706cc00197e70062062c28f879d02d2163c8f593f7268226b410982712f9101761078bd480ab083c5d1402380464fac40681ef00aa017405580b482131b2c2f985930f52090c2de851300d224e40918534816b000cb9c8e0881575ce440681ef000611940558031016a3f148018f6d2c6605b47cd40b5901a07bc2329739016a05b408441658d9a0d9c35d4109ae72000c7b387a90c7a000c0b794b50f0208444a6833d1f16503436586df03c502d60018ae915d659ec10940abae72000c05a8ae31f8a2b848018f6d01560a1205ac1a10c865da4b9c8003113e05940bb80b50212078cb198f69045e3d920f1cf99045e3e520bbc1a12ed2000c1788565002a131cca7840482cb0684bb486050ca6162c07580031ece000c0b28109898e) (q (ReplayFast.packedGroup 6 0xaa643a93fb0062062c0b7824083eb31f4154803103161e740fa42a985aa004406f96810e2a0a6414e8b26804b00949f5802510e65ce432182a91906306c3d492c928aa01d4a7a8c770bb6161463096230d22166a154c02510e65ce43218aad0062062c019816f0482515403a94f50b2e176c154962318564ddc3d4849685531cdc90287230e4231aa120c2d5330e037c87e4025804a0aa41208ddc85530aa415d82411c410aee16a8715006205bc31e86050f0a1c2c07a82bb10ea05649009335261a57fcc6683bd24a50aee16a84772e76387a154c2d500225a0406f871504820aa45a9967105390aa6b4082d50022037c38a82410e324fec71087f10e1664444d3940d053a2d843d482c10da22d6c2ca8b5e853b03341b186ac84830b54120402585aa0094018818b053a21d438a996d0532480423b81e902de455460d80df027628fa14ec03103161e7463e81f585aa1c540b781f523fe0a663858cc083eb1e146658cce804b4fec00882d501be661cb40871503ea0094b3886ac83eb0d8c593402580225a0416a998701be309416a825d08ee13ac9fa912d2206598c1d8912a8003001c0008025053102c61168fee809b1c2c7f84001800638240038019043a0a6400081a12826190c302865315060b54237881d322e07840e68141027602c499e804d2f3e1422000c2d501be05dc32186050ca62a0c16a846f103a20949eb9979322e112c1c3829d03ea000481b82db207105de0018176853b190c54182d5000611bc41293d732f2645c22593a3070e0a541549151226a0b6c894429985aa11e20bbc0cd17a102c616a846f104a4f5c225852880b3383c70580eb1c0d006600380190452330c02c82051f024fec018973917d61554812816f0f0a4c9480740599f025ce402c8031204a0a648114059802205dc32080112e7218140eb82d5053a08145f98bf50efa18fc3859839136222dc0f5816300b202c4bfa86772b921c5c918429d802225c214cd4b527ee26b4c404019800e00641148cc305aa5ce423b40198452330cb9d8e22800f00641018006849f109c2068fb882bf5ddc4d640598bfe1aa4a1140078032001c40681ef08d60092014c5a30a0900969f58003040a3fbc001822d17a1001e00c805902be00a400393fb0062009476c85870bda573c7564025a7f6181443a815908ba0814012824f021f3ebcb198fd2804b11749fd803103ae00945d3810f137251bc7a7410f90ea0df4276847b0fe253cc31c996d0c0a51c49ff8271102e1dcc3828f5f0fca1f9c221950f05760aac0234025ab9e1e142e482712bbe269ca06946f1f19001e00c8025006218f40878ed90b0e001c2f682712b9e175c4d38163281a5cd4a378ea6821f00c4087973502c6081422e829920423dfc3d4805b296a10944a6940d2eea2f2cbf78e72853318f407a8f7d2b9e1e142e485ed2bbe3f2c2aa8bc8821f08140878298849f093c7ab42999efe00c4810823782de18f43d482110f022ef419e85553275043e10280310c7a043c22e82370aaa098e7be87f10f5203d42f7877b02c623fcabe8e50846f2fbc5d5970b035d043e31e816f2b9e1e1407a85ed04e2269ca06946f177615547d140258032168c00887190b16043c76c8263040a2fc45d687a908ba08dc5e58b9b2eea1fe424d86a5137226ec5ba947112c657849aa802517bd098e008820504c62eb2087c01100321fc40878587040a2e1c5bd82578f520b02087c7f10c7e1c642c580112d02168c30281d705320694b9a958702c605ec102845d046e2f9c12b8ba1171a570c24d86a51372043c5b488b128e24ffc0f58443102e139c06582bb0e0a0a74be742578f52095c3be95df09462e4214cc011040a1174b858ba704ae2eec0568bc88053016414c82f100523b62178d3fb198221d41028c7d0062573c3c2845d0b9217b4aef8c9b2c322c8214cc05905e232146418c4b0f520a64018877b2bbe117463b429980220a62178c05905e23b6462d863f0fe21df440a89b112a652d40188011334d0bc610282f100620bfc66794b5129a1174a06977519490bfe0b7863d2b9e1e1407a85c92bbe117465142f180222cac596825709361174590415f82be3e020bbc205175d057e00c805902be180c43a8cc32d0208140ac81771db505660d287b72b0e0d5caa18159297905de22e902510ea5a040188a830c72075c3c2817706fa13b423d8fd531e23ec20bbcbbf179a5c2cc78415f803201640af81771db600c40b7845d204a0ba681182c7b23e3f520c6cbf317ea647c5e6415f840a0062081c205165d01660018f6700b2063410e81a50f6e180c0818205282a53e4c868041038e16a40af949d058e034425d8472858f000cbf78bd0820707b408182c580060b0e1028bd0857f190430182f902ae1fa20c6c003045221dc0c6863f00065a04018816f01ea3fba15bd68100610636800822d0319040e30b810280b3000c7648059045208747f8820500063e5c31f81d70006066ca3784a1081626e44df88b127fe230413881f3078203940f580cb17a239e404a985880b3000c114821d00b212847cb405980063fc410280031f2e000c0cd946f0f5e26e44dd93ff286209c41f987730f0a0ee45e880310c825fb4c13998b1fd60be49c187210cca199c398923c80ab08145d9401980b20064011c80d08d607ba00cc0590046) (ReplayFast.packedGroup 6 0xf6c2e1405382ea008437e801d0752014a08fcb2b040a30aa022d64508d2116c002804502ea0084ba18677023d090e3d487f114d5008601082d0848366040d68552827b3f141168df681c312fc0d982d50006160c9fa94f1052a1cdc98481bf21ae01040c494d302b603842259517027a14a211bc6410b060784a7893790e320a5439b82bf2612179c0df81f9027e435a114c0030c7e3fc208bc003022e08a44dd89631f2e5fe47f0422ba00208b470842298ff24fbc7cd86d11f3102be057849d05ae12e2109cd9d083237a20f2c16303de18fc0f280f51dad00de2f881690b3e076432493ef2abe26e4289851711624da44ae81eb0cf2156c01b84ee83cb058c62f8ec51dc6060cc8f8030834f4fbc75d97751b5d04ee3f885ed18b61ea43658a6a8253000c07ec2c30185015600180551bd101d69f784950791013e0018df7040a2f02016d7150bf21904c6a401f84063822003c007003e00b40628374805b007c0008007005a01d416a8479006205a431e85f108ee013c9fa80fd2bae1dcc10181a681fb00c40b481b30251013e16a8479006205a40d9818b08ee013c07e82031bb903f651f996d041e2e9ca7880f3028204ec8ec80fd21f9013e01881690366062c3ce91ed240e57a420b841b1cae084c01881690c7a17c425584ed041e0dfc02740758002001c016801f05aa11e401881690c7a17c423b8875040601d49fa827f034f378c2eb8de480eb00c40b480751efe18f412940759f1209e47c3404f97de2ebc2eb8bac805b001c16a847708f2007c000802d27ea080c126402d800e0b5423c8477003e0004101820f005a00445a9402d8002083c003963b0366190400893fb05e62ebc5d68b9f17561dcc31f87af0bee106c027401f800206cc00f802d00ea117c43981e5031600040b3820323da108c21381bf211a069c9f58e1e834f12c40d681a72c8a13b4be782a11d1d079600f8aad00e904a60c5822880eb001c016801f00020b5423b816703664fd403a818b03ca04a4114c79d240e084e101827e8253129c30187b72bae1fac09483a304ea0a7c1fe41e5806217c40d9818b05aa11dc9fa88750f3a050c1018e2d2b9e38aa03ac2d508ee4fd403a41d390ea080c14740ed8d4203b203ad68110ea01d2016c01f000200b4003410f8fe2036a07ec2d505ce0b649008b812391013e3859638805b059c0d982d5005a21d49f58477009e00c40c580fd040647b42068dec81fb17c443a816705aa65b451f820f01fa04ec38a90fd24020b9c0a091d881fb0b5406f90fd12e2573c5f4404fa7f600b60b381b3005a03f4018818b009e21cc8f68203084e10346f8404f8be206cc0c581670f3a050c02795cf2c5903f62fc9455005a01d600880750406083c5b1953716c101d6008807517e6081471640758366080c07e862c805b059c0d982d5005a062c087887328aa01d410791ed0bb6108c213840d037e3a3c55d8abd050a2eea087c0310be206cc0c5816708ee1e742558a3f0286013cae78fb7041e10345f891e301fe127c7a2404f849e1be4816402d83660b5432085f900222ab412e968108ee13ac51f963b05e65e7438b802d1e0614a2016c1e12d02139c32085a305aa114c0f282ef2c2e031a00fc001000e013c16a847927d6074c16a846f27ea000c00f803104f6080200fc2d508f217e4a26810f05aa11e4321846f100a06cc41182f32fea007c0ae802d0b4908061018e0e821f043c16a93f508dd074e16a846f00064fd41018e12809f001c0278000815719142d182d50a5e16eccc682dc809f0b5423c93eb02ce06cc055804f04aa47b2027c2290c9202ac02782d508f2190c237800303a63e6c0cb87af0406383c9bc94f10b063f9479082950e6e3fd42fa8c5120ca30c20e9c2d508f2209441181b30156190c237880504f600c42d185f904ba074a0fac2e30785074ea1185bb05e609440ae85a5331a0b74380979f0e31013e16a847927d6059c0d980030156090c0fa804f0062062c13d91cd06c62f52027c2d504ba037c027914924820b8c95a404f85aa09742378479100a17e406f876908a216941f685a30c86113c22581d30366208ca1185bb05e6013c0ad810f0b46080408683ea83eb02ac001805d05aa09ec01880df03ea05dc8a441f585aa11e42fc846f01be0e1c12e86430366208c412942305e60b740ad83230896527c087c2c5042500960b8997e803308ac21283cc800300640038001004a5ce463e88732e72190c9f58aad0062062c0b7824128ce58a465f87810d29009601281f50c0a08dc43a93fb32da08140ac858b021e2e9c1858f7f0fe264444d3940d0ade51bc7a8410fb2da162c9fd803129e618e443a81d704c6155418582bb021e2bbc315900d1f5e405c79b819b0942584a15dd5cf069217b44d3940d28de3e82131c20505aa1c545f482d501be1c2c32e969322a908de11b82bb006200cc12b855504c63dfa15dc01104af08145d3423784ae00c401982bb0aaa0b6c8108555023205bc3d482370f020cf4bf792c685b705bcae780f50bda402a15dc03102de00cc3ce82d50e2a0aec160c20517d10aee16a80df0e161e1407a98dd22a5095e32080110e32162c1028be90fe264444d382572e8e15bc5f142a997761b445dc42578fe22f9c12b8bda83eb31f40fa887505aa0aa4008803103161c5414c816f2401))) (q (ReplayFast.packedGroup 6 0x123c1058c092b0e1c3c6a38031280a18ec4dc89c127fe2494c7194cb04da020c67c424b8006360c1d980031812203400184db05fe351c0cb84130c3e1ebc24489bb138208c4a1889251a42628ca6584e329e2092c67c834f2eba11d217fc583000635ec39084db27ea660423a8d5505fe348439b8a4d06b2270449284e3085206fc67c837b217913be26084d90975137600189a7281a187c1068cda89b3000c1d98c0889931edc30185a30c821afc3c987190a7a26aa1a6c0031b0634d45a193f506d20d346a344c180060d021fdc0031b0630246718d350062123c514863b07f6351c0b194d68977000c26d82ef19c512e686481272285114e22985de89571c842b789832e211296390859110350d3630f84890699125e289859f0bda5672219c0ff26f9090612086052ade10ca246cd851a966364693448b8f52000c271891d124250344b19573106a512c6ab97471aa510ce23f886510de09043028003109a10cc231846d03de122c6748ced19ba112420a84aa891711fc437800309b6213424b847f08c6000c432846d03de21bc120884d0916000c246860500060834ac38b3d16761054224443388661294257c00319c512aeac38cda894b11fc437800309b6213424b847f10ca000c252848a894f258c36585930fb2169c3e844a588fe11940f7886f104e0904001884d091a0d8424786050f5204c4210849d89c62474490940d12c620d4a258003041a6074329443388fe219443788270482000c426843319d233b466e8cd90f521084ab98483137627044b189252896138c670836926f22cc2219c00309b621342198497845a35fa219c0030866122e1068b4a88671814426848b2b0e10ca246c20d168d0b36001820d167a0b345994131800604c2245c003033608345a38b3d2bde2ce2219c003041a2cea1ffcd4d073234a2041c0830e810906001884d0866113c23f882710de21946c8820b19d209042318d3b07fe121e9fa94f11a960e6469343ff80060ffa120c0031b22356c242841f082634ec6a5846d1a2208545a38583330209041908d270e6e0af40df90ae890b1fe42418003042a2d1c2c19379064236146ba88330b1a02d44e08d4b124a660427183591a4d12063d78230889f303c4378c108867000c42687c5089e115c216847f10ca10cc9fa9625042a1204a78800309b6227c1188d208903000c5a14433909a115c23f882710ca120220cc42d0bee000c3d48231090655cc3fc89bb28c650c46998d1f083266046a243f99abe354c6ab82f38f520fe20aec42d0006136c5a58b3d0f5208c4ab98449078e26ec0f7896308da10cc59c97f505e6148c0ae87131675120621685f70f8a000c26d889f1aaa120c3fc821528c657545a1447f8006360222bc0031811113e001844f08a3082c671444f800621345fb800309b608b4168444d86c2000c2248d530352355a224c483300d111e0018c13180e302c1b081a8888b347c0d48d22887b000c6098bff17ee301c60687a90842160ca3e80bd181510ce59c857317c910663d68197268d102e1168e08880f144cace43ff842a2d1a1fdc7f112a10c260498f7c852f1fc43d4829706110fde10a8b4a87eb1444b0e42f199d608b417843f38bde1dec31d85d68777000c1dd43f197aa083c6b443e987d22f5a12cc77304b10f3e5ea83cf1ad10fbe1028e1087d332cc1078d6a87cb18eca2d43d9841a33a21ebc003168e085460743cf841e32c21e6c63b07931dec2f789a8878f2e4c0018b36874f1f6c3f094df074d0f160aa8c7887875a043ce43c190a2216465942d39afe360c4278d80830f061c42e88531b21061e6c788571b25031e063818705a50ef659d840f16710eeeca38b3083630abc8c881b127210ee665a841b1f3d0ed64c9840287470e8c67c43b19ad635a44278d6c874f0284052860b13350e4602f8390874735fc2158d62872304fc05043899d9e1c2c806429787fe0a5a1bec0ff099a580a1bac3752e8a357c2448d4086eb35446b684951a850dbe3148627099a51621b3c21516790d1e1b383471a3611f468c43679aa234742488d4285ff0bfc1a4c34908fe12346af43499a36120c695434788fe12146a04345842a358a1a0c21516850cf63008696820306840804339830619ca195d84b181d0c8e67486cb19c10c863908d84862f34ac3928d8885a7038c1694313ae82354424d8d6c85ff34746a884991ad90bc65a4820d1ad50bbe6b182e7841a2d0a170c209181d0b6e3bd97668597227c1658dfb0906382216cc2a120490b5e0268ec885a30b4466f8b31042a2fda168c973167e082c58942cb891e126c7df42c596961c8c59b42bb97fa1c8c609426d9b021c2c6864175969233ac1048c10808b302467182091685008616a8045015d00360d683fd329e260403381fe800b00740ba8021000a0cd4006823d0cde5d0c136427f851e00cc13f803302d20a64c3e89a7281a32fc612977519390a867e9849b1c410a7e3f880f50abe0a7c0f588b91366644214fce1f1fa2126c38592b905c6490a147ccc1050b080c710427f81ea09ee65f82031c3d053ebca97a105a20cbc060864d029d09e60b482e10b110626008845b05aa0f6c0c4869f312a0074a9685288313591416a818923ee003c131c449059614a212ac0cd17d1094e066969531ba2d7424d8e44849f03d45f3424d87ba) (q (ReplayFast.packedGroup 6 0xff40d98169051e11c6008846708b611a438a81890042001423843fd88ce116c2348fd319820cd60f783b309ea072438a83db2de20b92084c01100620f340848d151abe1c2c3fb86151022353c0b184f52986304a084c01100620f3428681092b8a3f52084c77b0c7617bc6538c5f30d20a0c4d886c30d96254c65c85b10b321542039c86d09d6119c23484e70152213403981ef0212364c28e8bf48213119c42680a909ce13ac436807303de11a419a8b4906c642cc0938108866b119c0f7845b08d2149419a85f90c821c6438a820f13ee27cc5e582030a162d8c5cd84fd2caa014c295433583661ea422d8469006218f40b482032ac21dcc009820f13ee2f2c5b1850b173613f411e8b750d9a0d74af591cd177a0f44ba183fd066a5a4211ec23d05725fc436195eb1779149623381ef08d214942fc864106f22cb41b180cd024342cc89681212caa03748c0452588b611a401885ef0a4a2f2c59683b303922d8c1ed97c70d861b3415c8b748a4b119c0f7851d819a0d8c084c46701be44b2039c46708b611a4084851d00e62d2c28b8d1480e7119c22d84690e2a01cc59e8b350e164bc49579527092a12641ae83db16762cdcbf88b3280e711a423383cd00621c5422d80730e165e2a039c6410bf2168c2fb87c51a16161c29086cb00e657acbe390c71a12335c0ab81ad2fa9147628e820f17161c2c4b8871501be450a0c6c7c502d2083c0c6451d8f525294288803089fb591427e45118f5217dc10785110e1600d44d389ad281a258c2be87d70e361b0c38a978c8a231c642c586410bf217dc2c38b7f0d961f641018961137616f45a78b790afa14445c2410988ce11a4084851b0c0a561c0e4962502c6060caf980308a372fec28b8b128213119c22d84690212143462f8517165d143630295870392058c0c18031323e57cc3d68f928213119c22d8469016211f4084850c879363ec09690c2821318fc1e480310bf2190438c858b02122c6401a89a7135a50343ec9551164a5d1c59441098a2e042462745178e160d8c38a92ae82131c642c586410bf21fc42c386cb0be61f6408489611376315c752857d0a231c6c1d4450d962a305c3858363019a4abc180912c88fb18fc1028b21163212a4bba40b18392058c0c183f3006102a607f80a9016221d422bc86f1fe10b5e23082d708ad0fbe1d983ee816302a407f884d0a1a40046b4882710ca118c23690031f8a3b243fc847d0162080c70785831fea142c9bc8f211fca66041138f9a8a171fe429240b18162142a23ec0ff0a1a35a45ea820f08f914360548469204112e66888363168d097ea0c81ad01a6077c0ff888904b6097c088447d840a142a19bd4331bd102a64068337015211f4273845b08ce21b438a90231fa23b5c24d870b25e111f619b847d0153192c07f884d10ea21a430184b91ac618fc0eb8ff319562b5456b8adb0fe20b0c27a97e10e1e07440e48f970062064c0d1816302fe1ebca37859f30aa009c4dc89bf1fc202a49b493ff12ba17b4cdd987d0dd2250c3bc87830a2912e61018d62866f0cdc25c850c8a1f0ecc65f450d997e0ecc70f450b9c1e0ecc65844b990ea03fc70483f1876632aa19bc80d109a06cc19b83f108fa139c22d846709d621b40088715006212e41208e2d04fe36f2120c4671dae1c2c12044b988ce1c54674826d0482344223ec0ff1fdd0fc640680ff07e2119c38a80df08a22f9c76b870b0539114606f8715168e09b425c433781fe213443a8869066e358c704880d08a21184764870b1fe6115e23087150b0653c439b8295261111461d785830c7e5f947f98ad51f7e3e5c7f58075072a4fbc39089b927fe61f4384803700621c64c13858b02463f821d7c5830c064fd4cc087b7035a1cdc2648ff31f7e3c740188295093205a4979906723d20f7c1e880d108064eb41af433790ea03fc0f882ec861f0e2c89942ed90ea358a120c1892a4d088e001836106b2341207fc4db109a115c07f8223045a12ba111c00308a235fa07fc84d0482114440684db10ee115c284800304460ecc005957101fd088e22b8583002a090440684db08a221dc239847900f253c49fa84c503c25144b22993d0bc206ac18694f70c9a054c1768739048d03fe406800309b60ecc00580ff08c2131453f94512c9a09b438a85e112660c34123864107a20f4ca93930b0ef6303207fc583002a203400184db08ea088c1a783591a42035e26680ff0866158406b936e8447136c40684750766000c11187ad181235542fb847d0aee03c41d7803119f21dcc2fc8641049a609cb9490a906f65f2a111c0031a8d002e2c1801527ea66042a781ad0996555c23a82230d7a002c12f83372c8a1cd41bd823929ee0c3a284c0031afd140600185008a0b000ca51445784821144001845707660f64280d94719c50f6600183d9168d115e001845689ff000c27dc215181113d6302958688af0d0422b44f387a21002244c003091e122466d44f180060d841b48b3489df000c1b28369166511464348241101a000c26d884d09de092c23982ff1b060e6630180030fe2338c1cc8c0907f653e4bf698270e32351c6bd8d6f0b1650143d787210a2626e4aae93ff0c2220543b9950f057d0e66001845085ff000c9fa94f11b06000c69a8d4707323482125c4bf0006092c6c18603101a000c3f88a4319c6) (ReplayFast.packedGroup 6 0x29846ec961b02ce036cb4794810f561e9c84587f50d1257c40174315909a03fc039803d000e2194434823f04d211cc65882f385e619042d1830d04010bce7b68cb1058b059c032426988e6001c133d4ad048f102c7f7423f80e600f4426800710ca11cc23c80ff047e099c12383e880cb147c032424790d22194426826916465b3c9fa81e128a229fc2628bb303fa06ac3d694a5048d09a64348865109a016e102820f184231e49fa81e128a229fc2628c8903fa06ac3d6805b048f00c438c96630af2091a133c23f00e600f4426800710d203fc1e7424784ce091a11fc0ff00e600f4426800710ca11cc00381b9a95a03f2071c2051c1100f6039884d10da21cc43a8007007a0044018879d01c605960c5810502be0f347c28c13126e47aa0afcd3d02863042082cd3b1b1e303c0b586f881c7004401886052b0e07240b18d7f2c4a57cc6c0403d80e62134436887510e613ac273803d000e360a01ec03d01c6001c0af8ce32c8a08fc1e4816508ba28fca1d93f504de176c2fb826903de35341b1849f216634a409381b9020a44b4a9f91cc84d30f3401886412cbe1dccae0899727fe09b4409423f9692602c58985f72ada1c6c162872107522d120b2c477000e038c01e815f19c659141e4823f1a7a35746088523093217dc6a68d292e8603240868d0102ca361a11fd645000e0f3401885f90c82597c3b9979901ee17dcae0956d132e4ffc11f90b3024e00a489640f7ac8a597c99585c11806125424c8c0101ee2ff20afc26908ba09bc2fb82091692602c59a815f307109be28d8c1084d31ea41348b4916722cf4589991d062909a61e4849b0412300a090c49b0942350201ec0e3000e1814ab79587039207440b1819304d21174137803d1b26345469f8121169509be6758cd91662335c090c70b0efa0d8c95992af2f3a4efa01ec0070c0a55bcac381c902c607440c9826908ba00f45a4980b16762cd4bbc9838807b58941e4803d09420d8c6a690b32be6049c0188641024109a6b12826f1b26357c69f8ced04d2353a137c26f167a33746a084a1079109be1378cd92bde336a137d775093626e41e488f730162ce49a28b3a81c7001c69d8d8f1b222d1c3f883c9014e303c06d80310bf219040718ce92c8a597c08b845d08a1045eb228d8f1a761fc406d803114a211dc6ad932b0a4612646a58d2701ef06b4478800d080203dcba140e384122d1a053c6052ade561c67484a11a9501ce07f8073014e358a05ed06901523e7c7fc8fe9032e0f1a054c7c5022d029e05380730152038c13787c501fe21341f1882710ca118c9bc8fc7027a3ef43d48583289602f47e0426184c218ba137c43901c601cc07f826f0b4617e43209827049a0fbc4118825103a11b417c85d11d92199c19782dc84df213407180a900e608b407f803107de209c432846d26f209bc1fa858305e63b241fec58308721f1444f850b022e660478e42f3996a32a41798cac87eb17bc21c87c51c26381c3fc82cb28c509be116826e87df029c03983e381fe3fc21e3c64714890a0e1f18bc081c70f1c03980ff0506209440e882708c611b45e08ec901c60f8e1078c98878f10e403980ff0506209440e882708da3b24071833583e232aa071c6052fc207240e8817f07b617840d193c705ba427c07197028507029c03980ff17ae0fbc1f44277a35e522a053c0a701fe01cc6b14195845a337a053c0a90f8a065401886410b46029c039880d10ee03fc426822d04ee0a0c15ac30d1c110a0e03980ff1f7d09de05380a90f8a065401887190b2e0054320824d304e2134039822d062217e4406887701fe10e423a8e09056a002c141877304ed0ad63619873302509de2d183e321520614332866d02ae534c261883d00d60ad4c0990c724de48e413b8e78832b02a405380730f8a203443b80ff109a0654116877b101a09bc16f84611d921c54385861526160f7ca938c210016322216fc80d1bee326400594a50f5a3e2a137c3b31c1106563bd880d08725714c8f828308ea058c36186cd039209bc61c41158ef6540c14189ad0d9a258c72f87ad1ae504261b180cd259a0c0489b40a780e603fc6b180a9109a03fc03980a703e20fd4084811508c2065464c4115901a3b2423a838707161c2c9d8861519122ecc1d982051bd1042621c81951955029e05487c5109a03fc039880d10ee042419a80310bf2168c1fe8461014e083c08a883d2d9a132c26683c708e208e415c82af0d7201aa08ac0ff00e602a43e2880d10ee042442683350062083cb6681152fea1dcc1ee82830d861b3415c8b6e822b27844f187190bf2168c1ed83df030a5ca49b784fd078e045416f847196de5edca638bb2822b0ae415793bb0a86098408a43fd901a3b2438a870b2a4e4abc06f83db2f7d0cd60d994a52b8a1eb410796cf178218c45d9410981fe2134084833507eb00c41bc8caa866b11843bd819519320a0c36186cd301e30e20cac3b30392058cc8f804e82132034764819500620de408441959d921c2c406877b102626c44a9983302c60724084c517164501ce05487c5109a139c234845b08ce13ac4368073002200c42cf85ef021207bc1fe8d5d1b260cd4608819519d611c40b1826d298506563d48649032a5f1cbba86c30d9626ec6bb83f512b10ff6233846908b6042481280110062119c0f784690f8a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b2069d6450b0e28b451584391c6634242908031035a521c12f85f903fe034c085862f051103664d389af281a26249f795c3094a123200ec46708b62c4c6088c0318262fec38583630ff2003401885f90c821c5406e8314801b303c31d945b0bde090c4d386c306565034a00955118150026000887310da13ac273802f109a002406c800d0039040e21a84fc803b119c0f7842f08b6083c5e58b7517ea27cc4fb850b173608f427e400d805e002406c841b08ce116c000887310da139c426801d031a00c41888715041e2e2c5df89fb0e1600340c29088803b18fc017800901b2106c21785f708ce116c000887309d6139c42687a90fe22e2401883110e2a083c081870b21120f6c0c2801d01be14a2081c587139e38cc5be86cb001a23fc0c2825881b30024233845b00020ecc43a887310da13ac273884d01b2317c6698b2f144e329c512870b06c6033431f81d90fee205c4d889af116e254c47281eb05d6058c15e8c7309fa040c2fc86410e2a595414e41038c7e0d8c3858467006217bc3bd85b102120f4c7fd92a308764ae206cc46700020ecc43984eb01b207bc59680df0e2a0a6418a40d980121ea4233845b00020ecc43a887310da13ac273884d01b217e432087190e2a040c58c89c513862c842c28b1b09fa5954b3c805380a614a2081c6410bf231543858363053a0376b2a812c81b31fc431f846708b600c41f9945b0bde1dec0b189a7136226bc21c8243035e50344a988e50e161b0c36586cd0afa55442d8874501b22c94a008b2881b3119c22d80cd02120bac1e983dd1ff64a8c15c843b186d0026233845b00020ecc43a887310da139c017884d0162002406c962a801300245f840d988ce036438a846708b6083c4f789ed170e2f24385850b21121d3c5cc40d9806205a431f820f049d02c64268b2b19a2328c62d8ccf0a1600d463789a7135e50344c493ef094a324cc6c8cc6800321cc43684eb09ce00bc42680b10002036400380dd020634f408fc4271821040e00387190b16040c22e825d023e14945ff8bfb0efa103c212983918022fe44d397f1281a0aec2be41038a4a11dc081811f884e2ce41048cd882072ffc5898bf71806103c212849b2eea30045fc8127137a0bec4c482b92fe21b0cae88bfc81bb21b442680d9000e000443a8b4705c233a206cc00110e611c4058887308ce1c5422d8311000221b427584e7005e213405380b701b2040c06e82091695040e5988cd70e160d8c076c1bf2175037606e820916790376104849b166a06fc38590cc81b32c4c5fb8c0318262fec24d870b06c64ae205bc0bb085e106c06c8203016d0366101820f169e2d5c5aa8b4d0a1626dc5a840bb8e32162c08186410bf21fc423e8b15182e307c06685dd0e160d8c28591330e363064b2a80d901ba02ec1a540a790ea047c0e983f5168d000605885f910ea21cc436802f109a06ccac383790002029c056cd3d0a36363a053c0b10bf200bc0e8819310da21341bc81b30002561c43a887309d6139c053815b015a0ef422e802f10da0de442681b3000217e4ac3850d03a2068c0e4818110e621d47a1864109d6139c0928d0914661c2c1b1939b01da0c54096c0dd066d049620784a11a0e049c385836306024ae2056c15b0a1a04b4056812482b733642078cda815b0484bba935701590496697840f1a8102b60ed81f3024a64ca053c5f903a2068c1bc81b3000207240c0839f1e86561c69d8a4f1b2233a427a8d4b004e029c18080ad0176356c22e825d04363442058c03110ea21cc43684eb09ce00bc42680b10f3a001c0ad815f831614b40af8d8e8a5b001c31d851d0bde1dec292824327b21b0c29189a728025034aa88c0b084e34da292cd3f084e304a291c32b0d96109c699451d9a76303c0878d9082b700c43029587039207440b1815b2d0a13d4286894f1a7a146e2078d4c8a1b34fc2078d4e89eb2d1c6c880a7024d04b659c8b4b167a2cc40568b3a816300c443a887310da13ac273802f109a116c2338715016211c41f785ef0e2a037c3bd84390e160c5440989b112a660cc0b19527164d02c623380df08b61814ac397e1039207440bf83db07a2068c05881ef0a525c0c060812d17d102c60e481630c7602c406f96c50e16637418a913d22960f9c5dd44cbad862e1a238c45102eb051c0ba44518aba3042081c103185d10e631d85870d96090c62f818d1a290fbe08f83ef041e0fd61048ce887df2d1c1018b6087c736446ad849b19d1047e08f8c0e834f3b8c0d38ec281631dec058983327ee26b4409941f0e163b121e7c7250d5d0f2636582db85b60f9219bd931230904b6096992520f904b60968125025641d218ac363325509a65ac8bd917ae2ecc5f2946f0c7609a214ac2951e5109f67cb93ef28de3f4a093c127025604b483d4127a25e049c85a4269a7e261f211fcbd517ca2c8c0a18ba280e701ccb6d8f9e81db168c076407384fa0cda01ec6050ca6162c9bc85971ac203ac6b2402f805e03fc01e8d62805f00f403980ff109a001c432886908e608fc134802f058b0b1432085a3061a08aa162cf6f058a32ca017c84d01fe01cc01e800710ca21a411f826908e611e418a802f056b19042d1822d056900be16a80790a3e1e74018818b045a00bc2c181e128a21314b228015327a06ac03294f703d2451a017cc2114c6) (ReplayFast.packedGroup 6 0x32c38596f720c6199cbe2832e8097119c06f88730e2a116c43a84eb09ce0004426804b0ea61c64b7c8031018207bc06b82e51aba126c67540c181960302025c46701be21cc22d860510ea21b427584e7109a19342cd85210b0e012c072cd8101af028c12a8e211796126c8a0404b88ce037c38a845b01961c2c126804b0061034669d83e30f0a4bd2065c70b2f8103061e696c4815b3b8c28b8bf2809718ec1e6987d134e50340258d8517da0814712404b8fe21c84776983d0f4a012c03ad3e3034a13ca025cbbb0a2e069a024d87d005f18ec018400d8c925042002c1ad2b5d000607f8001000a358a000c005000200bc426886d10e621d400880310096003403a845b08ce09b438a908902c6012203ac79d02bd012e00880310c0a0724ac381630096119c22d80488097058c0568d7f07e61432024c26d1afe36041f988110fee357a006cc1318221fc4006400580920014000802f01fe2134025886910de001c03a84611d921c54026801f0b0653c439b8295037e435a03ac04b10de001407f8ff100020014024804b10de11d406085830c0608a44268869000e00bc07f97e500ea66040d687b7052a1cdc2648ff31f7e00c478e81d90be205a424c95c30bae26e43b9947126d2110433c81bf071a13e481990cf01a2100c9a7835e80eb180c11484bf000e00dc2d186412ad61e4c38c982702c6061485482bf0cce19b4be285e70f4a534ca09847b09a25e7c2198637019607540f588af281a546c7f94037afca160c7f98fbf15aa3e5c7f5803100ea1c842f88169072a175c3c18036818303fc00f404b809206cc0028001005e03fc426804b10ca030406b93f503c2131453f964d01ca03b67a6934081cb118476487151266013484483d10685035e2058200818300040028049009621940d9802f01fe11cc23a80c10b06002c00a80e505360dec11c80d7055e46449dd81ab03fe05440fc883d0c9e16641aa40e58366259c20b8f9a8183001400080490096219423a8473005e03fc426822b027a0304116842f083657146ce8de900620dec11c975d0bf21904c1382610571030607f8200809703fc4268877000e209c231846d003e3b249bc8fef07fa3efa024c00501fe0fc4024800501fe030465580ff000a21bc7f8950f0c062134434800703920f7c3f486c3000205fc0e885e503265f8407f800510de012c061834f000e0f440b184611d92013411484bf03ae039445e89850ec61d742c5871b07aa189431386290b020a54076814d0196079c0f58459117211ec4d981f3006a15a47fc40edaca60cb4c9e40e5a7fe00d47f9404b80022134434800706f2180c0e4817f30aa543c1ef87e903a2068c2f083db02c65f8443780ff000a1184764804d0e2a08a425f804b004e4e6c35180e503ae030a072c84d0c9a165c229852901964e9c0f587ef30b50306000804910de001407f84751956180c43484bf109a001c43780ff29f20724a8781d106f25f8426983db07be05fc0c981a30fd2615406082f706f60dc4b7780e51cfe3c8c8028f9d0e46624c44b899081cb03fc434807309a600bcbf280c3109a075c076814d01ca07cc46189c11fe650147cb40ed8b2e050439b8295219e49148ca828d30e903060e4817f0096020ca7b80270296030418197a32841012e3368675318e1b82024c0ff000a0fc4002800101fe213412340058002213427384eb10da21cc43a8011000e12fc233804b036603b407b94d30e2a00140818ed8800b0044018816908ce116c0c48021000a012413c4103800e0044018816908b609045c482c681ef19b433f8799002503b6025884d10da001c233845b00020044018887510e60a140b481b305d218f407a80e384fe314a025c001109a21b443a887309d6139c07183b3002200c40038467198203b4300859926f2054c0a886292a5a07ec02593c481db160c2878cc30ef61a52071c00109ce13ac426886d000e116c2338011006221d443980e302a60544a9680070d3e119c22d801101d9038e426858b0c9e165c2cc80e301db3304661863d04fe04ec2c340e38e2a001c0e4816307b6038c0769025201a4084075c0eb202d03b631e829f05d1038e0f28006803b1fdc47f400181fe000400e8d6281bb06b43b983d304e210044d384c7281a570c63340d3a95a4fd47a6401d800203fc00e8bd0819321941f4401d8002007407f83b3041e32aa033ce0f084e376200ec0ff0002358c00080ff01f900260718268800300bc42684e709d621b443988750002002400383b3003a34f408f8d8e803b0ecc0039645003a034c217841b0a4a109c6788d2d146228bc59c93f5035a23c4a43852d1a5e03240ff86c100ce00c468b80270bf21264b2a812681a7001cb228d3b168e364428e840d084600c46a58cff0bf2190438c965f27ea06b4064811703fe349ccab835b2cd900761d980072c8a00745ff8b131826103c212852d18022fe401893f5035a521c06485f90e3211dc0ff8bfd0576655c07b835b257500765278a5132a6303a004c00110ea21cc43684eb09ce00bc42683b308b6119c004801d01a6363c6c98d5d03de294c52a842f08361ea46808d4d283207542a681031a51034e42684eb10da21cc43a80010012139c01783b3003a119c22d8d7f0bee10bc20d80d30e1603741b18353138e27245998b3b02062cda06ec4670e2a)) (q (ReplayFast.packedGroup 6 0x5c147801101ee119c0f7803129a60624660804302d2008200bc095012e1b9400b801b15fa654c150401ba56e0d74748400f90e6119c4268001000a1c5400880310c7a13ac3f8800f0bde253c12183e50d96269c2c3940d0e1615f43a2874303d244cc0a292c0801f21cc233884d0002139c4368875000a116c38a8011006212fc275801b01ee038ca698ed7001e010c01f8262803721cc233884d0002139c43a800508b61c542758095012e006ccbd81891dad006e00d80291fa2126c70f40298dca3b5c3859315262e1d6495c401b8b2e3b5c01a89a71fa2387ca06863520290016436884d0036001c6c1886d109a006c00388731b0221b4426801b000e001443a887309d6139c00087f1009611746bf802900de00c43ce863b129e17bc3bd83e50486269c291940d0afa1b443a18745258606ec2ca8c0a805335fc029860529f665ec0d098952c8a18a4020818f0ca600a405f85950749014e029809b1a6a109467c40539a6a355467198051add012e436884d0036001c002887510e613ac273800108ee1c54136804b1a1a014c60484271a69014e38a826d00965cec5a1826d0e2a0d8c95c8d3519c6128c25084250efa34846a38cf9259a096cb9a809b2b2e57fc158404b813e344200dc86d0036360c00d887310da409400d846701be21cc38a886d1db61c2c14e8bea803721cc00d8d810036119c22d800510ea21cc43684eb09ce0004426804b0e2a037c13680a1013e011460480530376253a050cd11166a28ac5168bfb0142082420d803119ae34242fc86410d0902862c38d1117f617d421c404b8fe2181438a80df04da00b4018863b102e269ca06804b013e17bc4a797310afa090c0b1874527ce5cd4899812119b61254b2e409f81be12e4c6e91328097161c0258d108037119c439871501be006c04f81ef17d20a741078298813f006c23380df10e61c5422d887509d6139c42687f1013e1c2c01a829d134e50340508be70afa1b4438d8723014a2e24029c0310c821c641268052814b2ca41d48b1a8143027c00d846701be21cc38a845b000a21d443684eb09ce213405380a10159027e31f87f10036119c22d800510ea21cc43684eb09ce000442685870a42029405b80b10f5217cc365843911fe00c43b985f90c8209344d2972925f6027a058d5dd016102de23385870e2a116c26585f3087202b60188311016d006e23380df10e61c5422d84eb09ce000400d81ef05823884a7d997b312a59140ef804107b6017cb818528803700b401880df10e61c5443a884d0c7e006c0258587129e0284051c16332f500b63028641030606f401640a1806a269ca06857d0e1618fc2f7824304a61d14899404b8a4217cc36595ab048600c200dc0df10e61c5443a801b0e16637414e914b179227bc4f6849b32a62d8200dc4cb15120392002c87510e621b4000884d00360014003804b08ba01bc018879d02c901be2d1806f0bf2190438c89a52e8e1514b9497152f3a5e641f5404b90da2134002800710ea21cc275804b0001001600d887510e621b4275800108ce1c5406f8005015a035c0188641049a032ccd940058142119c06f88730e2a116c27584e70002001413692af25e2450cb2e812b092a272459a8b49138e2cec27480ca800b119c06f887309d600140f780a317d10016050846701be21cc38a845b003621d443684eb09ce00040388005006217e4320824d134a032c2c38521014a027caa997d32fae4dba002c63f01be213400283cd0a4202c42c381690146093a050c46701be21cc38a887510da13ac00080a1015a035c0188641049a032c68a8dc1040a2e2a050c46701be21cc38a84eb017602841368641049a4abc8a181f502562cd2002c84d079a18ec0028b471ab6344406c9868800b21341e687f1016205a42f895dd3222083c4d389b117922f74455850b03862e6400281930af50016a0687f117da163405a800505510286426846710e6006c43a803109d602ec050817504dd02ee00d88730176051c22840bb88ce116c00d887510e621b427584e7109a028401880a70e2a144405d40a1879a0fba00dc87510e621b427584e70002213400d80070096117406080a129f665ec0d098952c8a18a4020818f2e8e0e9405f40a18c0a360c6c080a10c821c64ba3858b0d060e046bf8d6f0fb21b2c4dd9301255a1cfc2be40c1802a00a4060997b0466654a060c0c11b0500a600a86050c821c644d2859b0a8a14fc04d8087005103060508d8080531814b9497152fba5654bcc97852efe071c0e2817b004e00a418197b92f9e0b2413540a180621e741e680d080971c5406f826d22864abc25c812b166a602c29581f52616010c43e401b90ea21cc43684eb09ce0004426845b08ce1c5406f801b018256ac01880ad009665ec0d09895021a01042a9805f0a56028476c97d3079a03965459952815b037c06b80df0e2a03fc1ee96f926321dec05640c18a425d1c2ca85870c4a14ac28c810726c1012e06f88730e2a21d442695ab0062012c07281ee8097037c1e68d7f09961c2cc6e9142803721b427584e7002a030402594fb32a662540ef801b2dba0442060c46701be21cc38a886d09d6000406087532df203fc06bc0d703dd03fe0658eda8183119c06f88730e2a116c43684eb000219342cd85210136161c06080d79b26028c5fa40c18a56) (q (ReplayFast.packedGroup 6 0xbfc02b8ce3091e01242cb97ed07aa18e40018d3519f200c420e83650f0a138ca5393da80931fc40018d351af633e4390841d06ca5324419403d801200142398021007a21340248059000634f46c98ceb32f24fd41ff4059869a12ba024c00305cd00f643494ad07b100860048005109a008402c880d104e21940038d6d007a012202cc021001200142398d63109a001c434826680430024002884d0042219402a40218012001423980211ac61f140dc8876804300240028473109a008402ac0071ac5008643494ad00410026302800500022134004805500b2000c0398095012e08b46c0882710ca11b432984bf29c2162c2cb8069013e6572039c05900aa00243028005109a01cc412882710ca118c23681ef0976194c0518001034202e400180050136023c042997b0b360f6c0bc95b32e0614a416e8387082a05b4ba840a380061f146aa83a308921dda044c20d19c501a66768ce500d23382039c059001211fa02cc0550f8a0024302800500022134039822d00b235ac51d8a3d19be209c2b340598002025c04a8605000a21347f88825104e219423683830ca612fc2c58149028a165c02c995d04420894294405980b2384a039c0051ac60024002807310ca3fc2040d8311cfd01ce02a87c50c0a00140008071109a21dc413846308da16fc01880fd0ca62f44764863d0b1605dc0d087c506c665ec0b18fbf113e07640f588af116a503445295092b5a04d202ac00900aa000c6bf886f1b010156004800508ae3fba024cd6b10de35a2016c86510d24002004c0050002213440680090f8a21dc0168095009208b402a800319c60674a5697f7068e00c4001877b01460cec67a4055845a012470494ad006201546b1402d800a203400487c510ee0004426802d08c236e4a568073000613c4044871504da020404d838b255e105418d408186720202044c00300e217bc3bd8a8d0e16204c4d689632fc60a2c59d8cf301360acc6a24073800a203400487c510ee00b4a568db908c200044268ec90e16037c0448d630c0a00c432089a503065ecc29080728113037c764870b00e21dec40989ad0112358c039c80d0e2a3b240bb8073013664d4187408992c60c7418f85932fe500b6004802d0006022408d8d550062028e14880a19362254c0519832811300b4280800881032f941068074805b00140168d62809f00146b1402d800a0024426804f005a01567df80538146647a027c00500120004027802d805a00c2027c84d0ef617bc30280530136013cc8f950302c626b49f1896300aa0454a668213040a2dba029c77b0c7e18147df991f02c64f8c1618de900a637dc3d685f30d960072039cbcf040a381a004c005001201cc434804a80e73fcc02bc0031b05012e2848fee8093025c19c4021847635a2004c80d0c0a0014000882d10ee1c3c00484bf004211840248073105a2034002884d009609b46b1805707aa18e4c3e89a7281a187c6a340578002025442680050096358ca708489101a09b438a882d10ee162c0a485972572135c6718057095635ea025c0031d9200d406189a7281a51bc17a4021800a203441688773286000404080970112025425f870f0c0a11d405080210f6e5d2c9f181a5009653dc01383d107be1354164840313560dc4132942131e9028641684bf00e7027ccb34021800a000404a882d109a00841ba8d6319f201be6a384111aa90086002882d0002025c4268003018601cc0eb863f00061fc4324880d1f2e00c413e819b0b3e26e44df93ff12ba2304138987d03e62b547f0870701660082004c06f08c20014406882d10ee1814000884d00920024cbc93d727f2645c1c3844b07b6033c38a85291d92000c68640498f6e0e4c9f181a507360f7c1b64009901a00241368d630092269c26e940d166251bc59d4009901a20b40018ec9009a0022037c005101a20b443b8605000201bc9fc81a107a20f7c05087b70ebe100cb0589aa814300140508fbf00063552050c005105a0284268806f08f600c40008005101a20b443b93f90082650c42680a50006351c00181a10c0a104404f8a4719f256042d08754814b0c140008005101a20b443b93f900820684ca1884d05da2f4404f8f9715b656049f781f90d8e077c22a8fe080df001403740a1800a01bc04f995315b6000c523409f95ae000c52140759c1a000c673406f80de030c671406f82520bba029ce0700063382025c7b700e900a65e78003168100863c187790b3e17b428a959c80370cbc294400f879a06ec1f9400590ea21cc43684eb109a00140088031001e001c6bf8d830f3a36042f787f10c761dec12183e50d96269ca06857d0da21d143a192c30b2e16646b8400f90da003c6c1800f08ce116c0028011006221b443a8873000221348119025002f1dec76d870b102626c44d6895312c6005ca458cc2802f17bc04a8097058e058cb9a80171d1260c47d34017863e1eb47d8400f90e6003c6c08005002200c4426886d10e621d422d8467001e005c2f784eb00021fc431d877b04860f9436186cb134e161ca06870b0afa1c6c3a287430e2a416c96692c107ba05140a78528802f0044018859f1b1e073c6ad8d110c7661a44d3940d27de570c6a58d27330233a41f195a10c6a20cc2ac8d850e3604ca007c46708b6001443684bf10ea21cc27584e700021c5400781ef2042) (ReplayFast.packedGroup 6 0x41cc020954d03160944ad298b32a3e18042d280ab08960fb4358845280b7000cbfa82151672050c5f24059809e00dc00280430f8a21dc41380130006213402d80590b064de400d9981085a0fe420c8d891af20a1c695405b809e00dc00280430f8a21dc41380130006002442698a52c4a0dd402c858326f20fe400d84191af234fc6a785ad2895016602187c50026002401b800510ee209c411884d0036203410a815c809f00dc00280430f8a21dc413880d0026000c004800100e22134231846d03de013c2c19379088e10b42fb844d07f236246bc86cb0b1a5d947668d2b127e660449283752e91013e00280430f8a21dc406846d03de118c0098003109a006c1fb842d000611241b340438026000c0148009109a00b4021880d104e21bc432844f19d236449bc8d75009e34ec20f8485090e356a027c0030b063614289858d0642118c2368d5b1a221fe45268227137226f46a59471129266042b58d270c3a572a021c0130006016401680130052001423f804308e60bfc2574043800a21dc009800300120004426803700864fd4a788d83000630246a38d2108261202021c4bf0006360c01ec5830c06000c3f88c091aaa027c6bd8483149a26e44e093ff124a00f43db9981035a3484264941306b200c42718a5f08521dcc67c89ab01160a94b28839d076900f60018d550906351c037822719f202646b74037805212bc009402d8026130400dc03d0027013c0098009000a213400d800710ca21a40168cb31ede11cc21382c50191006e009802900120014000884d00e600dc021805b1046209440e882710ca118c2368ec900ba4de403380310b4617e4998871907b60be42e881490cce006a033d3790b063b24033998100d23f1c7e08fbd1e160d4c0d44069a6f20ff2033c0a9077202f202ec0050052382202dc0090052004c039803700861f14002800100e2213470888770016160c7ce8ff70836016c01885f90c82609c38c98eb1fce162c0b186cb0b9e5fe202dc7ad032e106c2fb807102d20f1c0e18fe7111602644d080808087001400080711966308441388650b064de465a8cad195217cc365858d0bd500de039801300520024002884d005a00dc2c1804300b6209c437846308da4de48018ff51f8a3b247f287f90a16163405a8f2133023e6a02dc00500263fc2021ccb310de32c201fc05d196100de708886f1c1d004e0028d63000a203400987c510ee00a40048001109a00dc03c847908e600fc021858327ea13140f0801501da64f4a6982b50116023428f879d0dca604c982404399561f144068dd900ce059c15a8064807f20343e288770086016c2d1803e80b71f14406879d0316083c11f4043901a1f1443b884d18422c8c06987c500b500de002880d00261f1443b8029109a01a402184611d921c2c01b80310b46190418680051c11010e0398005101a004c3e288770052000423a8e090b0600540218031008f168c2fc8641134a609c38c824d31d605140a483df2e520be4cc486670cda0c0c26194d31076031a021c00500e6203400987c510ee2134004802900d2382400595c505be106c7c5403f8c820c3410340378ef609da009c013000a0bb46b44013901a00a40048005109a004c003847310d232c470793f501da0bca009c80d005200140008069006e1184764870b00e600fc70480051fe6160c00294f1052a1cdc23088770e2a3b2400482d7037647f41ed83df046e004c070403f9d9221a45708e0f15c607842628a7f29a617640fe87151266010c01f8528806f01a44068029000a11d40398037010a18fc40680050002213443b86030f6e38241d79981035a07040dd84c91fe63efc0188f1d0bae1264ae18773137226aca3898fd071a671201bc005006e21a47f740378c7e20340028001109a21dcbf284bf0c06382401b85830c822694ab58793049a609c38c817d05f20afc09f81490cda1a840ab85e726de011ca0984d1066659441398e7b1cee3a041138e5e810b21a40058e0e80e700140f8806980120014655405788ca07ba014c029041600a401ec00300123022014c0051ac600140048021840632aa004c021007a21940348777004200f44268001000a0024411882710ca01cc03480290f52000c69a842104623484cbc8ce28053000c30286530b1600a469f8a5914ae357c676842132ba2d2c02b809b045e02442a28d031b1239043668d8d2eca1e04695833b08f613f202bc3690842000c52b8a590c0a35e4253892125ce138a014c6050ca6000c042808f084200a404a80970b2e42441fc87f90906015ca5f83650be633da014c7a900062cf4ab98057137613bc4b1809b289600a2047ca31167228bccae8cd8810b000c1b480850842122c02b847b06920dd451b8a3919ba6254202810d01220fe2042c36900063364697805708561414678816d0136345c18c8d3280e700f443288270042000c0048605000a2134034822d00e61194278820d16722d2c21087a9091e1272039c005109a01a4116803d10ca0084001800900020c4c0988421041a2d2c59e87a9059a5dd404d89bb2cce00a2034c03d10de142401040578906122a01ec02100060024002884d08e600f43e28877295a0bc4004800508e600f43e28877295a1404010403d8012001423980210006000401e809500ae01664348d7e80af000c4268d810006)))) (q (q (ReplayFast.packedGroup 6 0x6bc23d84ed06fe4b1a020c009005200140009619000e119c22d80410c0a2204185858b01d64032020c1ef2c321ea4660900d051e3f4c36585852bd63cdccc08fae800b00a40048041000a000415b40058fe2000c1f98169043a0014205404183c60022014c00f17d60024000800f000e00a422d8040809b1c5406f8b190532661c8aa404197d201f45e280412b8a2c9a014c0090006003c5e84009801235fa009c85120410026014800f0002004c2a396810062190cb9c8b432c52360c60480091af5004e009808510aa004e000968100aa00a4009800f000200c43ce804d1b0601846c040559b06003c009802900025a04018879d009a160c02a404d96962ce45a4809b021e2c4a014c001009a00a43218a830036358a014c001001e004c026807300525a04034802f032a01fc1168cec80ff5864116808a80e72cc459f83bb04162d249ee8b12809b004c00780011686013423993f5113e5a040268d8100cf00c469a8d631452351a026d6812c324f74026889f00fe358c2c181ed00e610f420c83f8809b51342ed94130c86195cb4081e1100a23bcbcf96470dea20aa009cd7f001e0004009804d08d236045a1801105a6360c030c0310ef600bc3f893d9134e5034b98847b19c613b4c3783771a4101360009681009a01a4009800f00c208b4671406196622d2c59f983b17c90136009800f00020134302944d00532d2403380610459006ec148ce280270004b40800f0002023c01780310026220408083b332f604fc0b180291695004e0078001003658642c1885b0ef617bc2cf8d83181235bc6bd86490f5200a41e6801327b1006e5a58b13109e006a034c80d00d1023e007808f009a11a46c0408f80024f7444081010cfa0eca03fc86100fd013644f804d1b0211b46b18c091a1a355442b842d089101362318d80801f0004b40800e8087181400084370202068425a81390399003e02680430132023c0079023008e046422d84671fa2037c76b98dd00a202761028e1e8133003c6bf408f801e01340219739204101460008a830c5210dc080836b09ca01441a84043801e35fc1078cbe801f010c047800f10b6001a007c04310b60004007804d08ce116c047803100861dec30280411db63f54066809d02c608149f38e2280831dec2f78a830c7201043f8802904864f6423d8163134e10dc2769735281a22a41b992c70d9a1b4419e8e8a811f013400780010062010c0478a830c72026204dc77b00022a0c31c8605079a00a49ec8163134e5cd49f381c9281a056ca8e84a108f6048469684ed08ba58341df4099ae72360c1698d35079a00a420781632e6a351a047c04d001e000454186390062010c22d877b2e72360c1698d5500524f640b189a72e6a50349f78d4680870134007808f2e72409402187a900022a0c314973908b6119c7e981ef10aa16141b58097840a3882047c04d001e0236b9c8d80810b216c6c9400f809a00c4007808508be11a42358007060e0314066820f0a0e076464e4085801e02141078cc2810b003c102800f006600c40268085109e0202042c007010a083c61240858232119c06f845b0f520004040877b01ea01040b4847b193a3154b0184ed0b0a1254cc38c69191a455c194952e8103083c660400f80620134000800f08d2151c0c58c091b06109c0b5885523d9003e0078d8280ab00c41698d811af61fc40178218801f00c460482d3001e3602026c04d1fde1424026c0851fe602043028001289a0004b40885501020214026885500a901360268d631f7e3fc401887f91c8a0014165404d810a358c42a811908c23b240bb800101be0132042c0012d020212045c00319c233642f98296810b1ddc04086050002513404080030c0a3604018802f0ef600a42b6816327ce338a00fc01f1ac5020627f80808037006c01440819956083c6b1407f90aa35b2026c715009a4552039c0032e7d009626787b7034a0f4c201970d004901be323852680d321741d840679c22000c6754061830e35aa02ec7b30c0600043f5405b80024f5202cc0030f6e03743f3404f90be21446b6404790a2001a021c855000d010642781ae806f216cae2402d80025a02014c84f01e90026213872110aa002200dc1bb0799004e28981b51281002e3fc8442801317dc3d4807f0f020e5a002c0a107c900060028001109a00a4009800300860024432802d003600dc67585831b0e01046a693f5001611ca020c00314aa294c2fb87ad00823404078806108f613dc6bb404194a6022c04c84c31aee0f3c69440378026010c00d842d005a002443287c5000600a40028001006e11cc03c84af0b0613140f0964d002a5914c9e80f3027e534cb288719011a1b94848879d00621dec98240378026010c00d842d005a002443280030002010423080370b0653c42628a7f0f8e09b411185d9255d0106021801b002610b4016800910ca000c0028001109a11d401b800b008e35540208030808f160c00a8047000101063fb8003008215dc16d80990f5a5a62020c0030fee15dc16d87ad0d963512004c0430f8a004c0018005109a21dc4068827006e016423281ef06c200242c1937900364fd4a78842d2c4a01046c48d791a9e0c5c3574041800608c422240098026010c00d842d000a1f1443b8059009e00dc413881d104a208c004800100b6203423281ef03c2) (q (ReplayFast.packedGroup 6 0x5154cb6800d003e018c003401f94865cac604400d80160014007858300020024b0c94f30c525064b4080310c0651540068025008e214400f40259b023ebc7bf95e31fa50036007800100120014cb68a3f03ee50ea005c00f0b06001400494f30c5258bc000961928325a0401886390c06515422d8467001600942c1801528aa004c030800c804b5864cb6869f036e04047518390801b2bf44a58cc08017167c2f880130016009401a804f10a212543f89575001a26e428994711e626404769404f9d72015477f40358fe23e347e68851044d00967678fc900aa3c9a005c649202e3cdc7d7900d03de3f4c289849f057a1ebc0cb81d912b6245c005401380260092007c04f006a001c42880050012003c02f405190a22fa2026c851009900d600080050012013c007845b08ce53cc31494190c0651545f4945517061c5402c400f809e0024002860328aa0004a7986292832003c01a800732da166c348805100c7214479b8faf1efe3304391973b0d1a3f4a028c20f009d00d60048001000a003ccb6859b0d22119c028845b009e53cc314820f00c210dc080836b09ca15e401a4061993a3154634805590a2142a028c0050012119c06f845b009e180ca2a81ef019a3f4c0288080801f013c007800710a2015202fc60328aa2fa2007c00f00121484027800529e618a4a0c860328aa000422d84670e2a161c02a8059978a2edc428870b092a142c10f931e80ab0024002860328aa2fa4007c04f001e001c428800500120004b40800f32da1654021804f0c065154040400f80120014290804f0002180ca2a8467001e037c38a8587019a0204107829910a2455201ac8510545007e2cf80350be2043c6998d37003e34ba027c04f0c92002400294f30c52506431c80012d0200c430194551b02351c69a87850f5e01546b780590d22348442880d480b3002400280012d0200c42f68d3529e618a4a0c8d470c0651546c0859f1af6010c2898c092ab2065ca854055800a180c00494551b021fc40278d3500025a04018996d0b2a010c42880db1811013e00286030012515422d801308ce53cc31494190c7200966a38d551b0209b4428945727dd002600293eb0012000c0128ff280931664440403d8f2600f402440298006008470440258012000c012800710a23fc2012c00900060014000802500521c3c0278055061658647f08ff11f2e38240188feb10a2125a02ac009004a00a4094804f8012000c0028001110210dc08083b327f2003cb3e805f027e0f7c1ed859b2dc21f9408682ad09a211842258ec90e2a14a2014c009000600a465540498f260122014c0090052080c0614029804a00240018005000200a42c196191096162c65580031fc23fc47f58851024500a60048003005232aa024c6030002190485481570fc900f600089992e52150c3f2402984920022012c0050c0600043db87eb0fce0f4c1ef802900aa0694a6b93f908060a94031817104d601dc012854b0122194431183a6805300240018cab000a002401487b70c0600043f3877301f208a401e820300e900f600185f1040605a470888510bad00ee0018244805300143db860300021f9c1e981ad080600a42c1961900763172014c005097a180c0008009000609246598c9907820162004c00527d6002200cc02917fe102460040099b06358c002800100120064185803d00aa12240308d81009e0e6404a804880c3006401e80050002002402a84891102018423084d31b02013c12592f70292138495e40618002002400c800511021c541368d81009e092c986814909c24b3a02aca830c46586430194bd099e0694bf786b4807b002400082fc8033006c00080092d02160c00a80052c3236046048d7b1ade00c402787f1044e00646a3824b27ea00f2007c001001d00d66968d4d021e3522014c413083e34b200fc5130019004e3f887f91ab9002600293eb00020adc00980091b0200a400f85ab000a180c0008d631b0635bc2398d3518121fc403385ed309e550ca5e93f502c609d415583fa805300246c085ab003e001430180011b0611cc60480672a86181ca5e84cf0f6e06941ab86d700d9007e0048d810033360c0878d348027013c6c040098012001430180011ac62d0c04f8a47041a338c10a8c0909b2220408085a131b64fe2004c005000200246b18b4318120834671800f910265ec1d983df29c500261a08d62800b002400c800f002200c400280012046004c321846908be5ce4a2a962903163df47e8827b197e176c80a816f2bc6588c3908fad0e6e3cd42588f3a802700148119021002600148118019001e0024000800708b6119c7e88ed7006a142c4d38f35281a0ddc9f78ecb1f59003e002800f17cd00660028161001100160048001000a007c014846908be11acb9c83072d0203140c58055006205bc3c094b512aa23f400c885519863f54749837f084e07648e6968f05c6141a02ac005001e21545f5402980520012020c5ab000605a41e2402990aa227a00fc00510b6409442a8004802f062c3ce8142800b0024003800508da20340f7846308d2003c00080170c86519c541800319563efc1fe801e802f11a40018bd0800b00240038029000a010422d8467204a00440188fd52b8a647c6618163002e0722020c89f000b00a40048001000a58640088031006617bc020877b0486) (ReplayFast.packedGroup 6 0xd64271891d1206082c604830b009235ec1d08d6e803f001c2398001000a2acc671401b9566358c6c085011afd004e0008005000e11cc9e68d46801f2d0c002800f0026006c00f800700f25e5cb1080011afe10c4abd84e5096e212cac88113315e351c69a8d5519c634841c780e706b645fa00fc45d27da344200dc0130002006c00f93eb1ad1007e9ee93eb07ad006e5a18001000a001c2398ab30112358a009c00f0026008c003800500f2004cbcb9621003634d46c08d5519c658fc6a3401b800e004c3e2800f0002117468381ef060e1df438a826d07864cd2009cb43000e006c23980050002007c0098d310c864f74a738c051e9a350c0cb87ad2d0253d40c581550062358481f9808803f0004003801b08e64f7427d401b801e006c4068056803700040028d631b022acc2804013a9560b42007c2d5000e00140078d7f0026358c9f693eb08ed004e00384db27d611e2007c007000a003c6b19621002611dcb9c80448027001c69a800500f25e5c6a3840f0002646c6878d8104da216c986400f9686001c002800109b611e4237864302e60222006c363042d002e000884b0b2e5864301800500ba1eccc45862710861a3c9f286232c422accc7c800b08ea01ac9b987350cce1b841bd82390da9002e266836f07c21952004c05d10c61e3c9e1882a800f00140008a43148e001c30187b33116017442593eb0c4e18e436193e50b163604abd871b0012338c0058d6305de217cb0c85971ade35ec289853904da082c60480830525002e0008005000e017436186030012338c310847b27d63604c45863908b6119c75b84b71aaa34343b98d2103b60eaa004d88b0c4e55ec38d862127d63604425858b2d0200c4b108ab3099a358c6aa8d2110be0d643b0898527fe63cc52f4007800a001c23494ab1ac6006c00384691ac635fc00294ab181210b4000864329ea35bcb40803131f2351c3d6819700122d0c2c18d7b10c20f1a004c005295630242348344800f35fc00280011b02001c67199471ac6116c6aa87f70012216cb0c8d6f000e338cca38d632d0200c43bd802f102a26c44d6895312c660cc0b1800b18126414abe8d472afe33e2005c1bb079100266c08001000a001c67199471ac6119c686845b1aaa5a04018877b005e2d0c06f8045320a351c42d84930fee076c40a89a71176243cb5598ff023a348425b914e800f5a040189621156663e46b18d550396351a002c001000a00240058013000e003400f800f2d0200c442586031c4640947c0816f0f0a0814cdd820317d6253466185971206056480c83a11f623ce457780251fa9003e00080051096003c2cb800908ce116cb408031003e17b42cf800d0066162c00380130016388c8128fd51db640643fb870b0406330cc838fb1033600ac3b983df103255f40e489b11d2601c449e8af2805762ac3f287a52a1e1b0c03885d2804b1fdc015401f8002001c0079619201d003e00680070016388c1028bea801b360c003c025001a004c005800500120004007801f03ae00d400380510406214400880310bda167c42585970b16180c660901702b2144c0238faf24f62bbc0778f36806b003400f800f004a004c00580050012000422d8467007a00c4019859f0bda212c1018043320e011c026859710a21fc401a959d28de144c4dc853b1da500d67d48f8d006a3ae2026c7f117062edc42897793221011e3248be905b23ebc7e985970f5e066c3fc85b7202d010e4258b27198201842cb885106ee3b2c65d84071919007e012800d0026002c0048005000238845ae801f0c7e1fc4003884b08b6119c2cb8dfb1b6e386cc34850b134e3734a0683771d963bb46f6400f804a0034007801300160024002800117b63854806863f10a2212c003859708b6119c8038fc91d9e00d62548634804b00341028119001a004c00580090002388400f800708ce1c5406f8db72e261c2c8aa401f90a23882009d3eb00090036007800b000a0024000800d2d0200c42cf884b0b164fac6b78ce31b022d0c2f688510fe2165c6bd85132b3a1a046a399911a4100360068005001253cc31c80012d0200c49f5800b0c0630246718d8110a2004c69a81590f0a18646a34013800a00240068c0929e618e49f5845b08ce641c009400d83660464006400f800a002430180012c32003c00f803510964fac0218851000e119c012804c8087000400293eb003e58645f44035803e0004b0c8b42803f0004002884b006a007c007800b0c0621440038025040a309201ac00b003e00149f58096804b65941ef87e50fce152ca87401f803e002c00280090002338cb408851006200bc425833d0b1635ec07487212a2a260c4d3881b27b234343c284671a69007e0078009011a3022007c00b00025864007820f04062d72007c1b300025864006c0450017003c0058009000a53cc314941900025a04018860328aa360c8128cc31f625cec21b93f906d600347ea847b02c62fac3fb81911db6119c0218f81067a1e14a29900f079666ea007c009000a0004b4080310366002ca7986292832180ca2a8d831f6205a400785832c5e406479c87370e4a007c0c58f81081a47a200fd02508b6119c7ea8edb0e2a12443858353263a1394965400f8016360c1078bea801b65b40db813f0201002e005800f0b060054004800529e618a4b1794190c06))) (q (ReplayFast.packedGroup 6 0x53cc42586210a66188c31384e5096655ec4c8968b03620514294833e801700240018603000a3adc1ef800700b600c423380010d1e588401080df16ba30946db870b2e2605a487c40098006001c002800100120044018800b0c861ffc234845f08d65ce4bb682cf004604dcb1487c703160314b45882b02de02bcb2386a72c021cd2005c003000e00240008005001601e4bcb80110062167c01996192c4200347be90211c3e402c7d6809302de17b40cd82030b6a32fc4a6830b120640541d094691e6a1e94add400d80f25e5c008879d00625864b10800d00261b94963800f1d223dfc7d7842529a9003e007885b265d004e2998280801b005c1018c7d1982323442d87ad0421002e001845b000e00240009619000a58840058e1f1fa2402c1018cbf00260c2c0cd9015245e14cc79a400b8012000400588810b16000c5418627000a64141858011006217bc22d859f2c3258840068fd31c42403480b8faf0d961eb40cd85d3245e01c479b950f2b7500360028003000200240059905000e004401885ef08ce116c01996190ef6216c006870b07123ae475f86cb0f5a0072006c00b0006119c38a800100125864008933507be5444abe92c72651002e001846708b6001c004801100620004b0c80052c420a3c3bd885b0016080cae28dfa8017216c38a8cb718aa1b2c38593292a224cd2004c0050006588400380092e720092004c003000a001cb10801500160014001800100126414003968100625884006972308ba00645d38be930562d7200cc0970bde216c1028ddd033237ea006c00300020024005800505aa11dc25684ed000a000400197710f725dec2569905150618a4313968129ca140c99d832508b1002e00280032c42001c00a80050006119cb1080072e460014000800300122a0c313800d0d32116cc8280072d0200c4019962100162fa45ae8bc5176e2e5c3bd81d709260eaa005c0050002000c0048a830c4e003434c800708ce037c38a845b320a588400584e5070a2114423950f29ca4a5415383d122420b7419383e7040a37b2006c00700060014b10800d002b02745f3400d8006002423380010c0a19642cd85210b0e001c06f871508b65a04018800d17d22f1442d870b323e07a48aa400d8006002423380010c0a19642cd8087002a001c06f845b1506189c00296210016139442288472a1e53941989295012205e42d78027040a2992005c2050e2a2d7470f8e211b6e1c2c0064009805a000e00593eb00160014a55800b000e0014004800100325a0403c80030062062c02080290c86519c76f8ab331f2160ca27813701da17542ed91e5282600bc37d863703ba00e48ed801b071e5fac7e2401baace3db200cc00700760004b4080090002001c0028079281e000c07680190016190c018818b0082006c76f91e5003e00bc01f80032c6e0a0a017cf950d963e6a00fc0031746083c63c401b8002587c00540198016190c0038003000a00040b982448017001c002800900f2000c0008473279a002c5598019086255ec21f847b0e3600a418580491102162c70481d71f2e3fac7f0869b1e39006655980031c123fbc116885b1fe1002e0028007001211cc005996b0251002e003800908e60014000800b003e04a2005d3cd000603b415b80030b5601040324009800e000c01a800b1fde11b400287ff0c860004004400b806a001c00280010016006454180490c4e058402e957b2b2204bc4c883df2af900660058035000e0014000801b00325644097878b07be55dc0018205150622044f089e30c4e166c395957a8037002c0038003000a006cac883df27f2382200dc0350095002e003801b005e00d400380031c12002c7f74035800a00dca558007006a000c7f8885b045a0b0a01bc007003600d600082b7000e000c01a8e0900020bf40009619000a0df4c7c8ab30b06001c01b86430ffe11b409b87c710561dcc0018cab1f2e3fac7f081690f5a106c0cb806e806f000c6558fbf006e3fc201ac0070186001c0028001005e52b49ee80031f7e3fc442d8052805f001c0018334805b001c002802bac4200960108c25041e2d72010c2032c4d005e3e28ddd002e309200fc005000252b49ee84728037000c0104017836616ac00b4019800608d2009ccbf320a3eb2007c0310ef60c22003c007000a000403c800f0026004400c864308d65db409b93eb2c521f1c41596470e6a1994b004019801e004c0088007000a01e400080190c061ecc218957b109612dc2cb812f2b221fac3d093e509bd006600880312c3201e4bcb962100320c2c69a8d8119c6351c6bf8d6f1af6216c20787ad03360f1a00cc0110f3a00c403c9797031634d46048143020a10346a5401380264fac6b1802b0002001400780130c86519c76f8a83000e009400d864328ce3b7c5418019003e01e42c1944d026e17542ed871b28261bec31b81dd007200b46bf8861260e4b74365838f1aa500b669d8bff1a6634dc43086ae804b190c54198f9004a338a015c001000a003c009864328ce3b7c5418007279a00ac6b48d311e9a358401686cb031605548f2402b8002001c00780130c86519c0028edf15664f34541801b8036009634580fa803f351403d8d4a8037337c674815b064621849834013801e001c002800108e6004c00d8431087e11ec00f8d811a6a358c2048d2110be) (q (ReplayFast.packedGroup 3 0x588400380010d1e002c03c84312f2e55ec27284b72d0253cc42595910fd604bc0188623315e4f943d086770e6a165c2ca8575132217a4006800f03920aac0088b5d1bba37341ad83b68023095c0b78275076e1d44bc3400f833e5e5c0e283ad036100360048603000600040028007001610c43d9884b00f255ec3f593e5096e5a04ac8812f0f4219dc39a85970055002e00080090c060014347800327da588400384671d6e0f740058a831da2189c31080df2af6139425b968b0a525c8a005c003000a001cb10828f0002002430180050d1e002c00480030c06001475b83dd025e001c02e846727da1eccb1080012c32) (ReplayFast.packedGroup 0 0x50012180ca278003000a00249f687b30c06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39976 : (runProg 6 (evenMask 217) (s39976,get4 s39976 0) p39976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6557 := (m.poolC false [27, 54] [40] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h38 h56 h78 h92 h94 h102 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39976 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3137 109),Z5786,(R u1 Z3 1)⟩,⟨(R Z776 u111 111),Z4056,Z7289,(R Z776 u111 111)⟩,⟨(R Z1409 u92 92),(R Z4909 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z5265,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨Z172,Z3324,Z6750,Z172⟩,⟨Z997,Z4286,Z7565,Z997⟩,⟨Z1575,Z4985,Z1575,Z1575⟩,⟨(R u113 Z2521 113),Z5381,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z335,Z3574,Z6933,Z335⟩,⟨(R u94 Z1141 94),(R (R Z4646 u38 38) u102 102),(R Z7759 u92 92),(R u94 Z1141 94)⟩,⟨(R Z1756 u38 38),(R Z5086 u78 78),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2726 113),Z5525,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z500,Z3823,(R Z7108 u92 92),Z500⟩,⟨Z1248,Z4803,Z1248,Z1248⟩,⟨(R Z2043 u111 111),(R (R (R Z5170 u38 38) u78 78) u102 102),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2962,(R (R Z5631 u38 38) u102 102),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3195,(R (R Z5835 u38 38) u102 102),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4112,Z7423,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1426,Z4927,Z1426,Z1426⟩,⟨(R u45 Z2312 45),(R (R Z5290 u38 38) u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z190,Z3385,Z6799,Z190⟩,⟨Z1021,Z4418,Z7638,Z1021⟩,⟨Z1591,Z5006,Z1591,Z1591⟩,⟨(R u113 Z2554 113),Z5417,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3616,Z6960,(R u16 Z358 16)⟩,⟨Z1173,Z4740,Z7816,Z1173⟩,⟨Z1837,(R (R (R Z5107 u38 38) u78 78) u102 102),Z1837,Z1837⟩,⟨(R u56 Z2795 56),Z5548,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u107 Z545 107),Z3864,Z7189,(R u107 Z545 107)⟩,⟨Z1292,Z4827,Z1292,Z1292⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5200 u38 38) u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2997,(R (R Z5672 u38 38) u102 102),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3252,Z6298,(R u65 Z63 65)⟩,⟨Z930,(R (R (R Z4157 u38 38) u78 78) u102 102),(R Z7452 u92 92),Z930⟩,⟨(R Z1489 u30 30),Z4946,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u112 (R u109 Z2356 109) 112),(R (R Z5332 u38 38) u102 102),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨(R u65 Z232 65),Z3465,Z6828,(R u65 Z232 65)⟩,⟨Z1057,Z4512,Z7674,Z1057⟩,⟨Z1612,(R (R Z5034 u38 38) u102 102),Z1612,Z1612⟩,⟨(R u113 Z2617 113),Z5457,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z389,Z3665,(R Z6993 u92 92),Z389⟩,⟨Z1193,(R Z4759 u78 78),Z1193,Z1193⟩,⟨Z1873,(R Z5127 u78 78),Z1873,Z1873⟩,⟨(R u56 Z2845 56),Z5575,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u16 Z584 16),Z3886,Z7215,(R u16 Z584 16)⟩,⟨Z1323,Z4849,Z1323,Z1323⟩,⟨Z2205,Z5221,Z2205,Z2205⟩,⟨(R u107 Z3045 107),Z5710,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u56 Z3282 56),(R Z6549 u92 92),(R u65 Z116 65)⟩,⟨Z971,Z4213,Z7507,Z971⟩,⟨(R u94 Z1550 94),Z4966,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2497 49),(R (R Z5355 u38 38) u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3524,Z6889,(R (R Z298 u78 78) u102 102)⟩,⟨Z1105,Z4578,Z7709,Z1105⟩,⟨(R u16 Z1642 16),(R Z5064 u78 78),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2677 u120 120),Z5496,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z455,Z3724,(R Z7043 u92 92),Z455⟩,⟨(R u56 Z1216 56),Z4781,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z1931 109),(R Z5148 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2865 56),Z5606,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u109 Z660 109),Z4010,Z7247,(R u109 Z660 109)⟩,⟨Z1353,Z4875,Z1353,Z1353⟩,⟨(R u107 Z2234 107),Z5244,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3092,(R (R Z5753 u38 38) u102 102),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3147 109),(R (R Z5790 u38 38) u102 102),(R u1 Z12 1)⟩,⟨(R u16 Z782 16),Z4074,Z7399,(R u16 Z782 16)⟩,⟨Z1414,(R (R (R Z4913 u38 38) u78 78) u102 102),Z1414,Z1414⟩,⟨(R u107 Z2277 107),(R (R Z5269 u38 38) u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z178,Z3337,Z6760,Z178⟩,⟨Z1001,Z4358,Z7574,Z1001⟩,⟨Z1579,Z4992,Z1579,Z1579⟩,⟨(R u49 Z2526 49),Z5389,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z3581,Z6938,Z343⟩,⟨Z1150,Z4724,(R Z7763 u92 92),Z1150⟩,⟨(R Z1779 u102 102),(R Z5090 u78 78),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u56 Z2745 56),Z5531,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z507 u78 78),Z3829,Z7117,(R Z507 u78 78)⟩,⟨(R Z1252 u120 120),Z4811,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2048 u111 111),(R Z5177 u78 78),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2970,Z5652,Z2970,Z2970⟩⟩⟩,⟨⟨⟨Z35,(R u94 Z3202 94),Z5851,Z35⟩,⟨Z883,(R Z4124 u78 78),Z7430,Z883⟩,⟨Z1430,Z4931,Z1430,Z1430⟩,⟨(R u109 Z2317 109),Z5301,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z194,Z3432,Z6806,Z194⟩,⟨Z1028,Z4430,(R Z7645 u92 92),Z1028⟩,⟨Z1600,Z5012,Z1600,Z1600⟩,⟨(R u113 Z2558 113),Z5432,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z365,Z3632,Z6968,Z365⟩,⟨Z1180,Z4744,Z7845,Z1180⟩,⟨Z1849,(R Z5113 u78 78),Z1849,Z1849⟩,⟨Z2807,Z5553,Z2807,Z2807⟩⟩,⟨⟨(R u107 Z554 107),Z3874,Z7194,(R u107 Z554 107)⟩,⟨Z1304,Z4831,Z1304,Z1304⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5206,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3005 43),(R (R Z5680 u38 38) u102 102),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3262 u111 111),(R Z6410 u92 92),(R u65 Z67 65)⟩,⟨Z934,(R Z4164 u78 78),Z7467,Z934⟩,⟨(R u94 Z1493 94),Z4952,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5338,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z244,Z3489,(R Z6844 u92 92),Z244⟩,⟨Z1071,(R (R Z4524 u38 38) u102 102),Z7681,Z1071⟩,⟨Z1616,Z5044,Z1616,Z1616⟩,⟨(R u56 Z2639 56),(R (R Z5465 u38 38) u102 102),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z398,Z3684,(R Z7000 u92 92),Z398⟩,⟨Z1197,(R Z4766 u78 78),Z1197,Z1197⟩,⟨Z1880,(R Z5132 u78 78),Z1880,Z1880⟩,⟨(R u56 Z2850 56),Z5586,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z3980 u78 78),Z7226,(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1330 u30 30),Z4856,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2213 43),Z5225,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3065,(R (R Z5717 u38 38) u102 102),Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u112 Z3296 112),Z6674,(R u65 Z127 65)⟩,⟨Z984,(R (R Z4224 u38 38) u102 102),(R Z7512 u92 92),Z984⟩,⟨(R u94 Z1558 94),(R (R Z4971 u38 38) u102 102),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u113 Z2508 113),Z5362,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z309,Z3540,Z6896,Z309⟩,⟨Z1114,Z4586,Z7727,Z1114⟩,⟨Z1660,(R Z5070 u78 78),Z1660,Z1660⟩,⟨(R u49 Z2687 49),Z5510,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z472,Z3756,Z7070,Z472⟩,⟨(R u56 Z1221 56),Z4786,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2006,(R Z5154 u78 78),Z2006,Z2006⟩,⟨(R u113 Z2921 113),Z5610,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4018 u38 38) u102 102),(R Z7254 u92 92),(R u16 Z682 16)⟩,⟨Z1362,(R (R Z4881 u38 38) u102 102),Z1362,Z1362⟩,⟨(R (R u107 Z2241 107) u111 111),Z5248,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3102 u92 92),Z5760,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3179,Z5816,(R u65 Z21 65)⟩,⟨(R u16 Z789 16),Z4088,Z7408,(R u16 Z789 16)⟩,⟨Z1418,(R Z4919 u78 78),Z1418,Z1418⟩,⟨(R u45 Z2299 45),Z5275,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z182,Z3357,Z6781,Z182⟩,⟨Z1005,Z4374,(R Z7592 u92 92),Z1005⟩,⟨Z1583,Z4996,Z1583,Z1583⟩,⟨(R u49 Z2530 49),(R (R Z5395 u38 38) u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z349,Z3591,Z6948,Z349⟩,⟨Z1155,Z4732,(R Z7767 u92 92),Z1155⟩,⟨Z1784,(R Z5099 u78 78),Z1784,Z1784⟩,⟨(R Z2782 u120 120),Z5535,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z511 u78 78),Z3847,(R Z7132 u92 92),(R Z511 u78 78)⟩,⟨Z1258,Z4815,Z1258,Z1258⟩,⟨(R u56 Z2059 56),(R Z5191 u78 78),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2986,Z5661,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3234,Z5978,(R u1 Z39 1)⟩,⟨Z905,(R Z4140 u78 78),Z7440,Z905⟩,⟨Z1434,Z4938,Z1434,Z1434⟩,⟨(R u109 Z2325 109),Z5313,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3452,Z6818,(R u1 Z201 1)⟩,⟨(R Z1037 u92 92),Z4476,(R Z7649 u92 92),(R Z1037 u92 92)⟩,⟨Z1604,Z5018,Z1604,Z1604⟩,⟨(R u49 Z2591 49),Z5440,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z372,Z3639,Z6977,Z372⟩,⟨Z1184,(R Z4751 u78 78),Z7849,Z1184⟩,⟨Z1858,(R Z5117 u78 78),Z1858,Z1858⟩,⟨(R Z2834 u120 120),(R (R Z5559 u38 38) u102 102),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z559,Z3878,Z7201,Z559⟩,⟨Z1309,Z4838,Z1309,Z1309⟩,⟨Z2176,Z5211,Z2176,Z2176⟩,⟨(R u107 Z3028 107),(R (R Z5686 u38 38) u102 102),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u56 Z3266 56),Z6430,(R u65 Z71 65)⟩,⟨Z957,(R Z4180 u78 78),Z7484,Z957⟩,⟨(R u94 Z1500 94),Z4956,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u112 (R Z2482 u111 111) 112),Z5343,(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨(R Z270 u38 38),Z3496,Z6862,(R Z270 u38 38)⟩,⟨Z1093,Z4548,Z7685,Z1093⟩,⟨Z1620,Z5055,Z1620,Z1620⟩,⟨Z2648,Z5478,Z2648,Z2648⟩⟩,⟨⟨(R Z404 u80 80),Z3710,Z7031,(R Z404 u80 80)⟩,⟨Z1204,Z4770,Z1204,Z1204⟩,⟨Z1886,(R Z5138 u78 78),Z1886,Z1886⟩,⟨(R u56 Z2855 56),Z5591,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3994,Z7233,(R (R Z616 u80 80) u92 92)⟩,⟨(R u94 Z1339 94),(R (R Z4860 u38 38) u102 102),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u43 Z2224 43),Z5233,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3074,(R (R Z5729 u38 38) u102 102),Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z141,Z3303,Z6697,Z141⟩,⟨Z989,Z4248,(R Z7527 u92 92),Z989⟩,⟨(R u94 Z1567 94),Z4977,(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨(R u113 Z2512 113),Z5370,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z321,Z3548,Z6903,Z321⟩,⟨(R u94 Z1129 94),Z4616,(R Z7744 u92 92),(R u94 Z1129 94)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5075 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2708 113),Z5514,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z480,Z3769,Z7077,Z480⟩,⟨Z1230,Z4790,Z1230,Z1230⟩,⟨Z2021,(R Z5158 u78 78),Z2021,Z2021⟩,⟨(R u113 Z2937 113),Z5616,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z732 16),Z4041,Z7269,(R u16 Z732 16)⟩,⟨Z1382,Z4901,Z1382,Z1382⟩,⟨(R u43 Z2246 43),Z5255,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3108 45),(R (R Z5766 u38 38) u102 102),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3183 u30 30),(R (R Z5822 u38 38) u102 102),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4092 u38 38) u102 102),(R Z7413 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1422,Z4923,Z1422,Z1422⟩,⟨(R u45 Z2307 45),Z5283,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z186,Z3375,Z6794,Z186⟩,⟨Z1009,(R (R Z4392 u38 38) u102 102),Z7626,Z1009⟩,⟨Z1587,Z5002,Z1587,Z1587⟩,⟨(R u113 Z2550 113),Z5406,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z353,Z3610,Z6955,Z353⟩,⟨Z1159,Z4736,Z7810,Z1159⟩,⟨(R u107 Z1815 107),(R Z5103 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2786 u102 102) u120 120),Z5541,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u43 Z528 43),Z3860,Z7167,(R u43 Z528 43)⟩,⟨Z1278,Z4823,Z1278,Z1278⟩,⟨(R u112 Z2093 112),Z5196,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z2993,Z5665,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3239,Z6086,(R u1 Z43 1)⟩,⟨Z920,(R Z4148 u78 78),(R Z7448 u92 92),Z920⟩,⟨Z1466,Z4942,Z1466,Z1466⟩,⟨Z2329,Z5328,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z225 65),Z3458,Z6824,(R u65 Z225 65)⟩,⟨(R Z1041 u92 92),Z4492,Z7663,(R Z1041 u92 92)⟩,⟨Z1608,Z5028,Z1608,Z1608⟩,⟨(R u113 Z2605 113),(R (R Z5446 u38 38) u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z382,Z3654,Z6981,Z382⟩,⟨Z1188,(R Z4755 u78 78),Z1188,Z1188⟩,⟨Z1864,(R Z5121 u78 78),Z1864,Z1864⟩,⟨(R Z2838 u120 120),(R (R Z5565 u38 38) u102 102),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),Z3882,Z7210,(R u16 Z576 16)⟩,⟨Z1316,Z4842,Z1316,Z1316⟩,⟨Z2201,Z5215,Z2201,Z2201⟩,⟨(R u107 Z3037 107),Z5706,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u56 Z3273 56),Z6446,(R u1 Z91 1)⟩,⟨Z962,(R Z4188 u78 78),Z7501,Z962⟩,⟨Z1518,Z4960,Z1518,Z1518⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z5350,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨(R Z294 u78 78),Z3503,Z6882,(R Z294 u78 78)⟩,⟨Z1098,(R (R Z4559 u38 38) u102 102),(R Z7693 u92 92),Z1098⟩,⟨Z1624,(R Z5060 u78 78),Z1624,Z1624⟩,⟨Z2669,(R (R Z5486 u38 38) u102 102),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z423 1),Z3718,Z7038,(R u1 Z423 1)⟩,⟨(R u56 Z1210 56),Z4774,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1890,(R Z5142 u78 78),Z1890,Z1890⟩,⟨(R u56 Z2859 56),Z5597,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u45 Z628 45),Z4002,Z7237,(R u45 Z628 45)⟩,⟨Z1343,Z4867,Z1343,Z1343⟩,⟨(R u107 Z2229 107),Z5237,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3078,Z5737,Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z164,Z3317,(R Z6721 u92 92),Z164⟩,⟨Z993,Z4266,Z7545,Z993⟩,⟨(R u94 (R Z1571 u78 78) 94),Z4981,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u113 Z2516 113),(R (R Z5374 u38 38) u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z331,Z3566,Z6913,Z331⟩,⟨(R u94 Z1136 94),(R (R Z4628 u38 38) u102 102),(R Z7753 u92 92),(R u94 Z1136 94)⟩,⟨Z1731,(R (R (R Z5080 u38 38) u78 78) u102 102),Z1731,Z1731⟩,⟨(R u113 Z2718 113),Z5520,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z488,Z3794,Z7091,Z488⟩,⟨Z1238,Z4799,Z1238,Z1238⟩,⟨Z2032,(R Z5164 u78 78),Z2032,Z2032⟩,⟨Z2952,(R (R Z5625 u38 38) u102 102),Z2952,Z2952⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4046,Z7285,(R (R Z772 u80 80) u111 111)⟩,⟨Z1403,(R Z4905 u78 78),Z1403,Z1403⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5259,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨(R u45 Z3121 45),Z5773,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3139 109),Z5787,(R u1 Z5 1)⟩,⟨(R u16 Z778 16),Z4066,Z7290,(R u16 Z778 16)⟩,⟨(R Z1410 u92 92),(R Z4910 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u112 (R u107 Z2274 107) 112),Z5266,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨Z173,Z3325,Z6751,Z173⟩,⟨Z998,Z4330,(R Z7568 u92 92),Z998⟩,⟨Z1576,Z4988,Z1576,Z1576⟩,⟨(R u49 Z2523 49),(R (R Z5382 u38 38) u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z336,Z3575,Z6934,Z336⟩,⟨Z1144,(R (R Z4648 u38 38) u102 102),(R Z7760 u92 92),Z1144⟩,⟨Z1771,(R Z5087 u78 78),Z1771,Z1771⟩,⟨Z2731,Z5526,Z2731,Z2731⟩⟩,⟨⟨Z501,Z3826,Z7110,Z501⟩,⟨(R Z1249 u120 120),(R (R Z4805 u38 38) u102 102),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2044 u111 111),(R (R (R Z5171 u38 38) u78 78) u102 102),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2963,Z5635,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 Z3197 94),(R (R Z5836 u38 38) u102 102),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4116,(R Z7424 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1427,Z4928,Z1427,Z1427⟩,⟨(R u109 Z2314 109),(R (R Z5291 u38 38) u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z191,Z3386,Z6801,Z191⟩,⟨Z1022,Z4420,Z7639,Z1022⟩,⟨Z1592,Z5009,Z1592,Z1592⟩,⟨(R u113 Z2555 113),Z5421,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z359,Z3617,(R Z6961 u92 92),Z359⟩,⟨Z1177,Z4741,Z7817,Z1177⟩,⟨Z1840,(R Z5108 u78 78),Z1840,Z1840⟩,⟨(R u56 Z2796 56),Z5549,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u107 Z547 107),Z3866,Z7190,(R u107 Z547 107)⟩,⟨Z1293,Z4828,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5201,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2998,Z5677,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3258 u111 111),Z6350,(R u65 Z64 65)⟩,⟨Z931,(R (R (R Z4158 u38 38) u78 78) u102 102),Z7464,Z931⟩,⟨(R Z1490 u30 30),Z4949,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u112 (R u109 Z2358 109) 112),Z5333,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3467,(R Z6840 u92 92),(R u65 Z233 65)⟩,⟨Z1064,Z4514,Z7676,Z1064⟩,⟨Z1613,(R (R Z5035 u38 38) u102 102),Z1613,Z1613⟩,⟨Z2628,Z5461,Z2628,Z2628⟩⟩,⟨⟨Z391,Z3668,(R Z6997 u92 92),Z391⟩,⟨Z1194,(R (R (R Z4760 u38 38) u78 78) u102 102),Z1194,Z1194⟩,⟨Z1875,(R Z5128 u78 78),Z1875,Z1875⟩,⟨(R u56 Z2846 56),Z5576,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z589,Z3974,(R Z7217 u92 92),Z589⟩,⟨Z1327,Z4850,Z1327,Z1327⟩,⟨Z2206,Z5222,Z2206,Z2206⟩,⟨Z3047,Z5711,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3291,(R Z6554 u92 92),(R u65 Z117 65)⟩,⟨Z979,Z4215,Z7508,Z979⟩,⟨(R u94 Z1552 94),Z4967,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u49 Z2505 49),Z5357,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3525,Z6890,(R (R Z299 u78 78) u102 102)⟩,⟨Z1107,Z4580,Z7710,Z1107⟩,⟨(R Z1647 u30 30),(R (R (R Z5065 u38 38) u78 78) u102 102),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨Z2678,Z5507,Z2678,Z2678⟩⟩,⟨⟨Z459,Z3733,Z7048,Z459⟩,⟨(R u56 Z1217 56),Z4782,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z1939 u102 102),(R (R (R Z5149 u38 38) u78 78) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2866 56),Z5607,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u109 Z663 109),Z4012,(R Z7249 u92 92),(R u109 Z663 109)⟩,⟨(R Z1357 u92 92),(R (R Z4876 u38 38) u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2238 107),Z5245,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3099,Z5754,Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3153,(R (R Z5793 u38 38) u102 102),(R u1 Z18 1)⟩,⟨(R u16 Z783 16),Z4076,(R Z7401 u92 92),(R u16 Z783 16)⟩,⟨Z1415,(R Z4914 u78 78),Z1415,Z1415⟩,⟨(R u107 Z2278 107),Z5270,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z179,Z3339,Z6762,Z179⟩,⟨Z1002,Z4360,(R Z7578 u92 92),Z1002⟩,⟨Z1580,Z4993,Z1580,Z1580⟩,⟨(R u49 Z2527 49),(R (R Z5390 u38 38) u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z344,Z3582,Z6942,Z344⟩,⟨Z1151,Z4726,(R Z7764 u92 92),Z1151⟩,⟨(R Z1780 u102 102),(R Z5091 u78 78),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u56 Z2749 56),Z5532,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z508 u78 78),Z3830,(R Z7118 u92 92),(R Z508 u78 78)⟩,⟨(R Z1253 u120 120),Z4812,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2049,(R Z5180 u78 78),Z2049,Z2049⟩,⟨Z2976,Z5653,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3205,Z5852,(R u1 Z36 1)⟩,⟨Z894,(R Z4130 u78 78),Z7431,Z894⟩,⟨Z1431,Z4934,Z1431,Z1431⟩,⟨(R u109 Z2322 109),Z5310,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3437,(R Z6808 u92 92),(R u1 Z195 1)⟩,⟨Z1031,Z4448,(R Z7646 u92 92),Z1031⟩,⟨Z1601,(R (R Z5013 u38 38) u102 102),Z1601,Z1601⟩,⟨(R u49 Z2579 49),Z5433,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3633,Z6971,(R u16 Z367 16)⟩,⟨Z1181,Z4748,Z7846,Z1181⟩,⟨Z1850,(R Z5114 u78 78),Z1850,Z1850⟩,⟨Z2827,Z5556,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z556 107),Z3875,Z7198,(R u107 Z556 107)⟩,⟨Z1305,Z4835,Z1305,Z1305⟩,⟨Z2155,Z5207,Z2155,Z2155⟩,⟨(R u43 Z3007 43),(R (R Z5681 u38 38) u102 102),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3263 u111 111),Z6418,(R u65 Z68 65)⟩,⟨Z936,(R Z4166 u78 78),Z7479,Z936⟩,⟨(R u94 Z1494 94),Z4953,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5339,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z247,Z3491,(R Z6846 u92 92),Z247⟩,⟨Z1089,Z4532,Z7682,Z1089⟩,⟨Z1617,Z5045,Z1617,Z1617⟩,⟨(R u56 Z2645 56),Z5470,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z400 u80 80),Z3686,Z7012,(R Z400 u80 80)⟩,⟨Z1198,(R Z4767 u78 78),Z1198,Z1198⟩,⟨Z1882,(R Z5135 u78 78),Z1882,Z1882⟩,⟨(R u56 Z2851 56),Z5587,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z613 u80 80),Z3986,Z7227,(R Z613 u80 80)⟩,⟨(R Z1332 u30 30),Z4857,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u43 Z2214 43),Z5226,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3067,Z5722,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3297,Z6677,(R u65 Z128 65)⟩,⟨Z985,Z4232,(R Z7523 u92 92),Z985⟩,⟨(R u94 Z1560 94),Z4972,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u113 Z2509 113),Z5363,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z310,Z3545,Z6898,Z310⟩,⟨(R Z1119 u30 30),Z4588,Z7729,(R Z1119 u30 30)⟩,⟨(R u94 Z1666 94),(R Z5071 u78 78),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u49 Z2688 49),Z5511,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z475,Z3763,Z7071,Z475⟩,⟨Z1222,Z4787,Z1222,Z1222⟩,⟨Z2017,(R Z5155 u78 78),Z2017,Z2017⟩,⟨(R u113 Z2924 113),Z5611,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4020 u38 38) u102 102),(R Z7255 u92 92),(R Z696 u30 30)⟩,⟨Z1365,(R (R Z4882 u38 38) u102 102),Z1365,Z1365⟩,⟨Z2242,Z5249,Z2242,Z2242⟩,⟨(R Z3103 u92 92),(R (R Z5761 u38 38) u102 102),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3180 u30 30),(R (R Z5817 u38 38) u102 102),(R u65 Z22 65)⟩,⟨(R u16 Z791 16),(R (R Z4089 u38 38) u102 102),Z7410,(R u16 Z791 16)⟩,⟨Z1419,(R Z4920 u78 78),Z1419,Z1419⟩,⟨(R u45 Z2300 45),Z5276,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z183,Z3359,Z6788,Z183⟩,⟨Z1006,Z4378,(R Z7593 u92 92),Z1006⟩,⟨Z1584,Z4999,Z1584,Z1584⟩,⟨(R u49 Z2531 49),(R (R Z5396 u38 38) u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z350,Z3593,(R Z6949 u92 92),Z350⟩,⟨Z1156,(R Z4733 u78 78),(R Z7768 u92 92),Z1156⟩,⟨(R u43 Z1789 43),(R Z5100 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2783 u102 102) u120 120),Z5536,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z512,Z3854,(R Z7134 u92 92),Z512⟩,⟨Z1260,Z4816,Z1260,Z1260⟩,⟨(R u56 Z2068 56),(R Z5192 u78 78),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2988,Z5662,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3235,Z6018,(R u1 Z40 1)⟩,⟨Z906,(R Z4142 u78 78),Z7442,Z906⟩,⟨Z1435,Z4939,Z1435,Z1435⟩,⟨(R u109 Z2326 109),(R (R Z5319 u38 38) u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3454,(R Z6819 u92 92),(R u1 Z207 1)⟩,⟨Z1038,Z4480,(R Z7650 u92 92),Z1038⟩,⟨Z1605,Z5019,Z1605,Z1605⟩,⟨(R u113 Z2602 113),Z5442,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3641,Z6978,(R u16 Z373 16)⟩,⟨Z1185,(R Z4752 u78 78),Z7850,Z1185⟩,⟨Z1860,(R Z5118 u78 78),Z1860,Z1860⟩,⟨(R Z2835 u120 120),(R (R Z5560 u38 38) u102 102),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z565,Z3879,Z7203,Z565⟩,⟨Z1310,Z4839,Z1310,Z1310⟩,⟨Z2177,Z5212,Z2177,Z2177⟩,⟨(R u107 Z3031 107),Z5690,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z87,Z3268,Z6434,Z87⟩,⟨Z958,(R Z4182 u78 78),Z7485,Z958⟩,⟨(R u94 Z1501 94),Z4957,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R (R Z5344 u38 38) u102 102),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨(R Z273 u38 38),Z3498,Z6874,(R Z273 u38 38)⟩,⟨Z1094,Z4552,Z7686,Z1094⟩,⟨Z1621,Z5056,Z1621,Z1621⟩,⟨Z2652,(R (R Z5481 u38 38) u102 102),Z2652,Z2652⟩⟩,⟨⟨(R Z405 u80 80),Z3713,Z7032,(R Z405 u80 80)⟩,⟨(R u56 Z1205 56),Z4771,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1887,(R Z5139 u78 78),Z1887,Z1887⟩,⟨(R u56 Z2856 56),Z5592,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3996,Z7234,(R (R Z617 u80 80) u92 92)⟩,⟨(R u94 Z1340 94),Z4861,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u43 Z2225 43),Z5234,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3075,(R (R Z5730 u38 38) u102 102),Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z159,(R u112 Z3306 112),Z6705,Z159⟩,⟨Z990,Z4249,(R Z7529 u92 92),Z990⟩,⟨(R u94 (R Z1568 u78 78) 94),Z4978,(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u113 Z2513 113),Z5371,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z328,Z3553,Z6905,Z328⟩,⟨(R u94 Z1130 94),Z4620,(R Z7745 u92 92),(R u94 Z1130 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5076 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2712 113),Z5515,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z483,Z3773,Z7078,Z483⟩,⟨Z1232,(R (R Z4791 u38 38) u102 102),Z1232,Z1232⟩,⟨Z2026,(R Z5159 u78 78),Z2026,Z2026⟩,⟨Z2946,(R (R Z5617 u38 38) u102 102),Z2946,Z2946⟩⟩,⟨⟨Z750,Z4042,Z7270,Z750⟩,⟨Z1383,Z4902,Z1383,Z1383⟩,⟨(R u43 Z2250 43),Z5256,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3111 45),(R (R Z5767 u38 38) u102 102),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3184 u30 30),(R (R Z5825 u38 38) u102 102),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4096,Z7415,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1423,Z4924,Z1423,Z1423⟩,⟨(R u45 Z2309 45),(R (R Z5285 u38 38) u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z187,Z3376,Z6795,Z187⟩,⟨Z1016,Z4400,Z7631,Z1016⟩,⟨Z1588,Z5003,Z1588,Z1588⟩,⟨(R u113 Z2551 113),Z5407,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z354,Z3613,Z6956,Z354⟩,⟨Z1165,Z4737,Z7811,Z1165⟩,⟨(R u107 Z1819 107),(R Z5104 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2787,Z5542,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z531 43),Z3861,Z7171,(R u43 Z531 43)⟩,⟨Z1281,Z4824,Z1281,Z1281⟩,⟨(R (R Z2098 u102 102) u120 120),Z5197,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z2994,Z5669,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3241,Z6118,(R u1 Z44 1)⟩,⟨Z922,(R Z4150 u78 78),(R Z7449 u92 92),Z922⟩,⟨Z1477,Z4943,Z1477,Z1477⟩,⟨(R u45 Z2335 45),Z5329,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3460,Z6825,(R u65 Z226 65)⟩,⟨Z1042,Z4502,Z7664,Z1042⟩,⟨Z1609,(R (R Z5029 u38 38) u102 102),Z1609,Z1609⟩,⟨(R u113 Z2613 113),Z5451,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z383,Z3656,(R Z6982 u92 92),Z383⟩,⟨Z1189,(R Z4756 u78 78),Z1189,Z1189⟩,⟨Z1867,(R Z5124 u78 78),Z1867,Z1867⟩,⟨(R u56 Z2841 56),Z5569,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z577 16),Z3883,Z7211,(R u16 Z577 16)⟩,⟨Z1317,Z4846,Z1317,Z1317⟩,⟨Z2202,Z5216,Z2202,Z2202⟩,⟨(R u107 Z3041 107),Z5707,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u56 Z3275 56),Z6478,(R u1 Z100 1)⟩,⟨Z967,Z4202,(R Z7502 u92 92),Z967⟩,⟨(R u94 Z1546 94),Z4963,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2490 49),Z5351,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3506,Z6884,(R (R Z295 u78 78) u102 102)⟩,⟨Z1099,(R (R Z4560 u38 38) u102 102),(R Z7695 u92 92),Z1099⟩,⟨Z1625,(R Z5061 u78 78),Z1625,Z1625⟩,⟨Z2674,(R (R Z5487 u38 38) u102 102),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z434 65),Z3719,Z7039,(R u65 Z434 65)⟩,⟨(R u56 Z1211 56),Z4775,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u45 Z1904 45),(R Z5145 u78 78),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u56 Z2861 56),Z5598,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u45 Z634 45),Z4004,(R Z7238 u92 92),(R u45 Z634 45)⟩,⟨(R u94 Z1350 94),(R (R Z4868 u38 38) u102 102),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u107 Z2230 107),Z5238,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3080,Z5750,Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z165,Z3318,Z6723,Z165⟩,⟨Z994,Z4270,Z7558,Z994⟩,⟨Z1572,Z4982,Z1572,Z1572⟩,⟨(R u113 Z2517 113),Z5375,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z332,Z3569,Z6914,Z332⟩,⟨(R u94 Z1138 94),(R (R Z4640 u38 38) u102 102),(R Z7754 u92 92),(R u94 Z1138 94)⟩,⟨Z1745,(R Z5081 u78 78),Z1745,Z1745⟩,⟨(R u113 Z2719 113),Z5521,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z489,Z3799,Z7092,Z489⟩,⟨Z1239,Z4800,Z1239,Z1239⟩,⟨Z2035,(R (R (R Z5165 u38 38) u78 78) u102 102),Z2035,Z2035⟩,⟨Z2958,(R (R Z5626 u38 38) u102 102),Z2958,Z2958⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4048,Z7286,(R (R Z773 u80 80) u111 111)⟩,⟨Z1404,(R Z4906 u78 78),Z1404,Z1404⟩,⟨(R u107 Z2270 107),(R (R Z5260 u38 38) u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3124 45),Z5776,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3141 109),Z5788,(R u1 Z8 1)⟩,⟨(R u16 Z779 16),Z4070,Z7291,(R u16 Z779 16)⟩,⟨(R Z1411 u92 92),(R Z4911 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z5267,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z175,Z3328,Z6752,Z175⟩,⟨Z999,(R (R Z4338 u38 38) u102 102),Z7570,Z999⟩,⟨Z1577,Z4989,Z1577,Z1577⟩,⟨(R u49 Z2524 49),Z5387,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z340,Z3578,Z6935,Z340⟩,⟨Z1148,Z4688,(R Z7761 u92 92),Z1148⟩,⟨Z1772,(R Z5088 u78 78),Z1772,Z1772⟩,⟨Z2734,Z5529,Z2734,Z2734⟩⟩,⟨⟨Z505,Z3827,Z7114,Z505⟩,⟨(R Z1250 u120 120),Z4806,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2046 u111 111),(R Z5175 u78 78),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2965,Z5642,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u94 Z3199 94),(R (R Z5837 u38 38) u102 102),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4118,Z7426,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1428,(R (R Z4929 u38 38) u102 102),Z1428,Z1428⟩,⟨(R u109 Z2315 109),Z5295,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z192,Z3395,Z6803,Z192⟩,⟨Z1025,Z4424,Z7640,Z1025⟩,⟨Z1593,Z5010,Z1593,Z1593⟩,⟨(R u113 Z2556 113),(R (R Z5423 u38 38) u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3619,Z6963,(R u16 Z361 16)⟩,⟨Z1178,Z4742,Z7834,Z1178⟩,⟨Z1841,(R Z5109 u78 78),Z1841,Z1841⟩,⟨(R u56 Z2797 56),Z5550,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u107 Z548 107),Z3868,Z7191,(R u107 Z548 107)⟩,⟨Z1301,Z4829,Z1301,Z1301⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5202,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2999,Z5678,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3260 u111 111),Z6402,(R u65 Z65 65)⟩,⟨Z932,(R (R (R Z4159 u38 38) u78 78) u102 102),Z7465,Z932⟩,⟨(R Z1491 u30 30),Z4950,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2361 109),Z5334,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3472,(R Z6841 u92 92),(R u65 Z237 65)⟩,⟨Z1065,Z4516,Z7678,Z1065⟩,⟨Z1614,Z5036,Z1614,Z1614⟩,⟨(R u56 Z2633 56),Z5463,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z392,Z3680,(R Z6998 u92 92),Z392⟩,⟨Z1195,(R Z4761 u78 78),Z1195,Z1195⟩,⟨Z1876,(R Z5129 u78 78),Z1876,Z1876⟩,⟨(R u56 Z2847 56),Z5584,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z593,Z3976,Z7219,Z593⟩,⟨(R Z1328 u30 30),(R (R Z4851 u38 38) u102 102),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u43 Z2210 43),Z5223,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3052,Z5714,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u112 Z3293 112),(R Z6557 u92 92),(R u65 Z118 65)⟩,⟨Z980,(R (R Z4222 u38 38) u102 102),Z7510,Z980⟩,⟨(R u94 Z1554 94),Z4968,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u113 Z2506 113),Z5360,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3531,(R Z6891 u92 92),Z300⟩,⟨Z1108,Z4582,Z7711,Z1108⟩,⟨(R u94 Z1653 94),(R Z5066 u78 78),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R Z2679 u120 120),Z5508,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z466,Z3735,Z7052,Z466⟩,⟨(R u56 Z1219 56),Z4783,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1996,(R Z5150 u78 78),Z1996,Z1996⟩,⟨(R u49 Z2902 49),Z5608,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z664 109),Z4014,(R Z7252 u92 92),(R u109 Z664 109)⟩,⟨Z1360,(R (R Z4877 u38 38) u102 102),Z1360,Z1360⟩,⟨(R u107 Z2239 107),Z5246,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3100 u92 92),Z5758,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3158,(R (R Z5794 u38 38) u102 102),(R u65 Z19 65)⟩,⟨(R u16 Z785 16),Z4080,Z7406,(R u16 Z785 16)⟩,⟨Z1416,(R Z4915 u78 78),Z1416,Z1416⟩,⟨(R u45 Z2297 45),Z5271,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z180,Z3351,Z6763,Z180⟩,⟨Z1003,Z4366,Z7584,Z1003⟩,⟨Z1581,(R (R Z4994 u38 38) u102 102),Z1581,Z1581⟩,⟨(R u49 Z2528 49),(R (R Z5391 u38 38) u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z346,Z3585,Z6943,Z346⟩,⟨Z1153,Z4728,(R Z7765 u92 92),Z1153⟩,⟨Z1781,(R (R (R Z5094 u38 38) u78 78) u102 102),Z1781,Z1781⟩,⟨(R Z2759 u38 38),Z5533,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z509,Z3831,Z7124,Z509⟩,⟨Z1254,Z4813,Z1254,Z1254⟩,⟨(R u56 Z2055 56),(R Z5182 u78 78),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2984,(R (R Z5655 u38 38) u102 102),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3211,Z5872,(R u1 Z37 1)⟩,⟨Z898,(R Z4132 u78 78),Z7433,Z898⟩,⟨Z1432,Z4935,Z1432,Z1432⟩,⟨(R u109 Z2323 109),Z5311,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z199 1),Z3439,Z6810,(R u1 Z199 1)⟩,⟨Z1034,Z4464,(R Z7647 u92 92),Z1034⟩,⟨Z1602,Z5014,Z1602,Z1602⟩,⟨(R u49 Z2588 49),(R (R Z5435 u38 38) u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3635,(R Z6972 u92 92),(R u16 Z370 16)⟩,⟨Z1182,Z4749,Z7847,Z1182⟩,⟨Z1853,(R Z5115 u78 78),Z1853,Z1853⟩,⟨Z2830,Z5557,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z557 107),Z3876,Z7199,(R u107 Z557 107)⟩,⟨Z1306,Z4836,Z1306,Z1306⟩,⟨Z2169,Z5209,Z2169,Z2169⟩,⟨(R u43 Z3009 43),(R (R Z5684 u38 38) u102 102),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3264,Z6422,(R u65 Z69 65)⟩,⟨Z941,(R Z4168 u78 78),Z7480,Z941⟩,⟨(R u94 Z1496 94),Z4954,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u112 Z2475 112),Z5340,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z261,Z3493,Z6859,Z261⟩,⟨Z1090,Z4542,Z7683,Z1090⟩,⟨Z1618,Z5046,Z1618,Z1618⟩,⟨(R u56 Z2646 56),Z5472,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z401 u80 80),Z3707,Z7013,(R Z401 u80 80)⟩,⟨Z1199,Z4768,Z1199,Z1199⟩,⟨Z1884,(R Z5136 u78 78),Z1884,Z1884⟩,⟨(R u56 Z2852 56),Z5588,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3990,(R Z7228 u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1333 u30 30),Z4858,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2222 43),(R (R Z5227 u38 38) u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3070,(R (R Z5725 u38 38) u102 102),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u112 Z3300 112),Z6685,(R u65 Z130 65)⟩,⟨Z986,Z4244,(R Z7524 u92 92),Z986⟩,⟨(R u94 Z1563 94),Z4973,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u113 Z2510 113),(R (R Z5365 u38 38) u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z319,Z3546,Z6900,Z319⟩,⟨(R u94 Z1123 94),(R (R Z4592 u38 38) u102 102),Z7731,(R u94 Z1123 94)⟩,⟨(R (R Z1676 u80 80) u92 92),(R Z5072 u78 78),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u49 Z2699 49),Z5512,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z477,Z3765,(R Z7072 u92 92),Z477⟩,⟨Z1228,Z4788,Z1228,Z1228⟩,⟨Z2018,(R Z5156 u78 78),Z2018,Z2018⟩,⟨(R u113 Z2928 113),Z5614,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,Z4038,(R Z7256 u92 92),Z724⟩,⟨Z1371,Z4886,Z1371,Z1371⟩,⟨(R u43 Z2244 43),(R (R Z5250 u38 38) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3104 u92 92),(R (R Z5762 u38 38) u102 102),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3181 u30 30),(R (R Z5820 u38 38) u102 102),(R u65 Z23 65)⟩,⟨(R u16 Z794 16),(R (R Z4090 u38 38) u102 102),Z7411,(R u16 Z794 16)⟩,⟨Z1420,Z4921,Z1420,Z1420⟩,⟨(R u45 Z2301 45),(R (R Z5277 u38 38) u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z184,Z3372,Z6790,Z184⟩,⟨Z1007,Z4384,(R Z7596 u92 92),Z1007⟩,⟨Z1585,Z5000,Z1585,Z1585⟩,⟨(R u49 Z2532 49),Z5402,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z351,Z3595,Z6951,Z351⟩,⟨Z1157,Z4734,Z7804,Z1157⟩,⟨(R u43 Z1792 43),(R Z5101 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2784 u102 102) u120 120),Z5539,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z3858,Z7149,(R u43 Z519 43)⟩,⟨Z1267,Z4817,Z1267,Z1267⟩,⟨(R u112 Z2080 112),Z5194,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2991,Z5663,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3236,Z6050,(R u1 Z41 1)⟩,⟨Z907,(R Z4144 u78 78),Z7443,Z907⟩,⟨Z1437,Z4940,Z1437,Z1437⟩,⟨(R u109 Z2327 109),Z5324,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3455,Z6821,(R u1 Z213 1)⟩,⟨(R Z1039 u92 92),(R (R Z4484 u38 38) u102 102),(R Z7651 u92 92),(R Z1039 u92 92)⟩,⟨Z1606,Z5020,Z1606,Z1606⟩,⟨(R u113 Z2603 113),Z5443,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z376,Z3652,Z6979,Z376⟩,⟨Z1186,(R Z4753 u78 78),Z7851,Z1186⟩,⟨Z1862,(R (R (R Z5119 u38 38) u78 78) u102 102),Z1862,Z1862⟩,⟨(R Z2836 u120 120),(R (R Z5563 u38 38) u102 102),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z568,Z3880,(R Z7205 u92 92),Z568⟩,⟨Z1311,Z4840,Z1311,Z1311⟩,⟨Z2178,Z5213,Z2178,Z2178⟩,⟨(R u107 Z3033 107),Z5691,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z88,(R u56 Z3269 56),Z6438,Z88⟩,⟨Z959,(R Z4184 u78 78),Z7487,Z959⟩,⟨Z1506,(R (R Z4958 u38 38) u102 102),Z1506,Z1506⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),Z5345,(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z276,Z3500,Z6875,Z276⟩,⟨Z1095,(R (R Z4557 u38 38) u102 102),(R Z7689 u92 92),Z1095⟩,⟨Z1622,(R Z5057 u78 78),Z1622,Z1622⟩,⟨Z2663,(R (R Z5482 u38 38) u102 102),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z414 1),Z3715,Z7033,(R u1 Z414 1)⟩,⟨Z1206,Z4772,Z1206,Z1206⟩,⟨Z1888,(R (R (R Z5140 u38 38) u78 78) u102 102),Z1888,Z1888⟩,⟨(R u56 Z2857 56),Z5595,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z618,Z3998,Z7235,Z618⟩,⟨Z1341,Z4865,Z1341,Z1341⟩,⟨(R u107 Z2226 107),Z5235,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3076,(R (R Z5731 u38 38) u102 102),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z161,(R u112 Z3309 112),Z6713,Z161⟩,⟨Z991,Z4251,Z7542,Z991⟩,⟨(R u94 (R Z1569 u78 78) 94),Z4979,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u113 Z2514 113),Z5372,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z329,Z3557,Z6906,Z329⟩,⟨(R u94 Z1132 94),(R (R Z4624 u38 38) u102 102),(R Z7746 u92 92),(R u94 Z1132 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5077 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2713 113),Z5518,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z484,Z3774,Z7081,Z484⟩,⟨Z1233,Z4797,Z1233,Z1233⟩,⟨Z2028,(R Z5162 u78 78),Z2028,Z2028⟩,⟨Z2949,Z5622,Z2949,Z2949⟩⟩,⟨⟨Z764,Z4043,Z7271,Z764⟩,⟨Z1384,Z4903,Z1384,Z1384⟩,⟨(R u43 Z2251 43),Z5257,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3113 45),Z5771,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u94 Z3188 94),(R (R Z5826 u38 38) u102 102),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4098,Z7419,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1424,Z4925,Z1424,Z1424⟩,⟨(R u45 Z2310 45),(R (R Z5286 u38 38) u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z188,Z3378,(R Z6796 u92 92),Z188⟩,⟨Z1018,Z4414,(R Z7633 u92 92),Z1018⟩,⟨Z1589,(R (R Z5004 u38 38) u102 102),Z1589,Z1589⟩,⟨(R u113 Z2552 113),Z5415,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3614,Z6958,(R u16 Z355 16)⟩,⟨Z1166,Z4738,Z7812,Z1166⟩,⟨(R u107 Z1828 107),(R Z5105 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2792 56),(R (R Z5543 u38 38) u102 102),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u43 Z532 43),Z3862,Z7172,(R u43 Z532 43)⟩,⟨Z1283,Z4825,Z1283,Z1283⟩,⟨Z2102,Z5198,Z2102,Z2102⟩,⟨Z2995,Z5670,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3244,Z6182,(R u1 Z45 1)⟩,⟨Z923,(R Z4152 u78 78),(R Z7450 u92 92),Z923⟩,⟨(R Z1487 u30 30),(R (R Z4944 u38 38) u102 102),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2336 45),Z5330,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3462,Z6826,(R u65 Z227 65)⟩,⟨Z1044,Z4504,Z7666,Z1044⟩,⟨Z1610,(R (R Z5030 u38 38) u102 102),Z1610,Z1610⟩,⟨(R u113 Z2614 113),Z5453,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z385,Z3658,Z6988,Z385⟩,⟨Z1190,(R Z4757 u78 78),Z1190,Z1190⟩,⟨Z1869,(R Z5125 u78 78),Z1869,Z1869⟩,⟨(R u56 Z2842 56),Z5570,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z579,Z3884,Z7212,Z579⟩,⟨Z1321,Z4847,Z1321,Z1321⟩,⟨Z2203,Z5219,Z2203,Z2203⟩,⟨(R u107 Z3042 107),Z5708,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3277,Z6489,(R u1 Z104 1)⟩,⟨Z968,Z4206,Z7504,Z968⟩,⟨(R u94 Z1547 94),Z4964,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u49 Z2493 49),Z5352,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3517,Z6886,(R Z296 u102 102)⟩,⟨Z1101,Z4562,(R Z7696 u92 92),Z1101⟩,⟨(R u16 Z1631 16),(R Z5062 u78 78),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2675 u120 120),Z5491,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3721,Z7041,(R u65 Z437 65)⟩,⟨(R u56 Z1214 56),(R (R Z4776 u38 38) u102 102),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u45 Z1905 45),(R Z5146 u78 78),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u56 Z2862 56),Z5599,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u109 Z657 109),Z4006,Z7244,(R u109 Z657 109)⟩,⟨(R u94 Z1351 94),Z4873,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u107 Z2232 107),(R (R Z5239 u38 38) u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3083,Z5751,Z3083,Z3083⟩⟩⟩,⟨⟨⟨Z166,Z3321,Z6736,Z166⟩,⟨Z995,Z4278,Z7561,Z995⟩,⟨Z1573,(R (R Z4983 u38 38) u102 102),Z1573,Z1573⟩,⟨(R u113 Z2518 113),Z5379,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z333,Z3570,Z6916,Z333⟩,⟨(R u94 Z1139 94),(R (R Z4642 u38 38) u102 102),(R Z7755 u92 92),(R u94 Z1139 94)⟩,⟨(R Z1754 u38 38),(R Z5082 u78 78),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2720 113),Z5522,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z495,Z3800,Z7094,Z495⟩,⟨Z1241,Z4801,Z1241,Z1241⟩,⟨Z2038,(R (R (R Z5166 u38 38) u78 78) u102 102),Z2038,Z2038⟩,⟨Z2959,(R (R Z5629 u38 38) u102 102),Z2959,Z2959⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4052 u78 78),Z7287,(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1407 u92 92),(R Z4907 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2271 107),Z5261,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3125 45),Z5777,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3143 109),(R (R Z5789 u38 38) u102 102),(R u1 Z9 1)⟩,⟨(R u16 Z780 16),Z4072,Z7292,(R u16 Z780 16)⟩,⟨Z1412,(R Z4912 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2276 107),Z5268,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z176,Z3335,(R Z6754 u92 92),Z176⟩,⟨Z1000,(R (R Z4340 u38 38) u102 102),Z7573,Z1000⟩,⟨Z1578,Z4990,Z1578,Z1578⟩,⟨(R u49 Z2525 49),Z5388,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z341,Z3579,(R Z6936 u92 92),Z341⟩,⟨Z1149,Z4722,(R Z7762 u92 92),Z1149⟩,⟨(R Z1778 u102 102),(R Z5089 u78 78),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u56 Z2736 56),Z5530,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z506 u78 78),Z3828,Z7116,(R Z506 u78 78)⟩,⟨(R Z1251 u120 120),Z4810,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2047 u111 111),(R Z5176 u78 78),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2968,Z5651,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u94 Z3200 94),Z5850,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4120,Z7429,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1429,Z4930,Z1429,Z1429⟩,⟨(R u109 Z2316 109),Z5300,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z193,Z3417,Z6804,Z193⟩,⟨Z1027,Z4428,(R Z7644 u92 92),Z1027⟩,⟨Z1599,Z5011,Z1599,Z1599⟩,⟨(R u113 Z2557 113),Z5431,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3620,Z6967,(R u16 Z364 16)⟩,⟨Z1179,(R (R Z4743 u38 38) u102 102),Z7844,Z1179⟩,⟨Z1847,(R Z5112 u78 78),Z1847,Z1847⟩,⟨Z2804,(R (R Z5551 u38 38) u102 102),Z2804,Z2804⟩⟩,⟨⟨(R u107 Z551 107),Z3873,(R Z7192 u92 92),(R u107 Z551 107)⟩,⟨Z1302,(R (R Z4830 u38 38) u102 102),Z1302,Z1302⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5205,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3002 43),Z5679,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3261 u111 111),Z6406,(R u65 Z66 65)⟩,⟨Z933,(R (R (R Z4160 u38 38) u78 78) u102 102),Z7466,Z933⟩,⟨Z1492,Z4951,Z1492,Z1492⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5337,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3488,(R Z6843 u92 92),(R u65 Z239 65)⟩,⟨Z1070,Z4518,Z7680,Z1070⟩,⟨Z1615,Z5039,Z1615,Z1615⟩,⟨(R u56 Z2634 56),Z5464,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z395,Z3683,(R Z6999 u92 92),Z395⟩,⟨Z1196,(R Z4765 u78 78),Z1196,Z1196⟩,⟨Z1879,(R (R (R Z5130 u38 38) u78 78) u102 102),Z1879,Z1879⟩,⟨(R u56 Z2849 56),Z5585,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z606,(R Z3978 u78 78),Z7223,Z606⟩,⟨(R Z1329 u30 30),Z4852,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u43 Z2211 43),Z5224,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3063,Z5716,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3294,(R Z6558 u92 92),(R u65 Z126 65)⟩,⟨Z983,(R (R Z4223 u38 38) u102 102),Z7511,Z983⟩,⟨(R u94 Z1556 94),Z4969,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u113 Z2507 113),Z5361,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3536,Z6893,Z308⟩,⟨Z1111,Z4584,Z7723,Z1111⟩,⟨(R u94 Z1655 94),(R Z5067 u78 78),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R Z2680 u120 120),Z5509,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z471,Z3739,Z7068,Z471⟩,⟨(R u56 Z1220 56),Z4785,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2000,(R Z5151 u78 78),Z2000,Z2000⟩,⟨Z2916,(R (R Z5609 u38 38) u102 102),Z2916,Z2916⟩⟩,⟨⟨(R Z665 u78 78),Z4016,(R Z7253 u92 92),(R Z665 u78 78)⟩,⟨Z1361,(R (R Z4880 u38 38) u102 102),Z1361,Z1361⟩,⟨(R u107 Z2240 107),Z5247,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3101 u92 92),Z5759,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3169,(R (R Z5795 u38 38) u102 102),(R u65 Z20 65)⟩,⟨(R u16 Z788 16),Z4084,Z7407,(R u16 Z788 16)⟩,⟨Z1417,(R Z4918 u78 78),Z1417,Z1417⟩,⟨(R u45 Z2298 45),Z5274,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z181,Z3352,Z6779,Z181⟩,⟨Z1004,Z4368,(R Z7589 u92 92),Z1004⟩,⟨Z1582,Z4995,Z1582,Z1582⟩,⟨(R u49 Z2529 49),(R (R Z5394 u38 38) u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z347,Z3589,Z6947,Z347⟩,⟨Z1154,Z4730,(R Z7766 u92 92),Z1154⟩,⟨(R Z1782 u102 102),(R Z5096 u78 78),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R Z5534 u38 38) u102 102),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R Z510 u78 78),Z3833,Z7125,(R Z510 u78 78)⟩,⟨Z1255,Z4814,Z1255,Z1255⟩,⟨Z2056,(R Z5190 u78 78),Z2056,Z2056⟩,⟨Z2985,Z5660,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3232,Z5903,(R u1 Z38 1)⟩,⟨Z904,(R Z4138 u78 78),(R Z7434 u92 92),Z904⟩,⟨Z1433,Z4936,Z1433,Z1433⟩,⟨(R u109 Z2324 109),Z5312,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3451,Z6815,(R u1 Z200 1)⟩,⟨(R Z1036 u92 92),Z4474,(R Z7648 u92 92),(R Z1036 u92 92)⟩,⟨Z1603,Z5015,Z1603,Z1603⟩,⟨(R u49 Z2590 49),Z5437,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3637,Z6974,(R u16 Z371 16)⟩,⟨Z1183,Z4750,Z7848,Z1183⟩,⟨Z1856,(R Z5116 u78 78),Z1856,Z1856⟩,⟨Z2833,Z5558,Z2833,Z2833⟩⟩,⟨⟨(R u107 Z558 107),Z3877,Z7200,(R u107 Z558 107)⟩,⟨Z1307,Z4837,Z1307,Z1307⟩,⟨Z2175,Z5210,Z2175,Z2175⟩,⟨(R u43 Z3018 43),(R (R Z5685 u38 38) u102 102),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3265,Z6426,(R u65 Z70 65)⟩,⟨Z954,(R Z4178 u78 78),Z7483,Z954⟩,⟨(R u94 Z1497 94),Z4955,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u112 Z2478 112),Z5341,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z268,Z3495,Z6860,Z268⟩,⟨Z1091,Z4544,Z7684,Z1091⟩,⟨Z1619,Z5054,Z1619,Z1619⟩,⟨(R u56 Z2647 56),(R (R Z5473 u38 38) u102 102),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z403 u80 80),Z3708,Z7015,(R Z403 u80 80)⟩,⟨Z1201,Z4769,Z1201,Z1201⟩,⟨Z1885,(R Z5137 u78 78),Z1885,Z1885⟩,⟨(R u56 Z2853 56),(R (R Z5590 u38 38) u102 102),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z615 u92 92),Z3992,Z7230,(R Z615 u92 92)⟩,⟨(R u94 Z1338 94),Z4859,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u43 Z2223 43),Z5232,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3073,(R (R Z5726 u38 38) u102 102),Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z139,(R u112 Z3302 112),Z6690,Z139⟩,⟨Z988,Z4246,(R Z7526 u92 92),Z988⟩,⟨(R u94 (R Z1566 u78 78) 94),Z4976,(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u113 Z2511 113),Z5367,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z320,Z3547,Z6902,Z320⟩,⟨(R u94 Z1126 94),Z4600,(R Z7741 u92 92),(R u94 Z1126 94)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5074 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2700 49),(R (R Z5513 u38 38) u102 102),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z478,Z3767,Z7074,Z478⟩,⟨Z1229,Z4789,Z1229,Z1229⟩,⟨Z2020,(R (R (R Z5157 u38 38) u78 78) u102 102),Z2020,Z2020⟩,⟨(R u113 Z2934 113),Z5615,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z729 16),Z4040,Z7268,(R u16 Z729 16)⟩,⟨Z1381,Z4891,Z1381,Z1381⟩,⟨(R u43 Z2245 43),Z5251,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3105,(R (R Z5765 u38 38) u102 102),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3182 u30 30),(R (R Z5821 u38 38) u102 102),(R u65 Z24 65)⟩,⟨(R u16 Z798 16),(R (R Z4091 u38 38) u102 102),Z7412,(R u16 Z798 16)⟩,⟨Z1421,Z4922,Z1421,Z1421⟩,⟨(R u45 Z2306 45),Z5282,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z185,Z3373,Z6793,Z185⟩,⟨Z1008,(R (R Z4390 u38 38) u102 102),Z7608,Z1008⟩,⟨Z1586,Z5001,Z1586,Z1586⟩,⟨(R u113 Z2549 113),Z5405,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z352,Z3596,Z6954,Z352⟩,⟨Z1158,Z4735,Z7808,Z1158⟩,⟨(R u43 Z1801 43),(R Z5102 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2785 u102 102),Z5540,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u43 Z522 43),Z3859,Z7165,(R u43 Z522 43)⟩,⟨Z1276,(R (R Z4818 u38 38) u102 102),Z1276,Z1276⟩,⟨(R u112 Z2084 112),Z5195,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2992,(R (R Z5664 u38 38) u102 102),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3237,Z6054,(R u1 Z42 1)⟩,⟨Z908,(R Z4146 u78 78),(R Z7445 u92 92),Z908⟩,⟨Z1439,Z4941,Z1439,Z1439⟩,⟨(R (R u109 Z2328 109) u111 111),Z5327,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u65 Z221 65),Z3456,Z6822,(R u65 Z221 65)⟩,⟨(R Z1040 u92 92),Z4490,Z7662,(R Z1040 u92 92)⟩,⟨Z1607,(R (R Z5021 u38 38) u102 102),Z1607,Z1607⟩,⟨(R u113 Z2604 113),Z5444,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z380,Z3653,Z6980,Z380⟩,⟨Z1187,(R Z4754 u78 78),Z7852,Z1187⟩,⟨Z1863,(R Z5120 u78 78),Z1863,Z1863⟩,⟨(R Z2837 u120 120),(R (R Z5564 u38 38) u102 102),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z570 16),Z3881,Z7207,(R u16 Z570 16)⟩,⟨Z1315,(R (R Z4841 u38 38) u102 102),Z1315,Z1315⟩,⟨Z2179,(R (R Z5214 u38 38) u102 102),Z2179,Z2179⟩,⟨(R u107 Z3035 107),Z5705,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3271,Z6442,(R u1 Z89 1)⟩,⟨Z960,(R Z4186 u78 78),Z7488,Z960⟩,⟨Z1507,Z4959,Z1507,Z1507⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z5349,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z285,Z3501,Z6878,Z285⟩,⟨Z1096,(R (R Z4558 u38 38) u102 102),(R Z7690 u92 92),Z1096⟩,⟨Z1623,(R Z5058 u78 78),Z1623,Z1623⟩,⟨Z2668,(R (R Z5485 u38 38) u102 102),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z420 1),Z3716,Z7036,(R u1 Z420 1)⟩,⟨(R u56 Z1208 56),Z4773,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1889,(R Z5141 u78 78),Z1889,Z1889⟩,⟨(R u56 Z2858 56),Z5596,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u45 Z622 45),Z4000,Z7236,(R u45 Z622 45)⟩,⟨Z1342,Z4866,Z1342,Z1342⟩,⟨(R u107 Z2228 107),Z5236,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3077,Z5736,Z3077,Z3077⟩⟩⟩,⟨⟨⟨Z162,(R Z3312 u120 120),Z6719,Z162⟩,⟨Z992,Z4262,Z7543,Z992⟩,⟨(R u94 (R Z1570 u78 78) 94),Z4980,(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u113 Z2515 113),Z5373,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z330,Z3564,Z6909,Z330⟩,⟨(R u94 Z1135 94),(R (R Z4626 u38 38) u102 102),(R Z7747 u92 92),(R u94 Z1135 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5079 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2714 113),Z5519,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z485,Z3793,(R Z7085 u92 92),Z485⟩,⟨Z1235,Z4798,Z1235,Z1235⟩,⟨Z2029,(R Z5163 u78 78),Z2029,Z2029⟩,⟨Z2950,Z5623,Z2950,Z2950⟩⟩,⟨⟨Z767,Z4044,Z7283,Z767⟩,⟨Z1385,(R Z4904 u78 78),Z1385,Z1385⟩,⟨(R u43 Z2252 43),Z5258,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 Z3115 45),Z5772,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u94 Z3191 94),(R (R Z5827 u38 38) u102 102),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4100,Z7422,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1425,Z4926,Z1425,Z1425⟩,⟨(R u45 Z2311 45),(R (R Z5289 u38 38) u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z189,Z3382,Z6798,Z189⟩,⟨Z1019,Z4416,Z7635,Z1019⟩,⟨Z1590,Z5005,Z1590,Z1590⟩,⟨(R u113 Z2553 113),Z5416,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z356,Z3615,Z6959,Z356⟩,⟨Z1167,Z4739,Z7814,Z1167⟩,⟨Z1833,(R Z5106 u78 78),Z1833,Z1833⟩,⟨(R u56 Z2793 56),Z5544,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u107 Z542 107),Z3863,Z7188,(R u107 Z542 107)⟩,⟨Z1286,Z4826,Z1286,Z1286⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5199,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2996,Z5671,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3246,(R Z6195 u92 92),(R u65 Z62 65)⟩,⟨Z929,(R Z4156 u78 78),(R Z7451 u92 92),Z929⟩,⟨(R Z1488 u30 30),Z4945,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2339 45),Z5331,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3464,Z6827,(R u65 Z231 65)⟩,⟨Z1056,Z4508,Z7672,Z1056⟩,⟨Z1611,(R (R Z5033 u38 38) u102 102),Z1611,Z1611⟩,⟨(R u113 Z2616 113),(R (R Z5456 u38 38) u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,Z3660,Z6989,Z386⟩,⟨Z1192,(R Z4758 u78 78),Z1192,Z1192⟩,⟨Z1870,(R Z5126 u78 78),Z1870,Z1870⟩,⟨(R u56 Z2844 56),Z5574,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z582 16),Z3885,Z7214,(R u16 Z582 16)⟩,⟨Z1322,Z4848,Z1322,Z1322⟩,⟨Z2204,Z5220,Z2204,Z2204⟩,⟨(R u107 Z3044 107),(R (R Z5709 u38 38) u102 102),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u56 Z3279 56),(R Z6537 u92 92),(R u65 Z115 65)⟩,⟨Z970,Z4208,Z7505,Z970⟩,⟨(R u94 Z1549 94),Z4965,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2496 49),Z5353,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3521,Z6887,(R (R Z297 u78 78) u102 102)⟩,⟨Z1102,Z4568,Z7708,Z1102⟩,⟨(R u16 Z1633 16),(R Z5063 u78 78),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2676 u120 120),Z5493,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3722,Z7042,(R u65 Z440 65)⟩,⟨Z1215,Z4777,Z1215,Z1215⟩,⟨(R Z1913 u38 38),(R Z5147 u78 78),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u56 Z2864 56),(R (R Z5600 u38 38) u102 102),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u109 Z659 109),Z4008,Z7246,(R u109 Z659 109)⟩,⟨(R u94 Z1352 94),Z4874,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u107 Z2233 107),Z5241,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3089,Z5752,Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z167,Z3322,Z6747,Z167⟩,⟨Z996,(R (R Z4284 u38 38) u102 102),Z7563,Z996⟩,⟨Z1574,Z4984,Z1574,Z1574⟩,⟨(R u113 Z2519 113),Z5380,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z334,Z3572,Z6932,Z334⟩,⟨Z1140,(R (R Z4644 u38 38) u102 102),(R Z7756 u92 92),Z1140⟩,⟨Z1755,(R Z5085 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2725 113),(R (R Z5524 u38 38) u102 102),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z499,Z3813,Z7107,Z499⟩,⟨Z1244,Z4802,Z1244,Z1244⟩,⟨Z2041,(R (R (R Z5169 u38 38) u78 78) u102 102),Z2041,Z2041⟩,⟨Z2960,(R (R Z5630 u38 38) u102 102),Z2960,Z2960⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4054,Z7288,(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1408 u92 92),(R Z4908 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2272 107),Z5262,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3134 109),Z5778,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39976 ok39976)
