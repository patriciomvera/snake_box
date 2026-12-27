import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s19131 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 819738698689347608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101717107957927) (lf 1008908579434659898) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369933) (lf 7010609514903689986084) (lf 8389369933) (lf 8389369933)) (lf 3490135)) (node (node (lf 42334217707533) (lf 900806791724859422) (lf 42334217707533) (lf 42334217707533)) (node (lf 140200551866551) (lf 1153044112770859068) (lf 140200551866551) (lf 140200551866551)) (node (lf 1908841) (lf 9003056040948131495986) (lf 1908841) (lf 1908841)) (lf 107212585238552)) (node (node (lf 828746454143238280) (lf 102258474057768) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1679437) (lf 1153011673150554124) (lf 1679437) (lf 1679437)) (lf 16577880247) (lf 1008918479804039244)) (node (node (lf 57727112224777) (lf 109959216431148) (lf 57727112224777) (lf 57727112224777)) (node (lf 102762974726248130400632852) (lf 9002947934765865107470) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293453) (lf 139646432804880))) (node (node (node (lf 1089541) (lf 819738698689396760) (lf 1089541) (lf 1089541)) (node (lf 8120639529) (lf 954875279242330188) (lf 8120639529) (lf 8120639529)) (node (lf 8657838161) (lf 9003074047650059616292) (lf 8657838161) (lf 8657838161)) (lf 3309933)) (node (node (lf 113259295359110) (lf 819741997224280094) (lf 113259295359110) (lf 113259295359110)) (node (lf 1614019) (lf 7674584199774221926408) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590572) (lf 9003074058645175894072) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 89620801880094)) (node (node (lf 14832607381) (lf 837769590141796392) (lf 14832607381) (lf 14832607381)) (node (lf 1062970472298815690) (lf 846777889042399244) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 2056315) (lf 1144037463741677664)) (node (node (lf 59926403915789) (lf 123153624596524) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777863) (lf 6789203541226405904404) (lf 1777863) (lf 1777863)) (lf 3227941) (lf 900822184887795728))) (node (node (node (lf 2617368583) (lf 7379535382582227583000) (lf 2617368583) (lf 2617368583)) (node (lf 105015911276699) (lf 1144037459111116896) (lf 105015911276699) (lf 105015911276699)) (node (lf 1990891) (lf 6789203553321033809962) (lf 1990891) (lf 1990891)) (lf 3506557)) (node (node (lf 12013723795) (lf 7527109338470707314718) (lf 12013723795) (lf 12013723795)) (node (lf 8412670172895966150788) (lf 9445588724443871952904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958125) (lf 8781713131959281877052) (lf 1958125) (lf 1958125)) (lf 102265520603182)) (node (node (lf 6509813777) (lf 123153624596520) (lf 6509813777) (lf 6509813777)) (node (lf 8781650092016033906830) (lf 1062963868517138444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 114852675792889672658288700) (lf 1143997876691730448)) (node (node (lf 1089971177395601554) (lf 1008918473160097838) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120967257) (lf 9003074038853966594068) (lf 8120967257) (lf 8120967257)) (lf 3522871) (lf 112158508154896))) (node (node (node (lf 110511187370119) (lf 9371864807339775852568) (lf 110511187370119) (lf 110511187370119)) (node (lf 34638576148511) (lf 1153044111160246308) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638241477) (lf 9445588743135569625130) (lf 15638241477) (lf 15638241477)) (lf 107214597963792)) (node (node (lf 10671562903) (lf 9371864810638310735902) (lf 10671562903) (lf 10671562903)) (node (lf 114912455598217) (lf 738671705165299724) (lf 114912455598217) (lf 114912455598217)) (lf 68727597867123) (lf 100066497888310)) (node (node (lf 125355399856260) (lf 918834384642424876) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448521) (lf 6936804512115580141582) (lf 14027448521) (lf 14027448521)) (lf 9408965512754617893054) (lf 113254932480016)) (node (node (lf 3825508373) (lf 8265060179407863906358) (lf 3825508373) (lf 3825508373)) (node (lf 104576584825608356753915930) (lf 6789203550022498926628) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3391821) (lf 139646433460240)))) (node (node (node (node (lf 1335429) (lf 83571205537816) (lf 1335429) (lf 1335429)) (node (lf 135802505322675) (lf 1144016568390221882) (lf 135802505322675) (lf 135802505322675)) (node (lf 14832804045) (lf 8781496945983028166692) (lf 14832804045) (lf 14832804045)) (lf 3375457)) (node (node (lf 9887797121270128132100) (lf 86869740421150) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819341497) (lf 765686706262343688) (lf 12819341497) (lf 12819341497)) (node (lf 13282128667113555558440) (lf 9445831941913494585394) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 89620801224734)) (node (node (lf 972878684850651272) (lf 8053424168) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 44535388872717) (lf 828755793682972684) (lf 44535388872717) (lf 44535388872717)) (lf 70926621139061) (lf 954876383787122766)) (node (node (lf 102266058326154) (lf 1008918473160097836) (lf 102266058326154) (lf 102266058326154)) (node (lf 8117540287063797563540) (lf 6567779561946705330196) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3408153) (lf 113254932529168))) (node (node (node (lf 2483134469) (lf 1008889885857529880) (lf 2483134469) (lf 2483134469)) (node (lf 1531963) (lf 1008918475039309900) (lf 1531963) (lf 1531963)) (node (lf 1153045214564942040) (lf 6789167522324991524902) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3252619)) (node (node (lf 1140973581) (lf 954849988058660894) (lf 1140973581) (lf 1140973581)) (node (lf 46734412161093) (lf 6789167505832317108232) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307833233612) (lf 8781505966376422457404) (lf 130307833233612) (lf 130307833233612)) (lf 123156241842216)) (node (node (lf 14765490330) (lf 102262634922024) (lf 14765490330) (lf 14765490330)) (node (lf 44535523139655) (lf 1153022668266995724) (lf 44535523139655) (lf 44535523139655)) (lf 17114816755) (lf 711652306021711888)) (node (node (lf 61027123585067) (lf 139646433460268) (lf 61027123585067) (lf 61027123585067)) (node (lf 1728663) (lf 9445534687845413175316) (lf 1728663) (lf 1728663)) (lf 3211559) (lf 102262634922000))) (node (node (node (lf 13355786375) (lf 837753101896597528) (lf 13355786375) (lf 13355786375)) (node (lf 9224227824150620029098) (lf 129757338238988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 9002812842170206535722) (lf 1990819) (lf 1990819)) (lf 3408255)) (node (node (lf 117108257235091) (lf 9371783745845017919518) (lf 117108257235091) (lf 117108257235091)) (node (lf 15503794375) (lf 8707800026287440527368) (lf 15503794375) (lf 15503794375)) (node (lf 1941737) (lf 9445831947411052724284) (lf 1941737) (lf 1941737)) (lf 116561319460910)) (node (node (lf 319523) (lf 139646433460264) (lf 319523) (lf 319523)) (node (lf 44535523155985) (lf 1153049056546455564) (lf 44535523155985) (lf 44535523155985)) (lf 2089087) (lf 819741997224149008)) (node (node (lf 3825623077) (lf 116556554731566) (lf 3825623077) (lf 3825623077)) (node (lf 8120901657) (lf 6789149506826970382372) (lf 8120901657) (lf 8120901657)) (lf 3350935) (lf 113257751363600))) (node (node (node (lf 109961364447366) (lf 8265096191712208519192) (lf 109961364447366) (lf 109961364447366)) (node (lf 69823216705567) (lf 1004407182454145074) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676901) (lf 9445831937515448074282) (lf 15906676901) (lf 15906676901)) (lf 113262784528400)) (node (node (lf 12282159251) (lf 8265096195010743402526) (lf 12282159251) (lf 12282159251)) (node (lf 8560262142083443769540) (lf 1153002877057400844) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8389566549) (lf 1008908582051905594)) (node (node (lf 127005875298439) (lf 100063611633708) (lf 127005875298439) (lf 127005875298439)) (node (lf 15101206733) (lf 8707691943194918322190) (lf 15101206733) (lf 15101206733)) (lf 70927023808609) (lf 8321826832)) (node (node (lf 7852236837) (lf 8265096208204882935862) (lf 7852236837) (lf 7852236837)) (node (lf 2056403) (lf 8560090981101837107236) (lf 2056403) (lf 2056403)) (lf 3408207) (lf 6715326495137909162008)))) (node (node (node (node (lf 1335431) (lf 900803493190008856) (lf 1335431) (lf 1335431)) (node (lf 9076653869361651826838) (lf 954873080487510088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 9002866882067200196644) (lf 778319) (lf 778319)) (lf 3514795)) (node (node (lf 43432789811215) (lf 900806791724892190) (lf 43432789811215) (lf 43432789811215)) (node (lf 17248542905) (lf 7010402333927667777544) (lf 17248542905) (lf 17248542905)) (node (lf 7449960491) (lf 8781496956978144444472) (lf 7449960491) (lf 7449960491)) (lf 878301993499017246)) (node (node (lf 1302683) (lf 102258474074152) (lf 1302683) (lf 1302683)) (node (lf 100344237589254090412032012) (lf 1044928579017981964) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 66528306077753) (lf 1144027568137027662)) (node (node (lf 33538124898341) (lf 113257751363628) (lf 33538124898341) (lf 33538124898341)) (node (lf 974937) (lf 8707601874500905631764) (lf 974937) (lf 974937)) (lf 3359007) (lf 8321875984))) (node (node (node (lf 10000343173) (lf 6863008534118911098904) (lf 10000343173) (lf 10000343173)) (node (lf 34638576115755) (lf 9371900865823608832078) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892581) (lf 9002812839971183280166) (lf 1892581) (lf 1892581)) (lf 3449251)) (node (node (lf 5435957263) (lf 6863008537417445982238) (lf 5435957263) (lf 5435957263)) (node (lf 125907840344261) (lf 6936804508817045258248) (lf 125907840344261) (lf 125907840344261)) (node (lf 13503516619794991923246) (lf 9445615774628938547260) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 100066497314860)) (node (node (lf 4228112399) (lf 109959216431144) (lf 4228112399) (lf 4228112399)) (node (lf 100948774286038799349235726) (lf 1062952873400696844) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846250171) (lf 837753097467133968)) (node (node (lf 61026049777679) (lf 100063880069166) (lf 61026049777679) (lf 61026049777679)) (node (lf 2023575) (lf 9002839851673342902292) (lf 2023575) (lf 2023575)) (lf 3391797) (lf 954873077803057168))) (node (node (node (lf 11208417415) (lf 900803496411463704) (lf 11208417415) (lf 11208417415)) (node (lf 1548349) (lf 1004400584444756004) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 9002839863767970807850) (lf 7315726437) (lf 7315726437)) (lf 3539327)) (node (node (lf 14295408773) (lf 900806794946347038) (lf 14295408773) (lf 14295408773)) (node (lf 57729796874309) (lf 9445795890026731372552) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908945) (lf 9445795923012080205892) (lf 1908945) (lf 1908945)) (lf 13087244334)) (node (node (lf 1400995) (lf 112155286683692) (lf 1400995) (lf 1400995)) (node (lf 53331750395977) (lf 1153055653616320524) (lf 53331750395977) (lf 53331750395977)) (lf 115457138711704186634616894) (lf 1008893184392282128)) (node (node (lf 4094058517) (lf 8322482222) (lf 4094058517) (lf 4094058517)) (node (lf 15101272265) (lf 6789167521225479897124) (lf 15101272265) (lf 15101272265)) (lf 3227973) (lf 116556286296080))) (node (node (node (lf 1812045835) (lf 1008889887468552216) (lf 1812045835) (lf 1812045835)) (node (lf 69823216607263) (lf 1098979471933464632) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003074085041038983332) (lf 8707691962986127622194) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 139651063988240)) (node (node (lf 1253401) (lf 1008893186003435550) (lf 1253401) (lf 1253401)) (node (lf 8560262142083443753096) (lf 828752495148040204) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 134706416615636) (lf 102265521143866)) (node (node (lf 1035927981061849222) (lf 918836583665713196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1745107) (lf 7674692289463813898254) (lf 1745107) (lf 1745107)) (lf 17249067233) (lf 102258474057744)) (node (node (lf 11363716799950965997588) (lf 100063880609846) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 2056347) (lf 9445534696641506197540) (lf 2056347) (lf 2056347)) (lf 3391829) (lf 7600770210677578252312)))) (node (node (node (node (lf 1597579) (lf 1008889885857513496) (lf 1597579) (lf 1597579)) (node (lf 8120639543) (lf 109959485259848) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 8707908128071660404772) (lf 1827023) (lf 1827023)) (lf 3309929)) (node (node (lf 113810124955787) (lf 1008893184392396830) (lf 113810124955787) (lf 113810124955787)) (node (lf 2105533) (lf 7674512142180183867400) (lf 2105533) (lf 2105533)) (node (lf 15772246187) (lf 9445588750832151019576) (lf 15772246187) (lf 15772246187)) (lf 927848736225869854)) (node (node (lf 10671579283) (lf 123151745138728) (lf 10671579283) (lf 10671579283)) (node (lf 121510062301381) (lf 828760191729549324) (lf 121510062301381) (lf 121510062301381)) (lf 113643749955258445950943288) (lf 1144030866671910996)) (node (node (lf 59927477723179) (lf 116556286296108) (lf 59927477723179) (lf 59927477723179)) (node (lf 974871) (lf 6789167512429386874900) (lf 974871) (lf 974871)) (lf 3490079) (lf 954863182198259728))) (node (node (node (lf 13221666949) (lf 8264961083723387158552) (lf 13221666949) (lf 13221666949)) (node (lf 94905178124558541550600218) (lf 9371954912317672259668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 8560136018197622521894) (lf 1876131) (lf 1876131)) (lf 3375485)) (node (node (lf 5435957257) (lf 8264961087021922041886) (lf 5435957257) (lf 5435957257)) (node (lf 125907840311429) (lf 8707709954294892953608) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911055) (lf 8707908141265799938108) (lf 16040911055) (lf 16040911055)) (lf 10939727916)) (node (node (lf 999903581552459918) (lf 1144026463994478632) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 131405666967695) (lf 1044942872669356044) (lf 131405666967695) (lf 131405666967695)) (lf 70926889492541) (lf 954846689523597328)) (node (node (lf 3959873587) (lf 1008908577555300398) (lf 3959873587) (lf 3959873587)) (node (lf 5973385289) (lf 9445579723841686962196) (lf 5973385289) (lf 5973385289)) (lf 3359031) (lf 927853678659469328))) (node (node (node (lf 40133852274697) (lf 7822338305145354944536) (lf 40133852274697) (lf 40133852274697)) (node (lf 8389107757) (lf 1004407181514620964) (lf 8389107757) (lf 8389107757)) (node (lf 7315693605) (lf 8707709972986590625834) (lf 7315693605) (lf 7315693605)) (lf 4496654352)) (node (node (lf 3691192343) (lf 7822338308443889827870) (lf 3691192343) (lf 3691192343)) (node (lf 99135754527527676485877828) (lf 828740400519954444) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16443662515) (lf 927848737836482614)) (node (node (lf 2751766533) (lf 8053440556) (lf 2751766533) (lf 2751766533)) (node (lf 114912858317001) (lf 8707601871202370748430) (lf 114912858317001) (lf 114912858317001)) (lf 9445881521099734106334) (lf 2953117712)) (node (node (lf 7852154901) (lf 837769594571014198) (lf 7852154901) (lf 7852154901)) (node (lf 761883) (lf 8707628904894762926116) (lf 761883) (lf 761883)) (lf 3408201) (lf 123153624596496))) (node (node (node (lf 11476787339) (lf 1143997876692516888) (lf 11476787339) (lf 11476787339)) (node (lf 12819292319) (lf 1062972120223285308) (lf 12819292319) (lf 12819292319)) (node (lf 15638257831) (lf 8707709977384637136946) (lf 15638257831) (lf 15638257831)) (lf 107212584632344)) (node (node (lf 84628054252196339615170568) (lf 1144001175227400222) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 13893214411) (lf 1044925280483049484) (lf 13893214411) (lf 13893214411)) (lf 8523817079) (lf 954873085252239432)) (node (node (lf 57728185999399) (lf 102262634922028) (lf 57728185999399) (lf 57728185999399)) (node (lf 1744981) (lf 9445579720543152078862) (lf 1744981) (lf 1744981)) (lf 3547567) (lf 116553870049296)) (node (node (lf 93694038668630720082395158) (lf 9371864826031473524794) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321741) (lf 8560118002699601379364) (lf 6510321741) (lf 6510321741)) (lf 3539285) (lf 711652312329994264))))) (node (node (node (node (node (lf 1106053) (lf 954846689523728408) (lf 1106053) (lf 1106053)) (node (lf 101717107957911) (lf 9371954898024021098554) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 7674692301558441803812) (lf 15101305045) (lf 15101305045)) (lf 3359067)) (node (node (lf 9887652990688889487364) (lf 927828389891735582) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 140200551866527) (lf 1153025966802100286) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500509225) (lf 9445777898717966041138) (lf 66527500509225) (lf 66527500509225)) (lf 89620399226904)) (node (node (lf 972861642219094152) (lf 112155286667304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 44535388921925) (lf 828753594659684364) (lf 44535388921925) (lf 44535388921925)) (lf 17114783975) (lf 112163273244748)) (node (node (lf 57728185999369) (lf 109959484866604) (lf 57728185999369) (lf 57728185999369)) (node (lf 134704738771093) (lf 9003074035555431710734) (lf 134704738771093) (lf 134704738771093)) (lf 3326221) (lf 100059182383120))) (node (node (node (lf 872488965) (lf 837753097467314200) (lf 872488965) (lf 872488965)) (node (lf 8120639513) (lf 954875279510765644) (lf 8120639513) (lf 8120639513)) (node (lf 106390194929471084095537232) (lf 9445795905419894161444) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3162479)) (node (node (lf 113260302033034) (lf 837756396002197534) (lf 113260302033034) (lf 113260302033034)) (node (lf 1630403) (lf 8707601867903835865096) (lf 1630403) (lf 1630403)) (node (lf 13429720636300764741676) (lf 9445795916415010439224) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 107212987924510)) (node (node (lf 12617728148) (lf 100063611633704) (lf 12617728148) (lf 12617728148)) (node (lf 1062970472097464516) (lf 1044936275599491084) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8523849851) (lf 13087244408)) (node (node (lf 59927477723149) (lf 1144037459110920236) (lf 59927477723149) (lf 59927477723149)) (node (lf 2023641) (lf 6936777493816350752788) (lf 2023641) (lf 2023641)) (lf 3309861) (lf 918836583665713168))) (node (node (node (lf 9597689991) (lf 7527109335172172431384) (lf 9597689991) (lf 9597689991)) (node (lf 105015911211163) (lf 1144037459111149664) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925315) (lf 6936777505910978658346) (lf 1925315) (lf 1925315)) (lf 3539325)) (node (node (lf 1220629) (lf 7822257243650597011486) (lf 1220629) (lf 1220629)) (node (lf 1630279) (lf 7674728314962298044424) (lf 1630279) (lf 1630279)) (node (lf 1958121) (lf 9003074060844199149628) (lf 1958121) (lf 1958121)) (lf 109964249595950)) (node (node (lf 6509764625) (lf 1144037459110920232) (lf 6509764625) (lf 6509764625)) (node (lf 1712209) (lf 1153035862406725644) (lf 1712209) (lf 1712209)) (lf 114852675792889672121417788) (lf 86864103194640)) (node (node (lf 1089973376418857106) (lf 113258019799086) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510288921) (lf 9445795896623801139220) (lf 6510288921) (lf 6510288921)) (lf 3359035) (lf 1144026463994478608))) (node (node (node (lf 83572078723204) (lf 7822347312344609701912) (lf 83572078723204) (lf 83572078723204)) (node (lf 69823216705591) (lf 1153044111562899498) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638241445) (lf 8707908131370195288106) (lf 15638241445) (lf 15638241445)) (lf 107214866432016)) (node (node (lf 10268893319) (lf 7822347315643144585246) (lf 10268893319) (lf 10268893319)) (node (lf 119310502109321) (lf 801722100888010764) (lf 119310502109321) (lf 119310502109321)) (lf 68727597867093) (lf 107214598537270)) (node (node (lf 125355399856260) (lf 927841584031383596) (lf 125355399856260) (lf 125355399856260)) (node (lf 15101206735) (lf 7010591488410552565774) (lf 15101206735) (lf 15101206735)) (lf 2105473) (lf 116553870016528)) (node (node (lf 7852204069) (lf 918834387595395126) (lf 7852204069) (lf 7852204069)) (node (lf 1810635) (lf 6936777502612443775012) (lf 1810635) (lf 1810635)) (lf 3457357) (lf 711652306692849688)))) (node (node (node (node (lf 1597573) (lf 83565971079192) (lf 1597573) (lf 1597573)) (node (lf 7010591510958326464662) (lf 7600977402648716738632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810645) (lf 9002857874867945439268) (lf 1810645) (lf 1810645)) (lf 3408225)) (node (node (lf 9887797121270329483268) (lf 86864505962526) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1564861) (lf 846751500762972168) (lf 1564861) (lf 1564861)) (node (lf 128108541542600) (lf 7010609525898806263864) (lf 128108541542600) (lf 128108541542600)) (lf 107212987269150)) (node (node (lf 1269787) (lf 8321859624) (lf 1269787) (lf 1269787)) (node (lf 59928820162573) (lf 846770192460890124) (lf 59928820162573) (lf 59928820162573)) (lf 70926621139049) (lf 1008919579315667022)) (node (node (lf 128655344099490) (lf 112158239719468) (lf 128655344099490) (lf 128655344099490)) (node (lf 9003002018649834406036) (lf 6789140490831622602772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3490073) (lf 116553870065680))) (node (node (node (lf 4630618117) (lf 83570937151512) (lf 4630618117) (lf 4630618117)) (node (lf 34638710399027) (lf 112158508515404) (lf 34638710399027) (lf 34638710399027)) (node (lf 1153045214564942032) (lf 6936741474914936373286) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375481)) (node (node (lf 44531361898509) (lf 1008893184392413214) (lf 44531361898509) (lf 44531361898509)) (node (lf 97926681079912863791333380) (lf 6936741458422261956616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1957999) (lf 9002866895261339729980) (lf 1957999) (lf 1957999)) (lf 10939727912)) (node (node (lf 120958896783508) (lf 102262903357480) (lf 120958896783508) (lf 120958896783508)) (node (lf 44535523106831) (lf 855787287454646284) (lf 44535523106831) (lf 44535523106831)) (lf 17114816747) (lf 83565568262160)) (node (node (lf 61026049810447) (lf 837769590141796398) (lf 61026049810447) (lf 61026049810447)) (node (lf 2023647) (lf 6936804515414115024916) (lf 2023647) (lf 2023647)) (lf 3227943) (lf 102262903357456))) (node (node (node (lf 10134610055) (lf 7600959361861928157208) (lf 10134610055) (lf 10134610055)) (node (lf 9224227824150620029082) (lf 140752454680588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1597603) (lf 9445534699940041080874) (lf 1597603) (lf 1597603)) (lf 3441023)) (node (node (lf 10268876933) (lf 7600959365160463040542) (lf 10268876933) (lf 10268876933)) (node (lf 15503843527) (lf 9002947931467330224136) (lf 15503843527) (lf 15503843527)) (node (lf 2105581) (lf 9445777905315035807806) (lf 2105581) (lf 2105581)) (lf 123158389325870)) (node (node (lf 352291) (lf 100059182383148) (lf 352291) (lf 352291)) (node (lf 53331750412361) (lf 1071986461069115404) (lf 53331750412361) (lf 53331750412361)) (lf 70927023792239) (lf 837756396002066448)) (node (node (lf 3825623061) (lf 123153356161070) (lf 3825623061) (lf 3825623061)) (node (lf 15101272277) (lf 6936723459416915230756) (lf 15101272277) (lf 15101272277)) (lf 3547567) (lf 113258019799056))) (node (node (node (lf 109961364447364) (lf 954846691940007960) (lf 109961364447364) (lf 109961364447364)) (node (lf 34638307647519) (lf 1098994319501459506) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443547845) (lf 6936804531906789441586) (lf 16443547845) (lf 16443547845)) (lf 123158389325840)) (node (node (lf 10671546503) (lf 954849990474891294) (lf 10671546503) (lf 10671546503)) (node (lf 7969930299079227113608) (lf 747687700647411724) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 134706416615636) (lf 1008913531397734458)) (node (node (lf 100066766635142) (lf 100063880069164) (lf 100066766635142) (lf 100066766635142)) (node (lf 15101206729) (lf 9002839848374808018958) (lf 15101206729) (lf 15101206729)) (lf 70926889590881) (lf 139646432772112)) (node (node (lf 7852236821) (lf 1008906380142968886) (lf 7852236821) (lf 7852236821)) (node (lf 1728667) (lf 8707664933691781955620) (lf 1728667) (lf 1728667)) (lf 3440975) (lf 6862900447727854010392)))) (node (node (node (node (lf 1597575) (lf 918817891967926296) (lf 1597575) (lf 1597575)) (node (lf 1515577) (lf 9371900862525073948744) (lf 1515577) (lf 1515577)) (node (lf 1040479) (lf 9445588739837034741796) (lf 1040479) (lf 1040479)) (lf 3309923)) (node (node (lf 43433863553039) (lf 918821190502809630) (lf 43433863553039) (lf 43433863553039)) (node (lf 2105535) (lf 7674485120582419595272) (lf 2105535) (lf 2105535)) (node (lf 15906726059) (lf 9002857885863061717048) (lf 15906726059) (lf 15906726059)) (lf 878304192522305566)) (node (node (lf 1269907) (lf 109955994992680) (lf 1269907) (lf 1269907)) (node (lf 100344827939109294114947084) (lf 1062942977795899404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 70926621024313) (lf 1008922877850550356)) (node (node (lf 24741897609229) (lf 113258019799084) (lf 24741897609229) (lf 24741897609229)) (node (lf 974931) (lf 9002749779680795328532) (lf 974931) (lf 974931)) (lf 3408159) (lf 139646432821264))) (node (node (node (lf 11074084997) (lf 7379517368183718068248) (lf 11074084997) (lf 11074084997)) (node (lf 94902964506261946789871642) (lf 113258020143182) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 6936804525309719674918) (lf 1925349) (lf 1925349)) (lf 3506553)) (node (node (lf 1140957193) (lf 7379517371482252951582) (lf 1140957193) (lf 1140957193)) (node (lf 125908377215173) (lf 9445561702846107680776) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114718443) (lf 8560226102284798001212) (lf 17114718443) (lf 17114718443)) (lf 107214597963820)) (node (node (lf 86441664369572064459407374) (lf 1008918473160097832) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100949364644900102929465358) (lf 1071960072789655564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1144052310303654074) (lf 900803493189845008)) (node (node (lf 61027123585039) (lf 1144014369366392878) (lf 61027123585039) (lf 61027123585039)) (node (lf 9076798002143725928598) (lf 9445561709443177447444) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3424565) (lf 109959216431120))) (node (node (node (lf 13356032135) (lf 900803496679899160) (lf 13356032135) (lf 13356032135)) (node (lf 4094124077) (lf 950360687451242532) (lf 4094124077) (lf 4094124077)) (node (lf 7047258181) (lf 7010609518202224869418) (lf 7047258181) (lf 7047258181)) (lf 107212584452112)) (node (node (lf 954846693886673028) (lf 900806795214782494) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 44535120437257) (lf 9445831918823750402056) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105553) (lf 9445795929609149972560) (lf 2105553) (lf 2105553)) (lf 139651063988270)) (node (node (lf 1466531) (lf 113254932529196) (lf 1466531) (lf 1466531)) (node (lf 44535388905489) (lf 6272631653468280750094) (lf 44535388905489) (lf 44535388905489)) (lf 115457138711704186097745982) (lf 86869471903760)) (node (node (lf 7852236851) (lf 139646433427502) (lf 7852236851) (lf 7852236851)) (node (lf 15101272217) (lf 6936741473815424745508) (lf 15101272217) (lf 15101272217)) (lf 3293509) (lf 116556554731536))) (node (node (node (lf 2885787659) (lf 1008889887736987672) (lf 2885787659) (lf 2885787659)) (node (lf 12819325111) (lf 1098994319904112696) (lf 12819325111) (lf 12819325111)) (node (lf 7449944167) (lf 9002839868166017318962) (lf 7449944167) (lf 7449944167)) (lf 878288798956634136)) (node (node (lf 1677893641) (lf 1008893186271871006) (lf 1677893641) (lf 1677893641)) (node (lf 1663051) (lf 846766893925957644) (lf 1663051) (lf 1663051)) (lf 134706416615636) (lf 918844280247222307)) (node (node (lf 31338833174565) (lf 927843783054671916) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 8560136005003482988558) (lf 1728707) (lf 1728707)) (lf 2105569) (lf 109955994976272)) (node (node (lf 1499191) (lf 7822338323837052616762) (lf 1499191) (lf 1499191)) (node (lf 9224371956932425629850) (lf 6936804524210208047140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424597) (lf 7822131139562495524888)))) (node (node (node (node (lf 1335443) (lf 83570937135128) (lf 1335443) (lf 1335443)) (node (lf 66524279136297) (lf 1144024264971616328) (lf 66524279136297) (lf 66524279136297)) (node (lf 2089183) (lf 9003056033251550101540) (lf 2089183) (lf 2089183)) (lf 3342697)) (node (node (lf 113810124955783) (lf 86869472018462) (lf 113810124955783) (lf 113810124955783)) (node (lf 2105529) (lf 6567779555349635563528) (lf 2105529) (lf 2105529)) (node (lf 1941613) (lf 9002947957855609290808) (lf 1941613) (lf 1941613)) (lf 954870333990141982)) (node (node (lf 10671579275) (lf 8053440552) (lf 10671579275) (lf 10671579275)) (node (lf 8707854109071898132676) (lf 1062947375842476044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 113643749955258445950812216) (lf 123158389522528)) (node (node (lf 59926403964941) (lf 116556554731564) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038938879508502) (lf 6936741465019331723284) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3244321) (lf 1008906378532012048))) (node (node (node (lf 13221798021) (lf 819738703118647320) (lf 13221798021) (lf 13221798021)) (node (lf 103916399648939) (lf 116556555026516) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 8707709970787567370278) (lf 1925351) (lf 1925351)) (lf 3391869)) (node (node (lf 1812127763) (lf 819742001921966110) (lf 1812127763) (lf 1812127763)) (node (lf 7822338331541218279556) (lf 8781496930589865377800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114718415) (lf 8781695117560772362300) (lf 17114718415) (lf 17114718415)) (lf 13087211564)) (node (node (lf 999903581552427150) (lf 113257751363624) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8781650092566125297862) (lf 1062957271447273484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68727329366077) (lf 1008889885857349648)) (node (node (lf 133603213631667) (lf 102262634922030) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901717) (lf 9002866873271107174420) (lf 8120901717) (lf 8120901717)) (lf 3408183) (lf 954875276826345488))) (node (node (node (lf 40134926016521) (lf 8265060162915189489688) (lf 40134926016521) (lf 40134926016521)) (node (lf 1548475) (lf 1062972118612672548) (lf 1548475) (lf 1548475)) (node (lf 7852564549) (lf 8781496949281563050026) (lf 7852564549) (lf 7852564549)) (lf 13086588944)) (node (node (lf 3691175955) (lf 8265060166213724373022) (lf 3691175955) (lf 3691175955)) (node (lf 99135164195684672269221896) (lf 846754799297871884) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577880243) (lf 1008906383028650038)) (node (node (lf 88255274378863047984037892) (lf 8321876012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 123709085573325) (lf 6936723447322287325198) (lf 123709085573325) (lf 123709085573325)) (lf 9445881521099733975230) (lf 3087335440)) (node (node (lf 4094107685) (lf 9371783759039157452854) (lf 4094107685) (lf 4094107685)) (node (lf 680011) (lf 8781415881189735350308) (lf 680011) (lf 680011)) (lf 3424585) (lf 1144037459110920208))) (node (node (node (lf 11476885643) (lf 1143997876692549656) (lf 11476885643) (lf 11476885643)) (node (lf 17114325175) (lf 1153024867290472508) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 9002857882564526833714) (lf 16040911015) (lf 16040911015)) (lf 878304192119652376)) (node (node (lf 101715094446217) (lf 1144001175227432990) (lf 101715094446217) (lf 101715094446217)) (node (lf 13758980235) (lf 1062939679260966924) (lf 13758980235) (lf 13758980235)) (lf 8121147447) (lf 1008916280780783688)) (node (node (lf 57727112241161) (lf 102262903357484) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135043605) (lf 8560145012202737745934) (lf 64327135043605) (lf 64327135043605)) (lf 3293449) (lf 123151745122320)) (node (node (lf 93696104730989123407855654) (lf 8265096210403906191418) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402717) (lf 8707691955289546227748) (lf 8389402717) (lf 8389402717)) (lf 3359063) (lf 9371657641756916432920))))) (node (node (node (node (node (lf 1138821) (lf 1008889885857480728) (lf 1138821) (lf 1138821)) (node (lf 105015777091751) (lf 102262903865402) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 8560136017098110894116) (lf 15101305037) (lf 15101305037)) (lf 3391835)) (node (node (lf 9887797105876965343236) (lf 1008893184392364062) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 140200551833759) (lf 1153055653616320595) (lf 140200551833759) (lf 140200551833759)) (node (lf 13282196222757368004680) (lf 9003074055346641010738) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 107212585271320)) (node (node (lf 972878684850667668) (lf 116553870049320) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 59928551710733) (lf 846767993437601804) (lf 59928551710733) (lf 59928551710733)) (lf 17114783927) (lf 112163273277516)) (node (node (lf 32438747504683) (lf 1144024264971190316) (lf 32438747504683) (lf 32438747504683)) (node (lf 134704470204565) (lf 9445831922122285285390) (lf 134704470204565) (lf 134704470204565)) (lf 3326223) (lf 102258474074128))) (node (node (node (lf 2483101701) (lf 900803493190025240) (lf 2483101701) (lf 2483101701)) (node (lf 12416639129) (lf 9371900864724097204300) (lf 12416639129) (lf 12416639129)) (node (lf 9445746397716005191888) (lf 9003083054849314373668) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3342703)) (node (node (lf 113260302033030) (lf 900806791724908574) (lf 113260302033030) (lf 113260302033030)) (node (lf 1663171) (lf 9445471630853560107016) (lf 1663171) (lf 1663171)) (node (lf 15906726093) (lf 9445831945212029468728) (lf 15906726093) (lf 15906726093)) (lf 1144021518340046878)) (node (node (lf 14765211796) (lf 1144014369366392872) (lf 14765211796) (lf 14765211796)) (node (lf 1062970472298815684) (lf 1062950674377408524) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 8389615675) (lf 139651063988344)) (node (node (lf 34637770743847) (lf 8322482220) (lf 34637770743847) (lf 34637770743847)) (node (lf 1777815) (lf 8707664924895688933396) (lf 1777815) (lf 1777815)) (lf 3326245) (lf 954865381221548048))) (node (node (node (lf 10134560903) (lf 7822257240352062128152) (lf 10134560903) (lf 10134560903)) (node (lf 138001528610987) (lf 122606552645644) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925283) (lf 7010564482205951082538) (lf 1925283) (lf 1925283)) (lf 3359103)) (node (node (lf 5704458261) (lf 8264979101420431556638) (lf 5704458261) (lf 5704458261)) (node (lf 5302198343) (lf 8707745983091911983112) (lf 5302198343) (lf 5302198343)) (node (lf 2105583) (lf 9445795918614033694780) (lf 2105583) (lf 2105583)) (lf 112163272884270)) (node (node (lf 158331687862288) (lf 8322482216) (lf 158331687862288) (lf 158331687862288)) (node (lf 44535523156041) (lf 1062977062656868364) (lf 44535523156041) (lf 44535523156041)) (lf 114852565098911132447113276) (lf 86864371630096)) (node (node (lf 8929061901273685835922) (lf 1008922871206674478) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901705) (lf 9445831925420820168724) (lf 8120901705) (lf 8120901705)) (lf 3391803) (lf 954876376337989648))) (node (node (node (lf 900803497552822404) (lf 8265069170114444247064) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34638576082975) (lf 950360688390766642) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443613413) (lf 9003074050948594499626) (lf 16443613413) (lf 16443613413)) (lf 109964249595920)) (node (node (lf 12282175639) (lf 8265069173412979130398) (lf 12282175639) (lf 12282175639)) (node (lf 128106595131529) (lf 828743699054886924) (lf 128106595131529) (lf 128106595131529)) (lf 8389599349) (lf 1144021519950659638)) (node (node (lf 30239724216359) (lf 954863182198259756) (lf 30239724216359) (lf 30239724216359)) (node (lf 123709085556937) (lf 7231952417295469838350) (lf 123709085556937) (lf 123709085556937)) (lf 70927023841401) (lf 123151745089552)) (node (node (lf 7852204053) (lf 9371864823832450269238) (lf 7852204053) (lf 7852204053)) (node (lf 2056413) (lf 7010564478907416199204) (lf 2056413) (lf 2056413)) (lf 3490125) (lf 711652306961285144)))) (node (node (node (node (lf 1138823) (lf 819738698689380376) (lf 1138823) (lf 1138823)) (node (lf 9076653869361651925158) (lf 7822338331533634011208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810637) (lf 9445579732637779984420) (lf 1810637) (lf 1810637)) (lf 3440993)) (node (node (lf 1171471) (lf 819741997224263710) (lf 1171471) (lf 1171471)) (node (lf 17248542909) (lf 936823494652559368) (lf 17248542909) (lf 17248542909)) (node (lf 7449976939) (lf 8560136028093227171896) (lf 7449976939) (lf 7449976939)) (lf 107212987285534)) (node (node (lf 3959676955) (lf 139646432804904) (lf 3959676955) (lf 3959676955)) (node (lf 59928551661581) (lf 855777391849848844) (lf 59928551661581) (lf 59928551661581)) (lf 70926621122665) (lf 113262784872526)) (node (node (lf 128654337392778) (lf 112158508154924) (lf 128654337392778) (lf 128654337392778)) (node (lf 9003002017000365523092) (lf 6936714443421567451156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522841) (lf 123151745138704))) (node (node (node (lf 4630683653) (lf 83571205586968) (lf 4630683653) (lf 4630683653)) (node (lf 34638710399019) (lf 1144026463994871884) (lf 34638710399019) (lf 34638710399019)) (node (lf 1153045214564909264) (lf 6936777503711955402790) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3408249)) (node (node (lf 1140973577) (lf 86869740470302) (lf 1140973577) (lf 1140973577)) (node (lf 97926681115943859833552900) (lf 7674611221371986198536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 69826438094895) (lf 9445588753031174275132) (lf 69826438094895) (lf 69826438094895)) (lf 13087211560)) (node (node (lf 14765490324) (lf 1144016568389681192) (lf 14765490324) (lf 14765490324)) (node (lf 61028331806735) (lf 936852081955274764) (lf 61028331806735) (lf 61028331806735)) (lf 17114816699) (lf 83565836697616)) (node (node (lf 34637770711055) (lf 1008906378532012078) (lf 34637770711055) (lf 34637770711055)) (node (lf 2023623) (lf 7674674278363839266836) (lf 2023623) (lf 2023623)) (lf 3162411) (lf 1144016568389681168))) (node (node (node (lf 11208351879) (lf 7822320290746845429784) (lf 11208351879) (lf 11208351879)) (node (lf 9224227824150619963546) (lf 1098956382189281294) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8929278100447367282850) (lf 6936804527508742930474) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473791)) (node (node (lf 14295441557) (lf 7822320294045380313118) (lf 14295441557) (lf 14295441557)) (node (lf 1646665) (lf 9445777875628221857800) (lf 1646665) (lf 1646665)) (node (lf 1941713) (lf 9445831948510564352062) (lf 1941713) (lf 1941713)) (lf 10939727918)) (node (node (lf 1351843) (lf 102258474074156) (lf 1351843) (lf 1351843)) (node (lf 44535523123217) (lf 1099008059235991564) (lf 44535523123217) (lf 44535523123217)) (lf 70927023726655) (lf 918821190502694928)) (node (node (lf 7852204083) (lf 123153624596526) (lf 7852204083) (lf 7852204083)) (node (lf 14564368585) (lf 8707610890496253411364) (lf 14564368585) (lf 14564368585)) (lf 3178821) (lf 1144027563506122768))) (node (node (node (lf 1138699) (lf 954846692208443416) (lf 1138699) (lf 1138699)) (node (lf 69823216672815) (lf 1099000916571226162) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443547813) (lf 7010591508201761865778) (lf 16443547813) (lf 16443547813)) (lf 13087211536)) (node (node (lf 12282224791) (lf 954849990743326750) (lf 12282224791) (lf 12282224791)) (node (lf 8560226109437932765320) (lf 765702099425329164) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443654372) (lf 102265521111098)) (node (node (lf 126456052375714) (lf 1144014369366392876) (lf 126456052375714) (lf 126456052375714)) (node (lf 1008921229322191048) (lf 9445561706144642564110) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17249067233) (lf 3087368208)) (node (node (lf 7852040213) (lf 1008906380411404342) (lf 7852040213) (lf 7852040213)) (node (lf 2056395) (lf 8781451909986754379812) (lf 2056395) (lf 2056395)) (lf 3457359) (lf 7379409281792660979736)))) (node (node (node (node (lf 1204363) (lf 927825091356885016) (lf 1204363) (lf 1204363)) (node (lf 3825655849) (lf 1008916275747618888) (lf 3825655849) (lf 3825655849)) (node (lf 778271) (lf 8707800041680603316260) (lf 778271) (lf 778271)) (lf 3211625)) (node (node (lf 43433863667727) (lf 927828389891768350) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548473) (lf 8559928836122088685576) (lf 1548473) (lf 1548473)) (node (lf 16040943787) (lf 9445579743632896262200) (lf 16040943787) (lf 16040943787)) (lf 900827138461597726)) (node (node (lf 1269899) (lf 112155286683688) (lf 1269899) (lf 1269899)) (node (lf 100344827939109294114897932) (lf 1071950177184858124) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 66527500640313) (lf 116561319755860)) (node (node (lf 59926403964965) (lf 1144027563506122796) (lf 59926403964965) (lf 59926403964965)) (node (lf 974919) (lf 9445471637450629873684) (lf 974919) (lf 974919)) (lf 3440927) (lf 837769590141796368))) (node (node (node (lf 13221568645) (lf 7527091320773662916632) (lf 13221568645) (lf 13221568645)) (node (lf 94905178124558541550665770) (lf 1008922872817385556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990885) (lf 7010609516003201613862) (lf 1990885) (lf 1990885)) (lf 3187075)) (node (node (lf 44531361882121) (lf 7600878300367170224158) (lf 44531361882121) (lf 44531361882121)) (node (lf 117111478853765) (lf 7674692286165279014920) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943823) (lf 8707800054874742849596) (lf 16040943823) (lf 16040943823)) (lf 123156241842220)) (node (node (lf 999886538786652302) (lf 112158239719464) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 100949364644900102929432590) (lf 1153024867290284044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 70926889558125) (lf 918817891967762448)) (node (node (lf 11142328850567594819598) (lf 900822184887795758) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1777753) (lf 7010609506107596963860) (lf 1777753) (lf 1777753)) (lf 3506485) (lf 109959484866576))) (node (node (node (lf 1122313) (lf 9371846792941266337816) (lf 1122313) (lf 1122313)) (node (lf 8389107771) (lf 1004403882979688484) (lf 8389107771) (lf 8389107771)) (node (lf 7047258149) (lf 7674692304856976687146) (lf 7047258149) (lf 7047258149)) (lf 107212987154448)) (node (node (lf 1237015) (lf 9371846796239801221150) (lf 1237015) (lf 1237015)) (node (lf 57729259970569) (lf 738668406630367244) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577896691) (lf 9445795942803289505896) (lf 16577896691) (lf 16577896691)) (lf 837769597188259894)) (node (node (lf 1351717) (lf 116553870065708) (lf 1351717) (lf 1351717)) (node (lf 53331750395921) (lf 6567779558648170446862) (lf 53331750395921) (lf 53331750395921)) (lf 115457138711701987074490430) (lf 86869740339216)) (node (node (lf 3422855189) (lf 139646433460270) (lf 3422855189) (lf 3422855189)) (node (lf 14564270233) (lf 7010528450110397169700) (lf 14564270233) (lf 14564270233)) (lf 3342661) (lf 1144030862041055248))) (node (node (node (lf 2885804043) (lf 9371954879332323426328) (lf 2885804043) (lf 2885804043)) (node (lf 12819325087) (lf 1098979471933562936) (lf 12819325087) (lf 12819325087)) (node (lf 7047274535) (lf 9445561725935851864114) (lf 7047274535) (lf 7047274535)) (lf 89620398571544)) (node (node (lf 3825410069) (lf 9371954882630858309662) (lf 3825410069) (lf 3825410069)) (node (lf 5302231115) (lf 855774093314916364) (lf 5302231115) (lf 5302231115)) (lf 16443539668) (lf 918844288233209928)) (node (node (lf 22542605918217) (lf 954865381221548076) (lf 22542605918217) (lf 22542605918217)) (node (lf 1990867) (lf 8707709957593427836942) (lf 1990867) (lf 1990867)) (lf 3227907) (lf 112155286667280)) (node (node (lf 34638441930803) (lf 8265060181606887161914) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810525) (lf 7010591500505180471332) (lf 1810525) (lf 1810525)) (lf 3473749) (lf 8264852997332330070040)))) (node (node (node (node (lf 1597587) (lf 83571205570584) (lf 1597587) (lf 1597587)) (node (lf 66524279136281) (lf 7822347340931912024140) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826975) (lf 9445777891021384646692) (lf 1826975) (lf 1826975)) (lf 3178861)) (node (node (lf 86871016292486) (lf 86869740453918) (lf 86871016292486) (lf 86871016292486)) (node (lf 140750240579768) (lf 6789140484234552836104) (lf 140750240579768) (lf 140750240579768)) (node (lf 68726792233005) (lf 9003056044246666379320) (lf 68726792233005) (lf 68726792233005)) (lf 1008913529518686238)) (node (node (lf 12550660251) (lf 8321876008) (lf 12550660251) (lf 12550660251)) (node (lf 990906280989769924) (lf 1098976173398310924) (lf 990906280989769924) (lf 990906280989769924)) (lf 113643749955258445145505848) (lf 123156242071648)) (node (node (lf 33538124849165) (lf 1144030862041055276) (lf 33538124849165) (lf 33538124849165)) (node (lf 1777875) (lf 9002776801278559600660) (lf 1777875) (lf 1777875)) (lf 3178789) (lf 100063611633680))) (node (node (node (lf 1006706695) (lf 819738703387082776) (lf 1006706695) (lf 1006706695)) (node (lf 138001394393259) (lf 1144030862041382996) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 8781496947082539794470) (lf 1990887) (lf 1990887)) (lf 3416479)) (node (node (lf 10403094675) (lf 9371765731446508404766) (lf 10403094675) (lf 10403094675)) (node (lf 8412634141899923931268) (lf 9002857859474782650376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144045712696983758) (lf 9003056046445689634876) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 10939760684)) (node (node (lf 2080579601) (lf 116556286296104) (lf 2080579601) (lf 2080579601)) (node (lf 8191291231262545068174) (lf 1098986069003108364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 114852675792889672658419804) (lf 83570936971280)) (node (node (lf 837769598262853778) (lf 102262903357486) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973385241) (lf 9002893894868871446548) (lf 5973385241) (lf 5973385241)) (lf 3424567) (lf 1008918473160097808))) (node (node (node (lf 40134926082057) (lf 918817894920978456) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564735) (lf 1098994318561935396) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 9445579735936314867754) (lf 6778560549) (lf 6778560549)) (lf 13086605328)) (node (node (lf 3691241495) (lf 918821193455861790) (lf 3691241495) (lf 3691241495)) (node (lf 99135754527527676485877768) (lf 1062927584632881164) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846315699) (lf 1008913531129298998)) (node (node (lf 11074289796) (lf 837769590141796396) (lf 11074289796) (lf 11074289796)) (node (lf 14027448525) (lf 7010510423617259749390) (lf 14027448525) (lf 14027448525)) (lf 9445881521099197104318) (lf 109955994943504)) (node (node (lf 4094107669) (lf 8265042165009354391606) (lf 4094107669) (lf 4094107669)) (node (lf 1007691) (lf 9002776810074652622884) (lf 1007691) (lf 1007691)) (lf 3457353) (lf 8322482192))) (node (node (node (lf 13624500363) (lf 86864371712030) (lf 13624500363) (lf 13624500363)) (node (lf 17114325151) (lf 1153037515701092412) (lf 17114325151) (lf 17114325151)) (node (lf 16577781927) (lf 9445579740334361378866) (lf 16577781927) (lf 16577781927)) (lf 927848735823216664)) (node (node (lf 119307280490633) (lf 3087368232) (lf 119307280490633) (lf 119307280490633)) (node (lf 15772278987) (lf 1071946878649925644) (lf 15772278987) (lf 15772278987)) (lf 8523800631) (lf 109964249989192)) (node (node (lf 31338833158153) (lf 1144016568389681196) (lf 31338833158153) (lf 31338833158153)) (node (lf 102762974726248130400632900) (lf 9002866869972572291086) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178765) (lf 8053424144)) (node (node (lf 93696104730989123407855638) (lf 9371900854828492554298) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820749) (lf 9002839860469435924516) (lf 6241820749) (lf 6241820749)) (lf 3424599) (lf 83565836828696))))) (node (node (node (node (node (lf 1204357) (lf 83570937102360) (lf 1204357) (lf 1204357)) (node (lf 101717107859607) (lf 1144016568390189114) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843421) (lf 8707709969688055742500) (lf 1843421) (lf 1843421)) (lf 3318163)) (node (node (lf 81000834017446539126980612) (lf 86869471985694) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1144019321196298398) (lf 738665108095467528) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13282196222757368004648) (lf 9445795913116475555890) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 1144021517937393688)) (node (node (lf 972878684850667656) (lf 123151745122344) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 59928820162629) (lf 801734195516096524) (lf 59928820162629) (lf 59928820162629)) (lf 16577781943) (lf 1144026468625399884)) (node (node (lf 90068884478223274941366282) (lf 927853678659469356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834406084) (lf 6272631656766815633428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3375385) (lf 112155286683664))) (node (node (node (lf 4630585349) (lf 918817891967942680) (lf 4630585349) (lf 4630585349)) (node (lf 12416630936) (lf 1008918474770874444) (lf 12416630936) (lf 12416630936)) (node (lf 1013431976714764496) (lf 9445831934216913190948) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3482023)) (node (node (lf 9346855575561) (lf 918821190502826014) (lf 9346855575561) (lf 9346855575561)) (node (lf 1613893) (lf 6936723444023752441864) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 8707718990081450033212) (lf 15906676941) (lf 15906676941)) (lf 113262784528424)) (node (node (lf 120958896783508) (lf 1008908577555300392) (lf 120958896783508) (lf 120958896783508)) (node (lf 1695823) (lf 1098979471933243404) (lf 1695823) (lf 1695823)) (lf 8523833403) (lf 139651063988348)) (node (node (lf 61026049810471) (lf 139646433427500) (lf 61026049810471) (lf 61026049810471)) (node (lf 2023635) (lf 9002812830075578630164) (lf 2023635) (lf 2023635)) (lf 3162407) (lf 1008908577555300368))) (node (node (node (lf 11208302727) (lf 8264979098121896673304) (lf 11208302727) (lf 11208302727)) (node (lf 7010609527555859234970) (lf 122608163454988) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 8707664936990316838954) (lf 1990851) (lf 1990851)) (lf 3383707)) (node (node (lf 10268876947) (lf 837756400431480862) (lf 10268876947) (lf 10268876947)) (node (lf 13893181639) (lf 9002893888271801679880) (lf 13893181639) (lf 13893181639)) (node (lf 1958097) (lf 9445804925813288452156) (lf 1958097) (lf 1958097)) (lf 113262784528430)) (node (node (lf 303139) (lf 139646433427496) (lf 303139) (lf 303139)) (node (lf 53331750412365) (lf 1099005860212703244) (lf 53331750412365) (lf 53331750412365)) (lf 114852675792886373586534460) (lf 86864505847824)) (node (node (lf 4094107699) (lf 116556286296110) (lf 4094107699) (lf 4094107699)) (node (lf 5973286937) (lf 6567788577942053109796) (lf 5973286937) (lf 5973286937)) (lf 3522875) (lf 1008919572671741968))) (node (node (node (lf 109960357789828) (lf 927825094444171288) (lf 109960357789828) (lf 109960357789828)) (node (lf 69823216705583) (lf 1004403883919212594) (lf 69823216705583) (lf 69823216705583)) (node (lf 15906676933) (lf 9445795908718429044778) (lf 15906676933) (lf 15906676933)) (lf 112163272884240)) (node (node (lf 10671546515) (lf 927828392979054622) (lf 10671546515) (lf 10671546515)) (node (lf 128107132035209) (lf 1098959680723648524) (lf 128107132035209) (lf 128107132035209)) (lf 8121131093) (lf 927848738104918074)) (node (node (lf 88859811084653856798556166) (lf 1008906378532012076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027432137) (lf 7674674275065304383502) (lf 14027432137) (lf 14027432137)) (lf 70927023841377) (lf 8053391376)) (node (node (lf 4093943829) (lf 8265069186607118663734) (lf 4093943829) (lf 4093943829)) (node (lf 1810587) (lf 7674647265562168016932) (lf 1810587) (lf 1810587)) (lf 3359055) (lf 711652307095502872)))) (node (node (node (node (lf 1204359) (lf 837753097467297816) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925142) (lf 9371873840927309676616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 8707718976887310499876) (lf 794719) (lf 794719)) (lf 3490145)) (node (node (lf 25840603766799) (lf 837756396002181150) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564857) (lf 6936615357632695353352) (lf 1564857) (lf 1564857)) (node (lf 7315742763) (lf 8707709980683172020280) (lf 7315742763) (lf 7315742763)) (lf 819744752982736926)) (node (node (lf 10404224882845061103626) (lf 100059182383144) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 100344827939109294114947140) (lf 936842186350477324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 70926621122617) (lf 113262784905294)) (node (node (lf 1053944578863022218) (lf 1144026463994478636) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 729159) (lf 7674584206371291693076) (lf 729159) (lf 729159)) (lf 3293467) (lf 8053440528))) (node (node (node (lf 4630814725) (lf 1143997876691910680) (lf 4630814725) (lf 4630814725)) (node (lf 33539064487979) (lf 8265096221399022469198) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 7010564480006927826982) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424633)) (node (node (lf 44531361898505) (lf 1144001175226794014) (lf 44531361898505) (lf 44531361898505)) (node (lf 117111747322053) (lf 9445498652451324379144) (lf 117111747322053) (lf 117111747322053)) (node (lf 13503584176538450182222) (lf 9002893916859104002108) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 10939760680)) (node (node (lf 1302559) (lf 954873077803057192) (lf 1302559) (lf 1302559)) (node (lf 100949364644900102929465414) (lf 1044938474622779404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16846315707) (lf 819738698689216528)) (node (node (lf 61027123585063) (lf 100063611633710) (lf 61027123585063) (lf 61027123585063)) (node (lf 1630359) (lf 8707691946493453205524) (lf 1630359) (lf 1630359)) (lf 3457327) (lf 918844280247222288))) (node (node (node (lf 13355835527) (lf 8265042148516679974936) (lf 13355835527) (lf 13355835527)) (node (lf 9224218816401005428890) (lf 950357388916310052) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 8707691958588081111082) (lf 1876069) (lf 1876069)) (lf 3506559)) (node (node (lf 117108257235077) (lf 8265042151815214858270) (lf 117108257235077) (lf 117108257235077)) (node (lf 57729259986953) (lf 9003074032256896827400) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105577) (lf 9445669822222513602628) (lf 2105577) (lf 2105577)) (lf 13087211566)) (node (node (lf 1368227) (lf 109955994992684) (lf 1368227) (lf 1368227)) (node (lf 53331750412305) (lf 1153051255569743884) (lf 53331750412305) (lf 53331750412305)) (lf 115457138711704186634747998) (lf 954849988058529808)) (node (node (lf 4094058533) (lf 1144037459110920238) (lf 4094058533) (lf 4094058533)) (node (lf 14564368537) (lf 6567806592340562624548) (lf 14564368537) (lf 14564368537)) (lf 3195205) (lf 1008922871206674448))) (node (node (node (lf 1006739467) (lf 9371900836136794882072) (lf 1006739467) (lf 1006739467)) (node (lf 69823216672799) (lf 1004407182856798264) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369543845) (lf 8560118010396182773810) (lf 15369543845) (lf 15369543845)) (lf 13087244304)) (node (node (lf 12282159239) (lf 9371900839435329765406) (lf 12282159239) (lf 12282159239)) (node (lf 8560262142083443769480) (lf 801730896981164044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16443654356) (lf 107214866939962)) (node (node (lf 126455045701766) (lf 900822184887795756) (lf 126455045701766) (lf 126455045701766)) (node (lf 696403) (lf 7010609502809062080526) (lf 696403) (lf 696403)) (lf 2105599) (lf 100059182366736)) (node (node (lf 11363716799950966112276) (lf 9371954895824997842998) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1663131) (lf 9002812838871671652388) (lf 1663131) (lf 1663131)) (lf 3375445) (lf 7526983234382605828120)))) (node (node (node (node (lf 1335435) (lf 954846689523761176) (lf 1335435) (lf 1335435)) (node (lf 3825655833) (lf 1008916276016054344) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 9002947946860493013028) (lf 1843423) (lf 1843423)) (lf 3228009)) (node (node (lf 81605370723237347941498886) (lf 954849988058644510) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 17248526521) (lf 6272559592575707807752) (lf 17248526521) (lf 17248526521)) (node (lf 16846250155) (lf 9002866893062316474424) (lf 16846250155) (lf 16846250155)) (lf 918841536971112478)) (node (node (lf 1532059) (lf 113254932529192) (lf 1532059) (lf 1532059)) (node (lf 114912724082885) (lf 1153014971685486604) (lf 114912724082885) (lf 114912724082885)) (lf 113643749955258445950943320) (lf 116561319788628)) (node (node (lf 33538124898317) (lf 1008922871206674476) (lf 33538124898317) (lf 33538124898317)) (node (lf 581655) (lf 6567806583544469602324) (lf 581655) (lf 581655)) (lf 3473695) (lf 927841584031383568))) (node (node (node (lf 11074183301) (lf 7822239225953552613400) (lf 11074183301) (lf 11074183301)) (node (lf 94905178124558541550665754) (lf 1008922873085821012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 7674692302657953431590) (lf 1876163) (lf 1876163)) (lf 3219847)) (node (node (lf 5435957261) (lf 7822239229252087496734) (lf 5435957261) (lf 5435957261)) (node (lf 117111747289221) (lf 8560136001704948105224) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114718439) (lf 9445669817824467091516) (lf 17114718439) (lf 17114718439)) (lf 123158389325868)) (node (node (lf 999903581552459926) (lf 112158508154920) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 100949364644899552838074382) (lf 1062953972912341004) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 70926889558077) (lf 927825091356721168)) (node (node (lf 1466419) (lf 954865381221548078) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 9002857866071852417044) (lf 6510288981) (lf 6510288981)) (lf 3522869) (lf 1144024264971190288))) (node (node (node (lf 22541666230281) (lf 7600977376260437671960) (lf 22541666230281) (lf 22541666230281)) (node (lf 68723570860077) (lf 1004406082002976804) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 8560136020396645777450) (lf 7315693637) (lf 7315693637)) (lf 2953076752)) (node (node (lf 2080579607) (lf 7600977379558972555294) (lf 2080579607) (lf 2080579607)) (node (lf 57729796874249) (lf 765690004797243404) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846332147) (lf 9445831973799331790956) (lf 16846332147) (lf 16846332147)) (lf 918841538581725238)) (node (node (lf 3020234789) (lf 123151745138732) (lf 3020234789) (lf 3020234789)) (node (lf 53331750363153) (lf 6936714440123032567822) (lf 53331750363153) (lf 53331750363153)) (lf 115457101795695841518534718) (lf 1144001175226662928)) (node (node (lf 7852154917) (lf 8264979114614571089974) (lf 7852154917) (lf 7852154917)) (node (lf 1007709) (lf 7674611236765148987428) (lf 1007709) (lf 1007709)) (lf 3375433) (lf 123153356161040))) (node (node (node (lf 10403045515) (lf 83571206193176) (lf 10403045515) (lf 10403045515)) (node (lf 17114325179) (lf 1099000916973879352) (lf 17114325179) (lf 17114325179)) (node (lf 7449927719) (lf 7010609522600271380530) (lf 7449927719) (lf 7449927719)) (lf 107212584615960)) (node (node (lf 3825410057) (lf 86869741076510) (lf 3825410057) (lf 3825410057)) (node (lf 5302214667) (lf 936838887815544844) (lf 5302214667) (lf 5302214667)) (lf 2023543) (lf 927851487487967304)) (node (node (lf 57727112241189) (lf 1008908577555300396) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728659) (lf 9002857862773317533710) (lf 1728659) (lf 1728659)) (lf 3252619) (lf 113254932512784)) (node (node (lf 34638307680295) (lf 918836586618650682) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321749) (lf 7674674287159932289060) (lf 6510321749) (lf 6510321749)) (lf 3490133) (lf 711652312061558808)))) (node (node (node (node (lf 7158066364012550996100) (lf 1143997876691894296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541145) (lf 8265096220299510841420) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 8781713118765142343716) (lf 1843297) (lf 1843297)) (lf 3244397)) (node (node (lf 927828394254614662) (lf 1144001175226777630) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 565315) (lf 6936714436824497684488) (lf 565315) (lf 565315)) (node (lf 13429788191944845590604) (lf 9445777902016500924472) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 107212987891742)) (node (node (lf 12684845205) (lf 139646432821288) (lf 12684845205) (lf 12684845205)) (node (lf 1062963875027697860) (lf 1153019369732063244) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 113643749955257345633878072) (lf 123158389555296)) (node (node (lf 59927477723173) (lf 123153356161068) (lf 59927477723173) (lf 59927477723173)) (node (lf 1827033) (lf 9445498659048394145812) (lf 1827033) (lf 1827033)) (lf 3195173) (lf 100063880069136))) (node (node (node (lf 2617319431) (lf 9371765728147973521432) (lf 2617319431) (lf 2617319431)) (node (lf 105015911276715) (lf 123153624793184) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892547) (lf 9445579733737291612198) (lf 1892547) (lf 1892547)) (lf 3441021)) (node (node (lf 12013707411) (lf 7379535385880762466334) (lf 12013707411) (lf 12013707411)) (node (lf 8412670170696942895236) (lf 9445579717244617195528) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960209) (lf 9445777904215524180028) (lf 16040960209) (lf 16040960209)) (lf 13087244332)) (node (node (lf 6509813785) (lf 123153356161064) (lf 6509813785) (lf 6509813785)) (node (lf 8781650092566125297806) (lf 1153029265336860684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 114852675792889672658419772) (lf 83571205406736)) (node (node (lf 1089973376620322978) (lf 1144016568389681198) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510288969) (lf 9002947938064399990804) (lf 6510288969) (lf 6510288969)) (lf 3506487) (lf 112158239719440))) (node (node (node (lf 79791760605864921497911300) (lf 918817895189413912) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34638576148527) (lf 1099000915631702052) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443580645) (lf 8707718980185845383210) (lf 16443580645) (lf 16443580645)) (lf 100066497314832)) (node (node (lf 3691175943) (lf 918821193724297246) (lf 3691175943) (lf 3691175943)) (node (lf 128107132035269) (lf 1098956382188716044) (lf 128107132035269) (lf 128107132035269)) (lf 2007157) (lf 100066497855542)) (node (node (lf 15302172834) (lf 900819985864507436) (lf 15302172834) (lf 15302172834)) (node (lf 123709085573321) (lf 9002776797980024717326) (lf 123709085573321) (lf 123709085573321)) (lf 9445881518900173848766) (lf 112155286634512)) (node (node (lf 7852236857) (lf 7822338321638029361206) (lf 7852236857) (lf 7852236857)) (node (lf 1007643) (lf 9445498667844487168036) (lf 1007643) (lf 1007643)) (lf 3375437) (lf 139646433427472))) (node (node (node (lf 909820593553129611) (lf 86864505929758) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015911309471) (lf 1153024867290570812) (lf 105015911309471) (lf 105015911309471)) (node (lf 15503777959) (lf 8707718984583891894322) (lf 15503777959) (lf 15503777959)) (lf 1008913529116033048)) (node (node (lf 119309428007049) (lf 100059182366760) (lf 119309428007049) (lf 119309428007049)) (node (lf 8634004080183119200394) (lf 1098968476816801804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114783987) (lf 109964250021960)) (node (node (lf 57728185999397) (lf 927851479636181036) (lf 57728185999397) (lf 57728185999397)) (node (lf 102762089264516544363790356) (lf 9445588727742406836238) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3244301) (lf 8321859600)) (node (node (lf 93696104730989123407757334) (lf 1008908579166224442) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 9445561718239270469668) (lf 8389369941) (lf 8389369941)) (lf 3473751) (lf 83565971046424))))))
set_option maxRecDepth 524288 in
private def p19131 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x363e10d84fb0a350d6e202835b0635363631d85408bb718c42ed46458c8e104c32285509b17149c209826309fa15426c3c21b0a3b13ec28e45d78bce175a1bfc36f06fd10a620b84288eb3106c3ac4aa583062a926b4c2c71ad117de30885f68bcf191c2f34d1782a2345a6bfc26d03fd0e1e1b883869af3120c1e2805b058a0d3416e41ff82ca07fa2d7c6270b5d18ee28d820d841a18ea6a8c90b0a3534ae695851a9a5f09cc20b85711a5d083631e862c8417082c1d8820c99ef14942728aad84aa1502483c56f0539241606680e5079e0412480c3e507ce092a43ec36f09c60e0213fc41d04fd1d661408d2e80d701ac43e875912022414483890d882e0f4c2b98428921733c4316490999ee0492482c06b1b0d2406035887d080e35e4483406b9aee01aa47fc4e70a3523f61b88aac80d7242c48488ff09f623f443e80dd00d6094412d8901043206e4130810d0a4a07f43fec2370b76171631e85c480d723f443e806b0eb31ff409e875892070dbc154837c8b7b148c6a7406b9b16241c203841711fe23f443e80dd121635fc48483d3085215c4486852304de353c32586310b7a240c6c58907082e101c1e984290ae2243447e887d11fe35fc48585231a9e191432385ef00d624240938d51018624141b783bb07fe0e021bdc37b03f916e632385b89b1723f46c3c87d1af305043ac4903822e339448048fd883a23f44868d65074a240c48384070ae210a2481c8fd121a35940708d8691fb240c4838d890ffa35fc48488ff09f6362c670862b0c8e19146bc826d11f9362e48584e5121136262038111083a03841e98cdf08520a3409449039206361e3fe81430eb1240e48583fb12120f042918413083a35fc47f84fb01c2337c12e85510c8a191c2f786090c72108c481825109ca1502481c111120624142058d509207242c1fd890909c6240a6c2c51b06f70dec2dc4d839aaa18aa2fdc6470bf60e6a6c0c4ff0a0611326bfc563121235fc4838417080e10a41d283d30ffa242c2b2890d1aca1d6409e887c9aff24242b5890a9afb106c6b2827d0762156a54cc3711531109620b836b07a21092035c90909be138c0354d7b8c9a17b631385ec99cb13ec10c8ce49af3104c48484fb0aa2148c4854ce7883a0a0c6734d778222356a6bac37507e501ae482837100d535ce67b81289ae310141b484249adf10746b743ab87560ec46b7c27519cd35b631885bc9ad7191c2dc81fc9ad312ec19d4d67883609f42ad83f1026d359620d827d19bd358e29585290899358620d852d050615821c3c2af070d183e1b8838687171844307406b819a0e2a034c069000601aa6afc4b3096e11326aec21703f9240e1db836f0702030c4814d5b883a09e4076813692070444093840d12060d543ac4d59822204a22e0c5cb0b81350e6a185f09aaf18246aac6470c89354e08e841d19ce092c07380ed0381354606681269a9f104c27e826f0aa1031e06580c7003d353616382ee9a9718f431d45f38be61504318863e83df06e40f74d498be2176631e85d89a8f18c42f9427f84fe03b46734d458c76350e31e86489a8317c431e85889a7f03840824cef99de18ea2ccc6110b3134f628d8d3b8c1e18443194d3981ca14141074d378a4615022c8c4170b2134d608d813682b700bc0ad4d33879a102c1c44d3188fe11f41d94d2f8a5a14142ad4d2d888a10ec023816e9a5718cc2c5c6110b1534a622084ec9a4f11942544d2580f60fca691c4930315113e0a9844e80eb12440d58075030d348623c85aa9a3f02fc0dec15303793476069840b0251346e03c818c9a33054c26e81c08ba7181c2e94d178926063268ac153086a0702689c435088212a230bc46509d91636039808888b718a430b437b8c8e18aa156c29f08b60dec15645798af21632160c2a1058116ae026816e8b4f11b40afc14d02bd113e05f844e8aef18d42d343258aee16aa090c12107e505a6226801f02d2113400f850701de08420b0c14d1a220584218843306493446001800502de10ec0c64163829a00140b14d0f829a058a686c2a1007611bc15e4d0b854200ec23782be95970534231815e8b5b18d42d6432582de00340c6431f864a0f8c18f4ac999ee04aa561c6210b03181c2c04aad879a2a66205838a951b15fc2e8c6290ba1113e26c81c28043053467c8ac302ba057c01b8a99151a0084002829f029a10cc227846908da2b24565830d06f60ab42e885770afe06345568073033602220aec14d02b933e60a6803b19f1342630f85a18c521682683c49900fa063a682c4930951164620183cb084d029632385908147028c00680a49a07054c0898117038534063e884e90fb933fe01f847502cd33f61cf839d022a33ee03e83f28bbb189c2ee424181a60492104c111026901fe26d81530412071411f824100fd14c624b818c8a5f14c4297844c85e3046c00f42ed85e20e841764cf988de058a3f3c08f0fce024c3f84cf78226045400f4cf587aa041a679c60b19e318f42f84cef8c7a182a188c2f5062133b620c82c705f20d6419e4ceb8a5a1572674c2f90635092629684dd038504260c4818d022e125c24c83f2820304241d28100848f09241f8824699cf047409b4ce5837207f2671c0d9018a03e2670c3c9043a146a66fc111026d33761fc840f06aa0f0c2114cdb817e070266cc14702b5) (ReplayFast.packedGroup 6 0x397e4638849027a1eaa72ec1b904c2095463b4e5b8aca1f4a72cc11704b6049a18ac3fd05520c5272bc26119c939560a187549ca715ac1fd8e049ca304f43da4d7d9afa0f946ac4e4f8b4215fa726c49d0a8516d62da81ee988b097c0c28c449c0b13947024a099c9a28242b48a009c9b15942b58a029c9726e42b489be9b3b000c6ce4e49806e228e2368d0e9143228c450827104ce22c2450c8a104d226aa451ce4704c609bc4514e4784d6097c13688c89c8b21d447a813d0fb5390e002801501a521a61e088689aaf15546ab842290d30eec1e488689c830ff41c04e3f87ee0e0271ec13d11b9178e1fe83130bc60e0271dc13f103538e62b48e248c8b19142114e37907222e409e879a9c6b2314423813d0f4d38961fb8dbe9c4738947114e33877638c627383fd1b7d0dfe154837e9b27364c69b4e1b8fa6386c4364e2f87fe10045104d4f8a4613946a74e2d89ca366e2918d9b0aa138ae1c584229c53146c69d8422856b09dc29682b519b6136c713c56f0ab5389671287f7028221c2712c143027a23c2711c73d0ea604fc3eb4e21849614c41234e1f877a338c24e8d470c7e151270ec3630855386e09e88ec9c33045c70bc25b0251385609e88ea9c2710340944651852e10a22e0c5c10ca138461dd8e0f89c60ffc6df45b58bee16d2706c3690855382e1318ce483df09540f74e0989ce13944364d9f87e2367a703cd831b15381631d8cf69c070fc41f28124856b045c6f340d1856a03441564df59bea0ba2322c6450c11380610e888c9bff138c28d4dfd800a01926d4c3b91b5137ee24a818c9bf3149c13385509bef072c11b4df5806a0b026f9c2a507e537062728dc09be3159c4d34def89760cea6f6c4bb0abd37ae2748aac9bd313e428d4aad8a4a2ab2217c42f0ba60aaa564c0051591379e296824a9bcb09ec6b1855a9bc717542d24de18ac6376a6efc3d31bb5377623382bc9bb7101c2144daf812236ba18ac37d0bc60c52188c3fd0622178c1be490b9216145a6ecc52507c1375e27e85750c95190e11b85c78b8e190a26bc4d709d9375607180669ba7086428d4dd18a5a15826e7c2c7067537361ee83129b9712ec2ac4dc985ea0f826e3c2c50c610afe15f84670641361e2418d86959310345644ce986ba33a26e2c4fd1b2d370e0708208850b0a1409b4dc18446146a6dfcd51070136f604d82089b77101c0944db9876204da6d8c3611b61338e1ff80c519c535a6296855a87870f0c0628d689b6f00d418f44b587ba153a1cdc39b0bba0b7217ec2fd096a0cea6dac52309f2153a6a7cd4f1b0633826d9c03100c935266a4837c8a3b087428e4db1858e0cf26d7c2c5066136b601a82ba9b57148c29e4cf399e60df26bdcd7b065d36a6154837f061e178e2f185f49ad30fdc2738d689b4f0cd46bd85528bb30b642ec830e9b4b039c00f4da389f2365e29185509b1b11ac15e44f585f20cea277c4f5086a13ba6bfc3f70ad6138c6b4c42319e60e02691c11108160492688cd4905b533fe2fd85ee99c713a41c046478a4e154231ec5050ab518de2b5863589c63382318c2f5065d18be0188035071118a602483b28c4f126c29e4625861e0cbc2f385de8c470fec6c6410982a2042230dc4fd1afd01fe00a807e8c270ef4671461183d6365a303c3611ad1056e22e815a8c0b053c691460382a2348a2e5c17b19fd061e0a88d1082cf05240b3414b8296061a155c29f05550cc6208833087030dbc1c0437d86de0df2211c40f0845154620985508267105409945538826154a2a7c4130a9d155e2098556866f104419b433588220cd2197c411065d0cce20883328b8f172c2e345b78b9616da101c6110405000631480008b9f18dc2e7459f8c6e167a2f1c6270bc515d631885748c0318c431745b38c6216ca2c7c63d0b1d178631e85e08b6318f42d843e18c8e0f822e1c6470b8517262e486248bff172430d45d58b921752087c607021d15ee303857a8bfb18d4311442f8c2610ba1f0c60307c1163e30283e0873717fc1cd45758bfa0e6a101c6010735043e2c7810e800315d400040c189b2030410181c0870f0f3420483869a6b0444699c0e1026d1556209855499c313ec6704d1b883a34d2156c3711a6500b601682ac80eb052c03a4ceb82a2346a2d5c14f0b55082620e82088a6305442984aa1883633aa124c15304910afe15082be82e3053c0b8418982a20622215c417085505be0a7816e82db053c0b6416b829e05aa1c6c37107190e261b8838885ff0a9417f42bb85420aea15ec2a105790cf620c833c885b105c216418b82a2062a0c7c151031d06360a8818c867f106419f433b88320cea1a0c4190681158620d85608ab3106c2ac455d88361572010c0211541070e0a981c2838b054c0e241c182a607020dfc153037d336e0a98cda8277107409d4135883a04d209bc41d026d156e20d855a8abf106c2af436587a20d92690c14f1a41341e0a88d069b43101c2124427880e105c1e8836b084d337e20e8cde9b3f0f9409342c985920eca6cec00f01a5175e2eb82da8273107409c4d9b9b06146a6ccc3fb0a4613e46c64d9783ca07b45f94365882e0d926cac6410bcb18442f24d938bee19026b8c4171ae13646162831105b617662ec85e08be3059461f45898be20e6431e858901f10d962028365084d36361e0856b1b19)) (q (ReplayFast.packedGroup 6 0x35a613b8d689dc3127404083129dbf03642e04edd89ce33ca76dc5230c893b661d18d689daf13ec6e94cf386a20aa46798422967b2cf43244e578c7209a46e6cd551b4533ee20d852d19f609326c6c40119ed17866a585e1080212746e64d85819a048a6a6c4fb1c66092e06181228377135c27681bb0495352610c8d849997137c63fc3cf153131e6273838098cb061411c4c5984d239e2623c0cd158218bc081422f87a20d7c6a6420d841a14f2115c22b18be31fc1178ca68457319462c822b188d3196118822d18f1304e627851118c92b061c483cf1b1a2a622dbc5b71c8123fe5608ccb0302304a28fc3bb11fd08de32485c5046d0b666a482d88a3314641c8851e9bb304346ec4d8589f6361472b46918d1e1a4400f4ed581c60184081434b878a0ff415484e706952a660668a989ce310cc738454788020f04211860b1a96138c6bf80c30a8d3b4e272863a9da30f240628e3086ff0ff41bf4e9183423a426c0c4f91b0138e61e08e388b7706e42dd41fb83ca07ea1f6c56d07d90eae14183aa8c27085c309423587ee08d2730c03302b9338e1e48e60850b03b41424607877a338a0adc41b0c0d051e0a3815a9d9f03846b7455189f215426a8c50309fe358c6af855c869735441be432f86960b14197463b89f218ec69b462585ea1892766c11d02693af61508447086e102c75e4ecb9d963b340ef81e917f53b366478cc303c6301a765cca11842076c6614ec989ce139438b45f389d217ca763c3b707fe138c2b585f38be60e0235dc56b0d75151e20085471d8b09440914de784b6045c13b8de69d87111c21b84f28713102c1c4435b85420a941ad44038796100c3074ec18542111c21b83cb08063af259dc2a9093a2cea75fc2a1088e10dc1e78ebd89da183a75dc53307e52f661dc83c50e292cf66a58cf696732e845d881c91725194e329866b027a19fa329c13f0282194a587cbd9161d05560aa8b31033e2bea121c24307e50e261e783888a7f2cf42868b3887bf0a941518dee846b0edc2114233846a0f7c11943d78a7e0f5c2a34ea781261d12723ce4712a6023c3bb4e47812a02443b64d7f878235fa703c0791bf5295e09f8a4982821cb2523c1430e8914761e48e070a39276e137826912b922be0a0813f0e81228620d841d114222bc5238e4704ca276a523c41b083a22bc72388a11179291604988e69293295c5238a45033e29222e5cea7129105260a485ca9d7310ec0c64a6382a2063c221801e9497298c0c98a4a94f3118c52dc0331a1d295e52b81a1033a29e252bca570346296a247c48f02953ade23d816c9d6b01340b54e9d891a128a457c41b083a22844578e9d13653ace2b289ca9d6300c40334eaf808e05ba756c04702d53aae23c816e9d4f3a9c2b38ea98aca24fa753c9450ad22502441c093011e220a752c93f0ace251a751c47b02dd3a8616b84889d3f11cc2444167808206c40b34e9d84c226fa0b3c47702cd228620d841d11413a6e74c88850fc6050c3a14e999d3204fc0a0872a9d33201409e876483f707740f08c0a83f307ec1cc81f89d2f00ac1558a8d01093a560128cd89d27124c6754e9188b23a3c68484a29cfb11cc22a8e7d1d1f00a466c44b9895a154a165c4b905960cea6d1c5651b450c561dc8314817b0efc1a5842280ef02f403b801e99030efc230c3fb08450e3e326864f0bda0e2c197838f08450b9601a846105ca0af2400c2210432088c4004c5598aa21c410b89ea98ab08641118838871303341c44bd997b2300c0c98b2c97b3065c0c88af6961f3154587819d17ad2cc65988bd9161606545794bd983363202598cb31180e064c62c4afb95f6065c0ce8bd895f72c4c0c88afa9d1b05940354e8b9642144c59a4e75966a064c62e4e359c6a320e73a8143027e1d2a640c1a117a516de2fc85b703e12c6e24a818a8b77043472b82610b752c1e5838c81032a064c58d4c8197d6066c5774b07988e2f3c0d08b0697432e846408bef03ca2e22640c1e303c22e9a5d0cc73174207b45f04c6f98de31d46448511190531be7458c810a1e31ba745c5130a1a31ca744c46902bd16ee2dd85c504653a1e20183cb0851191e27c86469d0b0fe42114e83887211242764597886e111c276403b806e00ec1c44595881639621edc5970bda165420a8091058a15d41ed83308c2f045c09444dd89b2185a26dc1bf09ba136c2ad4d8387ca0f9c1264d818aca148c28d8d830a9d35ee13684ad058a0bd46bd855685e3039c09d813901d60bc2096cd810abd048e09183e702593a061358b7c9cff14942a04dcd8a7a02046e64e278a5a09dc7134e7d891239ee2ff85a49cf3149c3224e77823a04e273ac7eb02821cc2701ce030ab539ce2b4856b10f539c622084f09c7313e471c4e0b83a207f22e0cd8b0b82382a08cc4fb1c09039e08c80e7026d21e62b388789cdf0964732c49d1cc9378e6f182aa9cdb21cc3fec10d04aa14943fe4e6b84c2037472b810d0b7e16640994e69822e096c0914e6781ce35ba732c51b041a151a093c111024d398e244805f0af715ec30c43ab8a5a0eac2ad433385ea0cca1f6c36309760cec1f6855c9b4b03ac6d247fd837209843fe8e569cc30eec1e2884c9b7315c46dc84291c1b0e8c1d28d669b730f9c1f2827d1b7209f42ad4405880a38321cdc411058a0e6a72bc0dd1cad) (ReplayFast.packedGroup 6 0x146a2d9c0c309ca050474c872d044207c612c81f107ad15462728cf707ae203a0f8c1570c7e16cc0f84521882a201441c855110ea15bc778827b0a0a211c2af855b10e6043441484ab09761484200826510ca2a0c17a80950b1e164c2f48133072e0cda2a8c87309ca148c41482710aa219246a5884f87ae2062402c1bb100a213c7788e36909f213c41b43d7893a09641eb484f9c8a0f2411182ad04e204f43c64805906e030c2008e3509ca088c06b83c919ee0954320863f0b1616cc30080f903e2146409e81810ec916ee4eb8e5713dd0c0e181826904e226e2181ca0304ca273a156c4f91c5908e612e827b13ae259c4d6810d0a4a08e467b41bb860606ec15688f30fea16ec10e81f3100a23d42b787fb09761d4445588e50146024c1138b6c900b10042dd859511d2138c670862d1a963b9444c45bb91e6231410e83c909f6100470242ad83760c0c15685bb106621d44028872906715bc13b87fb09761cec41480a304d61f9c5bf480583e6315427d826f1c5a165443445bb8b76087427d8ed10b2a28da2ddc21d022e096c0f983010b7615bc6b483a705fe102c11384ef09ca32922ddcd4f043a13ec768859514710ab62dd8a010b760ab412989a08b771ff441982ad855a39b442342ad879208741568a01134216ec0c289cc855b13ec20087fd12ee139473241bb860606ec15688b88567102c1f942ad8fea088c15688c51de223d427c8ed10b2a23a2156c8f304460f2420084e504aa33dc702863b0c72190427b839511ea179c2fb827b0ade181c2af88e9095612ec15688e5119e0d1431841bb86060acc41c8873080210540dd887504f615bc2828ef10abe156c42384bb0a4220a40868cf710ca099431c82f515060f820ddc4011cae211c0dd88b1044220120ddc3c510d206ec42748b189f238b4138882885670c0c1598837827a1f62159c2b31c6d20ce12c89768fd7268c6e5894285671004159825b106609ec2b785050abe2c6c09e87a70ef61e340c2826518c10ace20082b30fd620ce71a8e571c891fae159813d1c8a165427c87cf0fd3088c76842b384f615bc2828d9f0ab50ab61e688fd055a0acc75e8de4837723f415682b303750d4617982f502b6279a181c3f907820c0c27d87e90fd6086441987ed06a2108c30686010a3613943fc483387820fe43f287f9106e39ba3f5c4fb07820fe410e80d90fd622c476888331166108c30485b9118e339412f88ac91670d4446948b1843a13ec1e083f91da213947028ce10c660e2c7428351117e165446647eb843a13ec45888b311fa137c670863307161faa459ced11dd522c610e84fb07820fe47028e6919051fa6181813f0a8e13ec1e084e511623a141aa87fd04321cc428d862b0fd235542de87409163183430084fb0782374a41bc4df09c623f43f947fb84ee2a823f5ccdd0ea91fa61e0856f04ee2a8425d87e91d0a0d541a387368fd318343008d8f1d310c0e1e083f906061fa43fd87ed06a21d5c21187f30c16102c6a58e590fca1fac67d87f88ff71fa43fd8e549067165447647fb8fd20c0c1e083f90ff639a4701883306a2108c3058d4b09ca33dc6d588c8906722fc46a825504463b4a3fdc3c107f20c04459822309ca0d443ab8423116e182c30683710816352c3008cf70a3622c427c825b022e0bfc45e47e9827e151c181813f0fd20f041fc883306a2108c3058d4b19ee320c2ca87fa9067050439947fb8ff6214c3ab886c8ff70f041fc84ef0ff60d443ab84230c16352c67b8e6910891fee27283f90ff6215472b8e6910811fee13d856f1de23334420826510491fa61e083f910660d44211860b1a961d5c41b840b1cb220c467b883c8eaf0f041fc8edc86070c0c3ab87e90ff222d43fd83c109ca22ec3f988fd055a0acc1fc872903760d543f5842319de2ab245dc3f911760d5439448bb89ca13e41e084231afe182c3068d4b0c0234dc0ee851e916b0f041fc827b0ade1414778855f0ff21fac25d84e5155a38ac3f84757860622d43ab88fd055a0a841598de509be06ec45d822307821d5447d8cdd09f234f26f2cde509d922ee1e083f909da37941118ee309f2381464147578eae23b477787548eaf1d5c277827b0ade14142af84bb014613945e28b85018a1d3c454809311c51d5e11181430eae1d3c27c8ed0916b088c77488fd055a165415988b11176137c1e083f91c0a2ab426b84f709f2190445e838b18c63a141a388b49dd3088c11388b7018a139c2778bb09c5719041a38e2a9caf139472b8aac9b9b373431c4e0384f615bc2828e029b97055c12c8c0a98c715bc6e548af818a139c720430387f2318c18188fd055a0a8415981bb027e151c26f84ed1bca320c4578aad04d218e46aa8ee89bcb1404224843d0ade37920ddc25b022e09cc0dd4303827e0c0c2a3c1410e7d0c0e1e083f9081e048c12d84e50282320c39c872d155a0434292836f0a8e18e432083e1060617dc1be4ef18ade1d62777c355078536ae4638dab111d3bb667d82570473061411c4e4d84ce191267dc5251c990bfe20d856f04ee14b45508cfb07e612cc25d82fe9dd7050c3a74ee382861d5a631c1411dc5304e2b782770539171e6098c628473171c11c4ee98aa2368c09f852710913b9e1348646920f09ec4834e4d84ae3932772c4e31b5712746d54547893a151a771c13f0e5d))) (q (q (ReplayFast.packedGroup 6 0xd646e742b186ba0be41658419058e0bf429784a7056233a2297c44d0a5e35d254cc50504f6157a542c50504f637b2541c2f906ba37ba464c4e7046a34ec464490b92160e02521cd510ab50b0623382c09473001c21a81c2946f03444994a17806e05724fdc3bb09ce35224f7c15302a2091a4f6c2c5068a0b6a0ffc0dd04d607fa4f4c4e51dad279e08b89e69193088446449e784b6384a4eecda31a860cca1f7c3ef025115861ff856093870eec6ff4909878a361a483c7d30f6a0aa43e042bf857e0c7247fc9c301221e42251cac30945122e154848b119923f62c984bb119f0d8c1f183e506760eb42ac48cd868a371a199c3ff066523262418518855f0abc1c448bd812a2df245ac3fb108f0f04714448b8916211a432c2a9108d213e2b68dde908f0eec1fe837c8593141c16442818a0a0a046e847eb89ca139c51b4325864a15fa321c35305ea36ba1afc1171b7508be1af82c707a237d411745938ada38722c7c58f0b25158606285f28a07140c2b045bb8a4a100477644d7881613ba245c5ed0be90d2e681812485ff324c0f38bfc837714943218aac81a306ec0f880d0856b111c22182a51d7507c62b98dde81a3034427784d705fe06ec1a581f1146e139c15a8213044a35344f642b5994a241c10c89ec83e30d2c06884ef09ae0bfc0dd840109ca16ec061848b0426089415a81f10fd613ec401c3bb1b7d122e2728ca51826241c10c81f0869703444018a37148613e41a580c3091638ca1a5c2ff09ae03442778a3709ce332427c81bb178a0d2c0ee81d1044a147c4f6862b01ba09bc6b5480381a213bc26b82ff037613942dd80cb108e08941478802908f3324652815d03b6309a401c847199916e60408b4c89af034426b8a3709ce13bc1fe83bb05fe06ec2b78a4309f216e41a580c3091636fa1a5c4f901a213bc51b82ff0376200c1a545b989f2139c1dd8213044a0a4428f8e3113da18ac06e826f0b72382c655480387aa13e427383bb020a250406a80e5044227b428f8e31192609bc401434b946e139c2778301116e285c154834b195e07745de44d78536135a423c86513de09ac4e7480383a20dea3f5c9fb0ffa27a226bc0d109de0bfc26b81ba8b770bfc09145018086027226bc56f09ca132c09180c3019605743f58ecb09f212744cb806b044238ca17fc2950532034427782ff146e139c652848b8442250217fc4e504b60a2c6528ccd0442246413289268473084410585010385034618081bb071203444018d85128233e44d0822102ae0a545ff40d1837636140dd80cd0b2a0c0440180d108020e241e78a9908d60944276883709ae1354254855b18c608e414488470ffa086c49340d183760f3c06680d108020c040dd8389079e2a6423580cd0b2a102c5608d0d188e3614276803501ca10f4080884f0b76122c14488ff05fd200e06683cf100603460688ed507120f3c54c846b019a102c75f84ed08922422401c0cd07122b046c28035052e04020f9c80300b61ce20ddc1bb116a07ca45dc0c31cb122de15d8039024522d645a84070e7e15cc213842b10a6202403484d10906016c56648b5880e15cc213842b00d2134445a8e510906017456645b3806e16ca45ac13d0ed122ce05f81c28c5f0f24695887c80a305ac0b680511a610af6170862f057922c609e877e90fb0f2406b80f890cb09c413789ac909f213c134826113dd213e501826f13ad20e62b882771db210a2419c4071c31093e126824f04e6336a199c3bb10f906ee199812f0376101c2b988331072387442784e5025e390c6ce809f170a04c41478ccc907320cc427812f0376101c06184010ae6109c70e842b19c620e4128825b1c8636742728b511b66027c6528b8515a602a407b87310e7214942f94839899a134442388390a2232fc29d8cd4907304bc0518cd710722e12427c83309dd211e09780a319462db441cc49d1c8d20de2198d28906704bc0dd88058ae63a1a328c04300c517962728ca08aa315c413d863c8a431494291892c81d3082c10880e90385146e328812287af14142af41f3825e07ca199c123025e06ec2b98e87084e101c70e8e5908560d0c272829509de338c2008a85178a329407a85510c7219042f285f706660bd41a8880f1dc21cc21a8c4151bb10cce431890310950bfe3fe892683e31394200841513ae16ec4f4810d0a4a33dc1b783bb0c7219041f085f706a20df415489dc837706ec0f982ff03e21fe472a81f187820fe40f8872906aa108c3058d4b09ca0f5c3f241f18186088c27281430e8a07c43a142ff8fea0bfc47984e519c218b46a583d711310bfe47988b90fea0bfc77888f50a4613e420083c904461394402849d11310bfe45c87f5018623143a884010792088c7028cf709ee0e6427c86390c8223d42f3858b0ade09ec07c855f015a02e425584bb066623920f9c1bb0a420bfc0f9851a8a8f0d1c742451b827e151a0f9c83303e60ad409f83c10a3609bc10c82ac8a3713ec10c84e50a3618b46a583d7103d20ce3fe8c8285ff14840dd82ff106621ca15ac25b056920ce29081bb05fe20da2d9c4691a1d0bfe17f85b3106621d42de86491a96139442745b38ffa211a17fc0c3060216cc272811704b613ec10e8e1119c218ac09e8d550f9e16f41b8840b05fe39122d9c7fd1c6914860dd8521027e16cc2a34805841a) (ReplayFast.packedGroup 6 0x272c1458293051e09743ed8c930a1a32342648c8f0a6a27322c5c4e5192614e465243ed817e336c13981c2875b04f4455424984f6141469c82490ab503ee07d80310ca108ee11d81c2872b11640d08e8e86cb038476642c38bce355431883950a9d06ee3e9805505860d9202ac7d103760bbc3ea82770fa6139427780551ad20eb43ac87990ad61f3c1f68db90f161f14051874f012a3a021b2c7d103760bbc3ea87d309ca01543ac8799043213bc652829519910bbe0dd825b0fa2221c02a87d309de139466482c384b21de202ac1bb00aa1f3c12d876280ab0b0c3e883c106ca1e640dd80551d9e1d3c2b1856f0faa1f4c13782ac85871f441b282190f3101563e883650f321ce410e87d300aa089c27784e5099e327202ac7d30c5e1f441b287990e72087406c83c909f6158c0dd8481044e13bc2728dc114ea29c431586330bf6162c161825b022e03e402a82cf0f621d8c3e7813f116a1d3c1a18275026e0e94177476386be06ea317c0c31cd206ea1b2c1bb04fe1d3c3e887630e72088c2b1813f0f9e34bc20380d10faa1f4c72c87bb09f21394061836503e618ba3b1c1bb0f161d8c77887d48ec708940dd82730fa61f4427284ef1d9e1d3c1388c9704421d8a439c27505391e962b984048b0f09f40708d330276359c1d180768377161c3d287d110e61d3c0dd85630fa613bc27285650faa09ec1eb84bb0f161f140518265117906ee3e888730e9e161c3d2887503761f5477386491a962db43e941bb8fa221d409f8739044a043413d8d390fa606dc12a83fb09ca06ec132878a90eb1f443e788750e72088c1e489290faa09a415687d292531f442b885510fa613bc1f284e5084a07cc62a487583e21f3a439cd770b0f161c494874f01c236246b287cf0faa21d443949298f3224a43d245878f4a161c3a7879912531f443fe87d28b0f1e6439c80d9042e1e940dc85870faa098c27e81fd1ada192c6c588879cb61f4243ac5670fa5161e3d287990e72085c6dc87d30b0e1f3a11bc1b9046e362a439c7a51b1203846bb87cf1aca1e643ea8d8b0fa619241fd8d4b19ee1f42426c52504ae3192403c28b05320a5464c47db992a0a3c65644b9895a0bd41c784b88d5b0d0c21546138c263352029c05302dd184e03b81368b0f1f44290c4fb19990186071806119e9146e7218d9d014111ae253844c885f0d1c7428ce50c110a7e14f842e83e707cc497805d00ae1ec20f9c1f3109910b61e9842c83cf0034002806683a303ec09141cf83a2079c23581e9039e2e9a0e8c51b03a2302c0ec8be283a307440f58bee8a372e245c681d3172511ae0f38ba303ae2eda0f3c1ed03ce075463d42bd91e223cc2b288f4856f21d4439856510e10a5e14b85690ad61f8214bc7db0aca1f62148c00d000a018a060cb3115f6068c0cc8aec8137030449f8407013624ec081c5731c39026e060893f0136109c498409b8136201c3b380c1127e04f44438db9128e35dc49184fd01b2104c1e38059058a040c2fd85750b0e192c148861312790a4604d88070ece04f44438d771246030449f8db9128e340c74389290ac6362a081c0c1127e0dbc402893c8183026c40381430ecd026e04d888703e2354c49f409b83e224fc4a283fb0d5a1aac07087671d9e35dc69a80c104123594491825d127a251c29083b70ace13f4322834f06ae0d5449d8931126a026c063c09907aa10340638126818303041578389056e03341e78103020a375408041038ece033420583cf024e221c0a0851b127d030663f838908d6033420583cf1ad624fc6ef8d510b220af408180e501c2030449188870b2a0a4414b89451cba24a26b5c0cd08160f3c09388871aa705043b34d5198fe0e2423580cd08160f3c08082bd0b21353e0668d228b2b03342ca4ba9975207840ea8c7497532ecc0e48ba89a9b35346a78b9503a22fc26a7c1e7039e2ea26a6cc0d1772075463e4d49957e0b546584d43861a3a422c7c10d0a4a0ac417a858e91f323e42b388f69a7b15ac27288b4985319041c58234820f03846b24077820e0414021803100ed2c0e6198c29032e2c0a69dc079031134ae26c81be8563043406e82610265017e20682b0807b00f401180a700bd34a622884751d4134764ab8ca3111531ce68e8bef18f6076c6394d1d9a3a302c0e48c929a3b071c0e78bfc8c2b107408886149a2315c47434905844a2412681c40719b9049e69a8127051234fa0dac165036933ee006816e97172e2c0ec8bfc99df044409c4ce9892e062a672c41107f237225e2cbc5194a07846134ce186e20dd427941ff89f6086c0ff4cdd8222385a66ac0e102752ec6296855892b7045c68e495580461144186895385aa0aaa4a8cbab176207a45c5494f92a21db4203894f100a25524a7c95b0792138c2b98da11c3a10ac4a7895306860aa44328059058a344224cc499031933361e08e5298c708646314caf89ce318a651c1410ed9320e1db8e3e86ff0ee41bf43db869a0f6a63cc4fd1af5318e1dd8e2498c30d146c849ef93de354a62ac06915a5311e00e800b01a524be3b18059125d150e2918542977b0fec1fb8a3a879b0f041e64b7f84e2368a5b6c3fb19ed18561b98df28b9f2f7c611819b160114be1fd8d368833139c76b43cd87ee31e21acc2f906ba0c82174c3cd05d10bf604a87ca8597173c30a42c785f2)) (q (ReplayFast.packedGroup 6 0x16fc2c982b1042236e421685631b421ad42c783c5083e179405183db1c8e12ac0ff834d16ce04f41b484bf1d0e205c2458b6887b712ac10881ff112a1f94162834d0126016419a8b670bd60da425f85db11262da456c830d13d90ac62df85930d6a163c1088db90ac62a64158889d112a22343f28411058a13ec06c83c50422158c74387a5112e224c1b784e30bf617bc43242b18ac62a643fd858f0b7e164c35a83c5042236e435c8091027a2034407895109f60f6c15846b9827a205235ac2111b72158c2df8da1112204f440845b5827a206a2c9c4bb0d7100e601c8dad020115466f08210885b08442b1806b1d0e36843d2858f0a26143c10d842d1532164c4b5896512be258435a8962885b01ac2c7821b042236e42b184c7085a10ac2a885b48b1f08443d285631b42107c2f2806b1b72226c3be89811316016c04783530b1e131c25d842d014601a4549458f8422158c743899906de36e444d8415134a1e94717898b0ff62a642c9897912d2163c4c845b58b6a203235cc2110ac6164e46785928d6b100416c45bf900608422dac93d0b69122e40e881b1022204c40a8535091500ee01d88a28b6b226c70087e485b30ee41548345058a0b6219bc4ad066d084610889308b0b09b4131894c8a0f01bc3e2443d887a141c107c1c3041d0a1652b8a470fc9084610882850b0a161e49d881c8b0b1af435f81ff0ac6161c546889c8753050444e428584222682013c0270fa10846142821112b216143bd81ff0ac604f444c827d05390a1610889590b0a1dec2b1828b0b6a04f444c8e0d12ee01ac2f2841b1aca35dc1d4896700a2136c14245b58756117a2c2c21112b215ac2e4455b89d2031430382170b69117e09e8898842316fc2f286b70d6a07fc2b1899f0b0e2264542821112ee1d6413b8aa112ce12ec13580a304322d8a108c5630b7e179435a81ff0d6e161c44c8a85133e099435c858512ce0394282821107ae156c23d84bb1ac6028c5b185130a1e2dec22f8b7c8d7316fc13d89670b0b16fc2b186b503fe1adc2c388990b0a267a2dfc56b0efa15ac2b186b903fe1aec2c38a908a07024c44a42bb85523182142c165139100e601c82ba83ff29d44a7806b133e0a144b385630bca0594538889903fe09ac2df85990a062b02538c28514e22b064a789309523050444d4a75929e24c453a856b050a2a44538889c952329d42b58a8d82821dfa53ac28514e9140e54282b112ee14b43fd82770a0612ec0518b5c950b023c3bd4a7594e2226c0a0877c94e3044413e8d33044d1ae635a86b90ad61af235dc6b70d761afa4e4c1b904be30ba4c9c3611b9d256640c881d0ad6206a4a8c80d01ba1f924a7c563050a377c113493d827a1dba1f8c13d03750a16142841f0bca0a14112856307e2206c40e8565103e3bc413d8db907ae203c3f284bb04aa09940518e47052a2dba1f8c3f1129e158c6bb8951127a141413d855f097604f43bb4957932a15944c949518ac6227444a8565150a227a07ccd4101f115461f28550929f0a141f88d77129e0254753494f864e08940358563014625444a7827b0aa20f944a989570e8a223c02b8255084a01a414a8a8e92af01ac09e8771084a0994034877300ba2a424a9c77f027a22724a8c5630eb2253e49e8947913e159444e49458f0215943bf493d927a1594458493d827a1e021f8c77d027a35dc44d4285844a158c498850504f6156c1f8893d050a15ac49fc5c910350a1640c877b027a0a1444c493d93422074142813f113924ee0a1877e926324c449d89a30aca268249dc56b0ad226a2498c99f1be226922e4c1430ef916163fe89a088ef101c215409788ee0cb404b84b10b921612307c3cf0c1d0d2e459834a925f00d46ee4837906e12a2494cac1057523ae6d98124917b08942828210910f0b141a683348bcf12b46d344b585ea3b82197c4e309f2366a05ec0bd095a18242f38d55096a0cba43fc2a913d912e61fc8347097121d61498c5c9007158c6ef455784ce12b42938556864710341f783228fb7360c30b47d58eb624640a0814310fe34d43ff47d382a6053c10547d188a6254a3e7c11d0a5a0a0c12647c58166020a281c16d1d6e140a3ddccc718ba069c61f47b18fbe159c3eb40e381c636f23ccc4e70446200a1bac37503851e2e0618ec48ef3011c758476381c204d2315cec90c5518ce31988f709d223aa319c4e509ce23b2318ca8d011118be68084e7037518ae38a84e90e45184627284e7139117964ab85b38f4a25640f8894f1015162e3ac8ce9163615620e9c1d313950eb664a8c0d02e630fa0e9c1d31052162c4e7827d075a1e322c5c1d3105218bc145829304ba255c3c6813d115609d44dc89cd04ae15943ed41d383a60a2c6c284ee89b31364289850f197913666648511197d074e145828f03a613642c5863105ff254430882fe8b17272c317828f0516272c1498e890b15074e4e5828b05260a3c0e985e51052088c2c58957159616cc3158c6f192607645d545e58bca18bc2c545e58b663984080458b939a162c2f241d385160a3c639863303a6077c0f4c1e917c11d3e0e98c728c670a2c14786330e731ce40e681e317c51ce65f981d718d518ce147828b0c662edc63984d989b20fb2319c1fb0c22324a26cc95709b218ae12c89cc89b313643158631939618be11089188c57) (q (ReplayFast.packedGroup 6 0x1a7417586a506d60fd61a7865485d709f41508065071205c42238019086e004c32a809f0d4613ac175436b85420e2434d81f10d3a15a420286a285d70a841c4869b09c6213c2b7869d0ad60dac5c2406584fa1a8c339865502861a743d286970caa19cc150800b088e10dc00982eb1d821a54032869b09d60aa402c84e3158d0ad60a1869c84fb08a40b883730032004c20e81111aee128427880a1041233bc1d2812504fa3af415a83f5081a10fc2c984b90e4215ac2c744b989f215942ab82670c92192c3278d4b0c020e2c28d86dd09721b5a28dc8690a36151c33f86350e25164e21f86e30e3e1c1439382630ad212e22c7c6e50e421a1c383871909f608741a384e3116913c6088841d04520dcc20383d19b720ad21b5c0930d19073e27881ce85d70a8400582a300260f441b582ea8b0f308c5a7819318cd1546336813d0d3d100e26984cb0805146e67b870285d7018c1754519876e33ca27bc1430d09055628d8ba1039a075c5c540c182aa0302250c0e1094107a663984bf03d21ce225fcc7303be1ce2090c2a506e6047e08f81208943006400984a086a310041b782a907720d442ef85ef061e14d41be443f8a4e149439340d981b2375c6c5440385420a94206831a82e31c3c38684030e1615ac0b8843f042612fc38484e30a32030c71c8e110e2213dc71345199cd205c221fc43f097f100c385817105420e2475e867d074a04fc6b78698887f05c412d824b0e1a1c2427184030e16320c2f78d551afe111c21b84eb02e2096c2b584430032004c609871113ba36d433486c70142063405881a916bd100e0b8870d0542111c21b825b080e20e472c8711018613b427c856508061c2470889dd04260974174c573053905c637381710e12111c21b84ed0e1a0a84201870b07821c3c12a84e50ad62db41fd86410c7e0e2c300842306860ba421f82210d4d10fe386856b1b3232942b7871085d31c3415082a304261464353848109060ba437b4171803a111c0e186e70e1a10fc009837909ce3b0c25f86d903721a9c0b88c3102ca1b1a25fc70d07760de400e844703861b9c38783ff0a4a095425f85510186311c76385f310061c2a2a8c3791d861c34273800b086e343c28dcba11672072c0ea8bfc897f1b9c00e844703860de4761870d09ce002c2218019086e0894687867d01a6073c0628289174e2eec118818f1739128605082088917123422c84a11a123a52216caf1161206545924415964e144c5a34097891a025a202c3fb185237aa1d4c14303750dfe1dd841883ff104417a83e103fd03e61dc80f906fd0cbe2038102824b0cbc2b98ddf065e15cc7438111080e376c08183a50412146c092433186621ffc02c89128663015c02d8824865f09d413e83310f0a26e44dd8e4b065e050c6a78822865f09d413e89bf04f209744db83f713760f044d584fd0f0a26f4291814313ba0cbc32288230186084c1ab8d3f07aa26d2198c331080a353c13c827d04ba0f6c20a8611085a191c4d98219075110b61e086490c96352c3008b6d1dae26c220ac3db13a626bc5de89c713a2362c6a28dea880b0cc46a7827904fa09744d689cf139627141dd8219055a2732198c27904fa10b41ed8331104220bc416882b1b160fec59e433184fa101420a827904ba050c1988782885b09e413e89ad139e272c41489cd01b215942e0441582861e42202c1430f250cc62b38330855b159415643db87b615a42b589d487b7274c2b389d087a7159419743a993a614844ea41c19c42063422081c0869b06e40fc433584c60cc627e833086270d344b58335062622c440e434d862620741a6895286d315b447e434d869a26844d28313103a036401c8db913521704681897a869b0c4c2c343319b16192c6b680d903723572189c03903e2268418983b706622274070834d12d63b3c4bd8d651352362c3258601083226921a6c331066b35dc44e433183e22a344d043138efe07c44d083a91a9e266a16ec4e709f6318a16dc40d11750ac62038838842303443be41ff8bbe0c4a02ac1f1084e20443b98981007204f44488db91aee340c4c2895f1dbe25ba01cc1ff007208442b180551b42261202ac05503fe08442b185651b42260a0ffc1ff0422158c2038055007238744ab41ff80aa00e410885631bbe0ac40ff881f0aca2072158c211080e158c35641ff80aa00e44a2813d00b20b1402a83c5056217ac2ed82dd05b6144c28682110ac63a1c02a83c5007207fc154899d0aca266a0ffc2110ac6101402a803903fe263c6c0898c85630b1402a8039128e158c108840708520e94104808d06620cd417a81ff8072084420f8563080a263c25685e480ab08442b18da113021df4108841f0ac601542f287a5131600e44d383530aa20e946b789790a4e101c6bb8e1d12d231e44c840558422158c44d80551d0e266202ac77d0422158c6ef84071bb6206c6d0810308560ed43d2898113220d0c4c58059058a190c15485d6807301542c9803880ab0ac410885631b421dca01cc2b1042236e43a282cd056210b41088db903fe158c1a683d31d0e35c402a877500720aa40518e4716c90d361a68415058a163c1e282b10422158c74387a50efe1cb402a877501ae0dbc1fe84e305b221942858cfe869b1ddc158c58f085a08446dc841f0b7e164c35a83c50562179405183db0d72) (ReplayFast.packedGroup 6 0x14ae2958b9d03963122295c1e5039a2e5a0b1c18b031210cc0b1442f975210bc5ca4529839a293a290cbc50a42078c0f28b948a432ecc0f68bfe8a370bd41c6441984f6106228cc0591101046e02180a30142046c69982908a2f3a1c6ef80d2889f091c68c824c887b322c600843d03c60784655844f176910f66458c01039231da007c00f0c79063e07380ed0276063c21e85aa84bf097c487891104c6247a12fc51704ce097c4924517924209b449645058126179a1f9c4e307e513c60928d32897307240e68c26810f068404344b5896a12e45ea819b15e912e60d08195161912d659b8c0f0326317a251c42d033606845e8433980860ce424d44a188ae00ac155449b80f20282107c45503023362077c3f5103503a675a8b78801f14a4296850501d22a6423d816f001e03bc1074499957a2afc29a8ab8890331740d28c3e887f32b421f8c7c825b14a42958d5f025910fe1188c5c885f2ffc0e58bf086ef0ddc553424984f6092454c41ef842e07ba124c2250832092469c80bf05e204021bbcc3903022f2a1bac37706e90f7e251808a858300d4160437d88aa05dc1b8c47509110c1e27484e513310106055804085ff119467042b386e20aca122c3b9120507ee0fd8b3f199e0c2c66841fb83f6334c1848b4e83f70c1c1868b4283bf0bfc0ef81fb171a078c5db41e983d21ce46394243801e005404e41e98e9e07a20efc2ff03f6076c0ef8b92812f091412140418082025a0f3c1e707a20cfc4c9804300f234ec0348ecf0139079e7038dfb07a236c40f34097836201bc04b435b966630240d08cc085fb23fc04782fc845f08bc217427d89c62192117c06505460a941b1833b09560da436984370b221b3c36886c909f2159429183df0776138c1ff86490c9633c46a5860106fa14f428b849b09020d6c117827c885f1b2c32e8143028219e43468429824a34d20a3cca30bc900be01781468473100411c42d987fa0b6220cc0e51179105e282858a880b096c43944038ad62db21fac2190a410fce1fc851886e700641b943df8aca36d21e8c07d09310f0e1ef806486b70d6c03243b18b5610ec67541698fa605a21d5c3bb12150e3e1e48dc0871b0ff46d44373802e2b221b5c5670a5d0d961ff8dea828f11746f1814685e3011c7514087810e393c1ca408780520c2c055808685df2ffc5fc850d17f90bae0ab8a9d17f205ec5e442c382a2001400c807905e104e669d8189023604e2125cae515ce0734571424188b23a5211cc349096907163b587650ace1da20c7c0ed047105c647488f309c623c208ec11d0ad615a4393411d8e3e1594390409f831e1c7a032c09f00ca096c005801d12b6048a04fc2c300ca1654120825b023a04bc0e281710032004c04f82ef0cde19ac0dd82eb04950bbe22384370b2a13ac76482ee8637034438042ef8122096c5bb81410e3e1c0406883490a722e042668b828587279c03242419066019608e8065058615cc12042c3823a0194161824184821baa161c11d00ca377c331813d0cf509060a08662823b0b0c03282ef023a1bac2038111083a0dcc1e8411d86360bbc16181c5023a19fc38f8d771ade1b741d284fb043a3af43898241018638442b1856507561c82120c2c304b609d42238e5907ca27ba08ec31b05863b0408e800b003a101c120431b89420b0a177c2c309420194177867b0286198a177c2751cee006400980a085d70d3c1a386668497092c6bf428d851a1be2174cd610762339a161c1c505d21a74161856b0d450b0e0b882e90d3a0bac0e2801d0016004c00c82c30d220f04150838907ea1a6c11a860d0c021062161c0650d263bc435282eb044a09cc0b882e90d3a096c14e86a30caa100c16142eb838a0ba4032869302e21a7433986a307f615ac1e083f50846183430082ef0b2e0c6c0618d7f05d61a6a177c56b08160bba18dc69d0d4615ac33982a1071a0bbe1e1869a85d7045c35182a506e63af4205839f07e614b435284f91b810ba60328693038a3b0412d84070d36396441c86a30776030c35289dd09f2159412e8e0f04260ba2161c5230ace0d3c34b82c3095a1a32161c3f905ea0e3c161854f0c120e44211427d8d8a0aa4361422980b221fa0e2c0650dde20cc0e286810cda050c38d41c58cda071434f81f102821c6a0e2c0650dde006400980a106c9019603281c50e3609f434f84a104521a0213ec065038a1c6c0a0866c8453050c33641c583e20194340806509e215420c7c4e30e25048627c83c10a4e15a472640658452110c223806504fa0bac0e28533088e10dc76084eb080e15cc21584170016110c223801d003210dc266818f1a1e0bbc090829503860552177c0c10cee04f432d41c584520bbc13d801d088e071422384371d8213ac0058227188e343c0aa42ef8ae6101c21483a30856131c2af42eb84fa194c032428d89c61bfa13ec065003a09f414682eb0ce215bc12442eb8cc21ff4337428d84fa07c40328171003a024414687210ade092473586dc84930894124428d8282019213ec1f105420e24032812f02e20064009809f04fa0504048826903e20a841c48447086e1c4c35b84eb0e3e138c2b2825716fa2e141468b7684fb13e4293810d05420a9433582ef07820fdc2b4836f18b210bc77383430cce1924337840d0636352c271862680cb05c413e806503e2))))) (q (q (q (ReplayFast.packedGroup 6 0xdc2143c46304c3343c01b8122848b02cc045402f957e2cd401982cd181a11740178cc501d201c60388241899a32da038c0b506123a5a017cc0d157e00ac18684a1034200bc2ea84a302ea160c61f85071a422de2024c4e9062500ce0388049125e32c40388b350092133465b8245099232fc07484c100ae00ac08782d108a602ac1a782ab16f2282c2ea8e930066160c62e8c0d03260222024c071166a015c20f8cc5048232dc26884c706da32fc663848d006630341438260806700cc033804900860d0414fc3e307dd0a1e59a8d4302fe32540e88068821f0b440874241848a33141208cbf016e1ebc1688261996200d449480688483091426182e5198e32c40158457016e02ec0d08a79181902ee0458ac31d3901c659a807101763312087c30908a63a5a05dcabf099a32dc05a84c9197e0b5c3d7830919623434251875c80e32afc02b841f04c232dc26884c7198e01c4193836c80e3123465f847308a22afc02b8a7b14fe0a1c6588d0d181a128c0d082411d22122c73e859d0b4616941fc830519020efc16785fd0bfe182430684af0962121c6aa84f90a4604845bf857507c202ec038810e850f1234239845100460c3416a89550de617342e9829f0bfa188430c84af093e122424284f907f6060c270884684c302d418587af061602d401182d705a632fc65884c31a1a331c606848d034211641ef40e980e601bc0748c5c848b0c2c1848cc5125e32c208cc30b061a32dc1708cb081d731740cd8b3480af03ac1af805701d609fc02b80eb080a3b3c11340f7942e048a074ce9316f1015e02b80ea80c333c4122405781ee015c03080f700ae18f45bc8eb5187e165c068809b02ca046202bc751113222140748273053a08943fa815700ae30347308abe81d3221445c826102ca2afc61f80ad01d103de45589c101a2272a075c0f7022236ec07b83531aee03ac69d8eb518ba30fc2c982870c6a3a344b342879372074c4d68263195903ae5bc820919de03ac092828706050d4e6be80f686071e6c3b2816b0be10a1e0548b3482e305c43f6805b0fc508763f783530fd905c602b85188233278406889ea81ef04640b884071bbe36846ed8e1d079622dc65880f701462de410e813d03760254154869281ef36846ed83cb116e32c4203842b1bbe1a1c1d98cb10cf603dc2688069195a32fc6a48267114905c608c8171060632b414380618cfa08944828061059328dc04d4061992a018445b8cb104421a7a030c0e514fa2a041ea8061059233d40b78e61075905c618188c511b623d447886470c92352c6c688f2823304640b883691bbe028c5bc821d027a0254068856c812b1e1c04a87b8843b1a643f3869082e3101c6ef8da11bb6344445b83a3085632c433d84c70abe03de1478069192a03dc55f411982e219f40b887f511e6231446d88f108020f2425d88b9043a046225dca99097622ac47280a30d361d42130c885117222ac75685f082e309240b88695021a1a045138a3f13d609844e585bb133d1a0612481710d2a03443408a288d3f289c51a82a9142918f631e87d701a21ef231ec131195a023c0e941719b0a05c431e469b81262de21d9c3b311851a6639e80d10e691a5e06283bd1c811a564fa80d113fd1a4e06887b28d23209c068882a8d1b064c59a468791c223bc15488d48d0b0bc461f46818ffa278233fc4e9199119f633e80d11c4519f63de813d10b519ee3f787f305521fb233cc85d0fde3b9c4214671964219a65f981a1191d198e29185608c1f39840ae8037020100ee1e78cf90076183a330c26d1b8919762748e0910ed196e6048b330326316a322c49d0629190e2918525140d18f62778cc88c6b06144eb8165124d0afe00282be8c4f0eec271858e857f0bec15f42378a4e08da308c4511d39021e0378086897f084c25f43d387760f4a25bc17b1a51083e012820e89430c342504373801a0dca226c4b7096612ec032844c846f098c11b45f388ca20da2b0c3bd0ac1179e06287988bcb324462681ab16c1175e74381ba8b83325c5fa81d718d916fe06080388b2f27044f081651265164e50189cf030a268a2c8ccb3180605dc61b43b3917e0aa44604053876634c4029458f9b260e022c5c4e9147d15b63c787530ada0da405187c9012a2de20fbcc6b186607dc645412d825a290a252c5270a4a28f2235c4a508d507ae0ee81eb1bd114162c588d90b1e27cc2828a1f1aee277c51183f514411546134810d0a4e15422c7c505143e162c46c8ecf075221622c5c505143e155e0a081ba8a0b155c2b685048aaf14142b1855711b228946c48d771a0621644ef833513e51416282855711b2288c6dc8a250aca2882282c1bb0aae23645118da1141a36e45128523080e376c6bb8d031c3a10ac1d289df13e628741a18cdf04c60b1428281248aaf0fc40f888588aa3095411b44b98972154460281a315f115460cf81a1165d12e65a28c19033a32e20c7c27f031d128e55f8c0d030232fa216c4a3189e10b40c98bfa88eb11d463a8bf103c6322223ac4b917fe075c652403f807e11d4731453d85460a9419d8064848b0ff412243038a7a0c0c455826711e9153e2a689ce841706240c5800d002a10ec220816f0386082a29ec303118903ce29e80f301ea2aa229eca9701ee2e62297c1891a7601ec09a452b8a562e6462881d91881) (ReplayFast.packedGroup 6 0x1fe07b802300fe16fc24a818d001a3a8c01c85bf1c0e03fc24a818d1636130c25c8071010e02ec13b809d035a03aa05dc039098e071405d816d01022cb2043c08702920744148416d81760d544a08ea9128501d603a816b01562dcc0bb8b5682d72bcc0bb8b2e82cf07240f08ba282930524044416182c2301454f818317e505860b0817d02fe2ada0b0cc8d03022ac20a5ccbb18ae06ac5b9414982f205dc5f940bb927224dc2b2893480ff03dc03f40ad82da05ac21880031a1d02a65998b05034e2c2a04ec91b123215ac48e407f80fe008a043c08706ed01fe2df803906b601fc04e83b1010a03fc0138033036603ac139818b015202b46968a8a813b00e41ad8071013a013c013409d807225242df83d119d634ec24b8117056616fc6758441086634ec01c8071004e13ac0d780eb051e08fc0f4407f8b7e0f443fd809d017634ec0c58189051e13fc219807f023313b40f4410f856613ca07fcb7515b606845ab40eb9802329c074c1a1165502160b5816d001a3ae2027c04f010a068466081b116e902ee2ac8bb119d102765508ce90ab901c60388c3a810f021c0bb817b153d025e17e88ac81172aac55d81ab151d021e6028ab702ea30e2028c051010e30f40d28c5a80a3314c65481a718690106020841b07ae157c1d18050811330e45e5817f1865021e0d781a91855021660481b116ad01c658281a11795013e59981b115b5012e1e88d3b00f201c4025804f067635bc0514083996a300c0d08b2c80eb2c140558b5a80e71b6c36f856b0dc101c624d809d06760ebc6b7406f811e05c2036c7930f22159c3c640679b4a082202bc49508f612f2029c3bb062101061d383e90ab100fe67c8322807b15a447d40359b3a018a019c2970f621f72012c02510ed00ae2038ddf024604a4743811301a500a66ef8da100d1009e1ed89cf1d662732012c87910e1008e01184c1004a00ac01184c719f20c7a012c025197e008c6068027094605dc34240278056008c6628b350052068418083950b46160404584c7054d00962618023804a32fc0118027005e2afc67c8b3519623524074845300e1009e60680271cea008c0158d1700f6384a013cc0d00560c040128cbf08aa009c62e8033187e05dc59a80571c9e3a3a019c023198e1244015830100d605fc64a8b3501d2015c2be85ad00ea052c5bc81a900663ad2013cc0d004a32fc22a8023198e3a4c5bc8027187e05dc0b385a90b3e3a3c59a4027981a32fc22a802b060229f454086051a2e2cd40068005002a01b401480890afe168466c84a302fe05bc0b58c9508fa080410380531a9a03fc4ad40258992008e01280231cc200d2011c025198e331402080eb157e3314015830102c230fc5658cbf08a205ec0138b35004600fc0338b79014e01bc01e403f804605ec20483191a1632dc16680b5007d019e53e8a81050d01060128035998a3034016c1a11669009e55f8035196100966638cc500560c040128cbf0c22187c2e88041004e2afc52d846d08de3324658802d142e2ee2013c041198e00ac18086110c42160430f85d108b618742bb8a7d1502009c6588067187e05ec25b814902ce32dc3dd81af16f20c5c18c8cad012e34ea033c02b0602058462e8b3500e6008c04440418082331a02bc0290b19010601583010c22187c2d08c0d0c4216042468041187e05dc1ca8b34808330341078abf00560c047568b3500523a44044817f00de32545bc820101f63532012cacb198a331c0158301181a2cd4014802518ba01cc044857d0b5a01d42478b791a421eea012c02b198e33140128abf166a020c61f806716f2010402b40678086126c163806709a236da041c4791d5d00966068459198e2cd40128083187d0096012802b060205d474a85a30b020912041cc0d004a116401583011a422de405380ba80af134465b403d82ce0c9404240359a92009c1658e9e80670814656402b805632c40438467007a296c0158cb1010e119c59a8c0d0066064c6828c5c806700ac658803d05ca32fc01982e1196e021c160840b006a0a8402b8455166a00a407480830afe168466c8177187e053c0238d728107020c1aa8088807b00ac6588cf9010e00cc59a8abf059a00f408780b5048100f66068abf0326130462e8cc71d2613245bc8cbf09461154239803d0af61222087cb3501d2303401180830afe168410784c9197d021e0158cb100660b3459a8cc5021e0b8c170803505ca046467c8cbf198a32dc59a8c0d055630fc53e8a81010e2de42d58eb50ca2039469842ab82ee0df473d8394810f068401484510156021c05d81770d0a331a087c10f19890a1e03c8108821f00ac6588b35006633e460681a1059a043c65b82df197e128c2638e7d198d043e60681a108b22afc01180b5061602ec0458cc70afe168466c84c3094500be2348a5a805700ac730802e80572cd4019802f050e331460680e90056064c62e8e9309922de465f82410156043a015cb35006600bc1438cc501d2303422e82cd00560c24120402b805618c41554287981a00ac1668119094206842e985d50c42160c045808900e601bc62e8b79050e0a9e05b8cb6850f0b9c19c8cbf0c22331a017c033005e0a1c26682a715960bb2143c02f157e2cd40158033059a331422b830d0942174c2ea86190b0609140cd8c5d02c230fc1438cbf02f6)) (q (ReplayFast.packedGroup 6 0x3602c800306d236e42b98ddb08ee0d0c68883b51b42377c3d2813d0102028c2778633001a127403388e31152024c56f4067818a0c542f182f51195016600183691b7215cc0518d1109de096c6ef87a50a0a016442f885d0fde210c42b88270cba1ff40488265106a09ec5be40598f4a000c6dc83691a22028c09e84ef0c66237446b88a70446024c14a8b6a80a71fdc3f887f3043a19ec2738052801b1fe43aa88d311ee0164006405785520ff4033403f85ea0b141a285fb0bbe0c3a001c0570ae609443d28003007e3a1c01c87df1bbe1efc39e87dd0c5e06ec1fe85231c3d019e162862480af09442b98003007e1f7c3ee8ddf0e7a198c2eb403f80061e942b982511bbe101c6d0842b1d0e0d0c01f80390c5e06ec08180470aca1f0c3a087b70f9a1274062851a808f06ec67187c10e7e241c3da80670f9500fe2b98e8704b636846ef80030f4a094431781bb007e1f8402b8740807f13e403683fd011600fc0238d3701ea1904043873281171fa439f406d8f82198c39a406785ea0c440628223071a06842db405185ea0d141a840038ae63a1c2b98ddf00a2000c3d2825104b6190c033806d00ea21ac0b68e1480eb020424e8573080e10ac1a18da100ea05b409e88d10c660c5203ac65d062a2142036c81b007203b2033c85d0a0a27dc2ad89e31aee38f2028c0030ae6377c3d28a2b0ae621dc51d84071b420ef42158a1906260164040806d06c628ca001c5731bbe04ec2b9825100ce000c51e840704b6100427289fd133a129424e8e1d0a8a01d451840038006019c09d85730776014427184071b4210ac01c83430102127418a8855018a38742f182f5141d014609d80670ae621ec6d08ddb044603140458a1b074a17e402c816b0af221f447d400380ce04ec2b9841f00a221bc51e84071b4203442728a1309de23bc02c800315a50146033813b0ae6094407584e304b6052c02840eb90f636843f48223018a286c1cc805901f1019e3d2857300ce1594075886d080e36846ed810314220e9401c805902d604f400640eb80ce159409d85730776101c6d0842b00720d0c04080eb027a214c704810305520c4443340eb8aca03ac0b687f881d704ec01c80810ae6376c1d28da1080e0eec0b588d30206016403688e680cf13e409d8573083e09440338ddb01a20e9407581710c7218fc6aa86011b46097466f838f0fe505c620085230a86150424e830681d715cc6ed83a501d6386a033c13b083e034409d83fd09f215cc12881710a4600fc27180670a8218e43208d550bee368c13e825d1b42376c1d280f519be1fb20b8c5731bb60e9407587e90ff103ae6bb8cdf01d60974403414b8f4a15cc040814a82771e9409d8171027a21820b8c13b0f4a094412d81730aca05c20b9c12f0a0a05c4291804d09c6150431c813d1aaa19e20b8c13d10bd04ee3d285050276238451688611aee096c4f2855b13f105be1b1847682771e94282825102da1fbc09d88de82db15cc6ed83a502d70a2c66f414b893a2d445a78e711a4d0526040864482771594331412b9b72214c3fc886710ee21240488e6b107a2a6425588870bd6176c6bc880880cf1594313404d87fe0132021c3c907fe031430385890bcd00363aa88ed11a6237c47383bb010201b2001c1110006004c4754003822223ac00680030022010c0334051903e25f4028899c81d7088c07540d988260362076c561133103ae10c883c815b04f444440a19c0e39da04ec77504221d12045c3c9115d021e2fb827c80eb365411c406d87fa0aea02bc7ad00a314942b0404d88021412023c3bb09c60ffc2c740418d321ca201fc3ff09c60eec31d4023804600be017803f00a2013426084cd0b563ad4218843b08fe12a427a80a3014203b413c8d1a805f01040288ead1a5a00fc017804700ae1334036812b030e03ac031406d808e3aac75682f10072196c587806d051e08941038089027615342108e4480db01c401c81c5011601b2020c03f099a027401f8051099201d40a48041010e2a6414780ad02c1052601984cd013902be21880ae81d7089414e40af887612a2045c14b0bca060c0bf808b015e196c5ab81ab17a501d6260803e80a300fc2608075007e014424987fb031501d601f8e8900e900360068dfc80eb00fc0288e93099a03ac03f859100ea00ca095c273031503ae264803e80a300fc02880ab88d20982054c0090036034a038c0b100e102266008c5303262caa028c051007e133401c8b0f01522464044875a815302a421080b70ec902261aa8357069e245448982c7122d00d6018803480e302dc56d4051807e132426680890b220a3c02884210f1a02dc038409d813a02aa05dc47b19f637ea05ac1b30f1102be52d84311d5d027604e8b2d014e2dc204ec0b5015e2b6a022c0450c5101fe2e58ea50ad601fa043c7650ece15ac3b4407f8aca250a038c16b1609003e13d800e80af0bc454c8eac809f240430b403f807e013c03f840d06b2008c2df8d59010a00e41e8841712920c8404384d106ce1de42df805706b601c407f8027006606cc44180eb040a0582043c40d02560dcc1f5810880e3013424d404f809e00fe01f807e809f01fc20680230b7e00e41e880710642131c268804f0972009c04e87fb010e0622027c04f0c2e34ea044c089029232340b98c0481572ad454580ab151d) (ReplayFast.packedGroup 6 0x2f60218141111e10a4024c143101d000606384fd00860edc1fb836f081e00e46c582630c9619343278e791ada17b4024834f02421d14088800101aa036421480bc81b301ac10a861a81ab03541cb8135026e023419b81248003010c1fb83b7018e13f401c82631cf201241a7840f06de362c32781210e8a0d1c3ba840d00aa1dcc32c86570c960ca417b80d90aea1cb40a280df01b6370c1ea84290b36049c000806b1d6a347c50b81b902b205945e341218b32037408681330656080a024c0490072362c3258d6d04c61db4035821502ca0d32024c0391b161924678804307ee0edc27e82631cf201540a0814306aa04844bf8895102a261c1ea840d024e030c02483808243010c1fb83b709fa00e41318e7906aa362c325860100aa04bc090803906fe2602097c03906fe262a090c04307ee0edc27e803904c639e405881430282362c32685af0c961804090837f1035048616384ab01c601ac0da888a81c7083421440c780aa010c01c895f0d621acc4ae876f02822234090823502860d541a7880d12c2258c07180c71b85048601c86091aaa252c6fc84f912d102f619a872c813b050444640558086027405e80548203050c0214055813a01540808042813b027402a8043076e0fdc01c81111ab60484396880d06ae108c3068601121201aa090c0430072027427c81c482070a14021410194921f9205ec13f148d027602a893f008501d671d804280ab015402181410efa01d43bb803900860fdc27c80bd0ed901d63b6805504e201d43b780e5044a1df402a812f059a0de402180390eae1dd4206835d013a030c4ee8312813b0be4082810107420cf415f850080eb01541bc804300721df40ba875705ba1dc416d877480ab00e402a87450222356c767876f0ee2362c325860106fe1df202ac055008600e41ab806b1192226a02ac04307ee00e41db8357084618246aa81111ab63b3c214805512ba04844b44055807219841894043807201d41898055040a082427183ff043a030c02184f9040e0eaa021c075040a0824189821d01860ccc2fa85dd0422027402a8043080e07c43d28103103e263c1148994843b019c03a420580ea101c102890d10350816102889b027a0272102c205030e01d418981111b12356c681881b12d2156c4bc420580ea010c4d38039040a206c10e889b0222356c6818969066a25e210ec09d00ea08142da421180ea01541dc83c5078e061c102881a813b084403a8407000600e46ac809c84231e9403a4171866a1dc20b5c0031b75010e03a884f080e34442b88839030e01541898003007213bc0b5880f12f2010c02e806a80eb1dec03a89770072084440c8313043a259c4cf83c90ab613943fe89e9030e22643168d230b6205c210ec211103235dc22f421180ea25dc01c82111132353c6bb8107030e259c4d18d8b0c92352c1b28312842301d44bb8039133e0c4c3fe8967120a061c1b286391aaa3b9c02689a280eb01d440c8ecf1132096c08b80391c262624068899e80eb096c10889a304ee04f403a88988423267c27c8313133e00e41c7862d19e2181c0c380f908bd083e1fd8eda841b06d40354209900a061a102c0031b09080620380031ab1061e0c389970402267401c80551332081444b8d031b1235dc4ba881712ca1474103c48300d508160c38997133200e406887a50a0908060c389971b72213c44b83f1102d061e0c38557112e3b3c1d48816830f25d40dd81870286205a0c3c557112e34d412e80391aee10a40838965133a362c0dc864b1ada01ac0b2818683ff0d5c640831283f3292c53041ef83de2b540d18b5883df067c0ce8adc83bb2bb4584817f162107466138cd703422d420e3c223043e248a036c06d03ba071c5c441c587ee179a0e0c3c904460ab20bbc1770c6506c63f5858b146906be6e6840282fb307464f817d159906b61108ccc830f08540fc417b87f20fdc2824177828218ba0bac9fb0aad05ce0a088c682e3030c0f7416d8e661cdc16c873482d7095433f41678a722b3a0a5ca0913fd04ee05b80b115bd04ae03f82c91109042627c85230aca138c10689c281f3102c66e40f589f627a4135837a81db099c3a340eb895a355a01ec8f90ad600f2062c2931929028620f8a09140a159c5034025883e39cc01240958382113a049c28300e90246594851116a1022e26c8c94810f25cc4b882c712dd01d617480a10f9d00361cf800c8087088c0214057868a015a036c1db02cd019e0018122805f158c017405981c2184a029cb1703422f7a028c26304ce2082023c10d008d01362b78248808f09944264041893a2d32006c39d021233a467e40038006344427785731b721e9420f83690146003418980390b660c1c04e8b85011e140a006c57300060da423b83431a2213bc6dc825b1b42377c3d2841f04a200340dd862f009a011c02987370e62010439480510e65014e023849d03760ff431780c50d2e351c31f854507ba14941c687a0808f18bc02387dc809b028c39a874d0f461efc04a878704462dac132828916f9003600183691b7215cc051847706863444277825b1b42377c3d28059010200340958053009a1274033884510d6218c292810d1c12024452681fe80cf15cc6ef8da10006344423b83430102096c095849d0f4a01346dc805306de01d427383151082212c292810d03fd))) (q (q (ReplayFast.packedGroup 6 0x66224814d0036002421c8153003201047438517039d0106224814d0872054c14d8118803300040a88153009a091c02f814d005e00640208043087e2f8c0ca84cb04550066005815102a6091c2248445029a006c0048017029e10e402486c100320a6c21e81690daa07d40fb4019805e05440a784810031017e12c82530de1013602f80010892053421c815305260a3c02681e904b2094c279871d0de216542028683027e1a8202fc449029a10e40a9828f03d213cc1498e86809b05340a9802f181a31f40e4828f018901260a88153048e053c63b8c43185a0694360404380820004129815102a6091c0a6801b001208c421e8c010536075400c851717690106000825302a2053400d800902a6310c5e981c903aa31345cd829b087e145c017401d9a0e33a40248188803300bc65640139b1619242e282630002094c0dc80130466042c0c284f08027094c11b400b8032002c0208ec10026017c0354019802601041508389083e010a009c0411d7a0e942058443088e03e46b285330c29002e2b1804d00160104150871f0cde0e2427b400b8ac601940058443088e007422582a3003210dc00980870ad6024c08e800115061134335870109521fec040849d0dd6298c03640939d820102043c0010ac601940058443088e007422582a3003210dc009804d0e36159c3928a83089a19b438184a90ff6020424e8a630dde01b65898185045d0106032804106c611dc020806506c6131429e404d82de0192020c05f008219ac026871b013e0004223843709d6110c38084a90b71013638f8001093a017c3804041812601340008447086e13ac032800b08860a8c0208a830ade12a4687862b03a101060008447086e13ac032800b054a110c020899306c2017c254806d0e06141426284e31a1e0742020c05f0082000422184370952026415087150e06021c3364099813206ec1f9866681332f641fd83570846182c6a580990a0a1c1c2718d7f0f160daa04cc0010c561782020c001088e10dc27584430cca1bf4146805f09521bd404080408127013438b872300ca110c21b805f09521c1403683610eae1bfa036c2a10a7a13140fd405f80ca0a84152835d081a0c72026c001088e10dc275806505420a9403680930e461c5c08e856900be056c382866f0dfe0204154804d0a7d024e000806505420a9422182a3086e15ac2b387150e4a056c541866d0dfa1c0c254808781022cea036c065054a0a8c38d87130e3e027c08e815b15060f0c33586fb0e020d0c0a4406b8e360c6c34e405f80ca0a8c541872680ab09d46c1404d89a20f0a021c6530caa0ad433940398182000601c8001008635dc026878112da050c40f8ecf12fa01b44d3404d807235dc02181070626013402a8143101a03bc4074055807235dc026831300861dbc3b883f50ef9013602a80398002010c20f803900be05043c0877d078201343b88de7062606dc035876f0432037407a8d1c80d70004021805f02821e04026877104ee045c12d852d049a040c20c80bb05010136021805f02821df4000878102060c4c1fa804d0edd017e021889b00be2234035888f00db0fd4189406b9136017c44684fb0432010c3a283131a7a0d541ab834f010d017e000889f009a040a02ac25b012501261598e428077088c27286228003010c01d8143027e00040c3840b00721d140888d5b19ba05c43b7403b8076010c524803b0002061c20580430fca04446ad880d10163374136880f062606bc40d403b8002061c02180391a9e24142ca803b028222344478d8b0c92193c6a5838b0092224c15781ff1121012663f84df008600e41fc8aad062500ee0008187120a1dbc00081870b2a241402489db01ba1dc408680390ee2362c3258d6d09fa00040c380cd18fe102c01d8d2b037208dc0fe825100d9012600081871a9e1d12000c0010092015402181410ee500060248001008600e402f822501ca0f54082806b018605043be84f9044232ba02fc05f0092010c01c831301322dfc0a340998a46139c1db83f70c92192c6788d4b0c020f340f5854080ef13e41db8527021a09a477386490c9617146788601079a147c0f58df680eb35545bf405f80ea01260008d770086226c27c804904b6223c18981ad00d501260008d7700aa224444d8745008601243058cf1013a010c11280e507aa041406183cc809335dc3a286890d16010c01c823502860d541a787e51126225411280e507aa103467680770251000602f86091aaa012401c80990002017c3048d55009200e41898661111502760a187e480030c4c0008ecf00be18246aa804900721984405804900be183430080430c6e172402140998b7a0c4a02fc00113ce010c01c805f028604fc000825b022e0edc3a287751cce09d467785470eee026404a405f8072010c11a800100aa017c04e8ecf0e8a01241378055000200e4021823500be0124035877d04360f4c189409d80aa000401c8043046a1cb402fc117008605041aa834f010e3b3c33b86751022204c02f8814810f045c44a868911221a2c02f889280931dbc000804300922034767809c809304043b7400180aa010c01c80c709fa00044b787710282223c05e89730b0a03541aa8971010e33b4255808d0aaa19342d780e30091035602183b70072083c18940bd89fa010c1db83f700720d3c05e826d01d5) (ReplayFast.packedGroup 6 0x5cc500407587da07a2038c0b1016e006a02dc1a1034602cc54f404b981e2cdc0ce8ca68093028c149829b053200042b9856f0996131426784d30132012404084b907a2016c04d87d50a2a144404b81230096030c677833f1d3604ac066817b09de03941c0813b0bde1dac3b480750e85016e00084b9010201240bc817f014e079c08d807103de03440588bcd181e016c04281310366027c3a3407198122d5c6008071016903460f781a301622bf457a80b5865a02d2053c081097205fc0c18a8702c2068c55140a3853203da048c407012205aa04fc27f0271025e2068e130123185c08a818880c701140314081813e19c202ecbd116120674626405b969633040ce8c1e80372b5c56a819115b500362b98ddb0006006c000840708ee13442668617024601740068e4900b501be0378b471646143c5a4406f8122143420a405d81fa03d202dc08b01d6068c0cb85c68037040440284270ae6000c100832f03e211dc014805d00de134400d80a30102025c02d8483152901be02e8573100a00a423b81f1065e080408084270006029c00dc4cd0146006c198806f03e6138c5bb8b830a722e12053c05d03e208042138853027a234a02ec57308ee133400087a50ae6109c402810104020cbc0f88ce308ee0d0c0dd81030052000c45b80d1014e041439f890700ba2b12082c48309c6006c02e816c814f00043d28573084e0404100832f03e220140148ce308ee0d0c0dd810301a2000c10987b509c6029c66187b704ae0ac43d040d181a21ed424e87ae81a3000c20f80d10e6a1f0402e801a81a3120c1b7849d0e7e1f2c3aa805d05b2035c06885090735040e1b7841f0e561d743b0875f0e860aa41fe80d701a2040c24e876882070b1417a85d90a1600fa080c80509dd03fe23484a881fb00b425c8513013f027c592819d17f503d601684b91d16144c33440eb81d62c240cc8b2481d703ac0cc8b450a262d3a075cb110a262c5a073c04d162d022e04584d9191a143464940ad87a233a46928188812b07bc07f400782ba057c0038d1480ab35dc0888cdd04ea0154161809480ef15a403b4083810600e2053c3ff021100fe208803e8133132c01c4097812e0bf45224081815a202200dc4990036059c569401b8a6e14ec5684019813a00640e680e7042601b403e801a8017002400540198032039c5f784bf04260554004828b00162fbc10984bf053211d4287800300fa2fac29a8877147e085c09f89f11aee23da005c0fd001631fc049401981ce084c040801915362fbc25f800304260a6423a80b90a1e10843eb40818132039c54d821316aa0204053821309a2134c5f48c6f03061d9a04cc00101d601e425f821302aa02641e88531023d03ae109807d160d039e00081c903c6084c04081a100fa321204ec09d03c60724536409d94be07345284081810203aa03ec1e900020a64264807d0392055c637809a80fb07a426684c1053211d4145800301ce006403e81cd0a1e2f9404d854d0842087c10a89eb148234e4438407d83d202740aa8a5f02022f7468b807d01e904060f4800305160a646088475099213042668c1b01ce006428981a90842272a07cca7703ae295207ac603047a047a077ca5914d2072453740eb95de073457f40e797da073461240e58a0a06ec1aa8349145d038e1ba809c819303245c78c1703ca2fda064c0c9177e078c5d640c983c207b464d409382ee024a008c0110e61007e064801e80c30ffc69b4057919a015c2f4853500c1037e66581ba81bb2c7c57481d916a1036e0c98aae81b300bc62e406d80da2f3c5ee81cd17a103560c98080818f2c640c98be080b3200402c40c581ce063c0de4025804a0ada060c7fb0966063202cc1c71075002e0058058817b002c23540bb801604b200fc00b003d020e000829900a7161c2e7819500a500ee27c852304b200ea024c0830092067c0d18af6815305f4054817f03022aca054caa517fd0286050814a813f067c0d18af0813b02645298a7303ae299204cc0990a52297204cc1c903c629aa049c0030361021e0408aef15fe0734578408181022c9c0eb8b18810307240f18b1c80e7309c0c98b5080db01b462881c9189101b60f181d7188101ae21081a90a9d017e149828b00be0002032cbdb033a2c5202fc05f009b01340c8868c809b30340cb8b00805b00b46068b010346308a016c04d005a3312026c19f0099017e149828b00022c5c5ef819d10e901360ce8b4e809330540ce8b408087010c0248c7103b23282024c04303ca072c642404397822e940e68bae80832e1c5c8819b15c1006e610819b15fd00665f38c17039a2fda00bc29508e9004663f81ba8013006414c8e830016111400d80190516002400b843908920a540b48003000205340a9801102aa11d40208043095213241c38eb100e6012435786ab0ad61aa2024c14d029e085417540438032002c0a6829502a6111400d828b0012005c21c844902d200040a8825b008501060a68019052a054c0aa828b000602a469a825b0081010e58384b5085a07d40e681c90daa08c45ee40418016111400d8009002e10e42248169000205440a681530086132458384b5085a07d40204043829a054c23a80430de21ba42b586ec8087002c222801b0012005c21c844902d205440a980410372311463786cc80831a3c36d81410cbd)) (q (ReplayFast.packedGroup 6 0x2c0028079014602540048de70066009c047801a8013000c01c8949000e04a42058091009200b40a8823f0012012c21a81310176006a005c00308160244024818d01821104019800b017e0024065802500aa0042005c00312020a3c03a4009800602fc11f804d0131001e1f383eb022e02b2001c009002a0124000829500063a242d38a17001e001a001c25b052a00240008e610016005400180a1004e285c307818501e60092003c0070085004609e801a80130a54000828b003e00240088021002a01242168b070032072c0e481f50082015c0078058803f0024145802104b6005400f8d771a6a10b412f8215043e20fc02888308043005425a401f84b60a2c00f401184b60a2c0628011003f002c00a800300fe009c050801b02ae06141328bd480230a2c024800f09b5002614584c9099a130402480170012013c00580150006096c0088157003e077457a8af700d62bf200fc157001600540018027006602840c280b717ad0046005800300fd002e00a80090092002c000801f0052020c00b829505161324266804f0152004401580208053169c000825b002a05740af8a39008d007e14a803100922d4400f8a17005100c62d3801e8057002c00a80490166036a00fc29500922ca400a8b0103c607245a88b1f09ba014c000400b8002398400a804900a60a5402f8017003e1484015800b00d20e1c01a402b802a012402e401f8092398400a8053002e129c14a84cd03f20bfc01584ef006200241c18409070a13b418e84d505f6018c022801e8057012426e842e8053012457481e51651005612d8d07052a0a2c0b180290316062467480150866110403d820b021e22840774029805200560c581890882005411d4029852a058c071815500c2341c674811e803700f415e400d8092377c000800d04a6096400d82271aee000c20386171cbd006e0248477080e00fc000800d04a6096400184d1020201bc30b8a04801b006c001826100923a1c277803b000601240008e87001a026c0ab8af3180e302c317802900b5006e024802b00ce00dc00d402b80560024218843500c900ae024802b1d0e101c21584ef09a211c2015ce87080e109400188b7057200aa032c0bd002d011e0248e89142e011a027c4a70175004e12c82530025010e027852b0336010a00ecd3b083a1d8c00e4021816602dc010401f819e007a027c04f0495018604e80f914cd013e0278b1d03962c9a027c1e503b22c62023c04f008d00ae001802a80bb01cc6344057819a13ba025c04b00ae068c0cf8af480af03a4600404f81ba066c66b8c8703b22f0a023cc4b173e0764634401180221daa01fca1700cd00ee3d280168037145c089816a802726f43d5808f118d004612d804f04a200fc20980470022149c0098269021a08dc3cf83fb027e1cbc00d86390c8202946aa838b1b2e154c1cc8391072612ac099846107c20234196834305e60cfc3cb4013808e004c02b872f009e1e7c000803b0f39015e02380130e9200440278d3504ba1e7c0d7879c80270044128803f066a362c11b864907b2352c00987290eaa006e128801b1cfd004e008803f00260044131803f066a013c39e81af0e7d004602b8731002201743a54011808e1e54137801080bb34d412e80118f56015c0238795009e094401f8dc50c92352c1b584df09d2004202bc0f10002015c3d54047809e35dc02387ab0eaa1f7403b813f0376241439f40479aee000402381bb120a013c02b805d04d204fc0d7873c80bb013c394803b0ea5015e027873100761ea2023cd7704a200fc27480610c723554023805704d203b202bc74b0f0a2dfc3d4404789d200fc12880610c7235542e18d770002368c3d48753008e1e3a027c00304a200fc3ec804f037613a403086391aaa096c3d38d8b0f3635dc3a88ee70fad013e12d8003009e1cec01f87d90f4e0cd43cd8d770ea209a40e087d6809f000c01f840b0fb20f3c066825b024e1e9c3a88551120a1e6a01fc04f0002158c2a480331b42376c3d284070402387400683b507961efc3a987c90e7a1ecc3ee81bb0802127415480d700ae0dbc2a5803e809f158c2a48ddf0065006e1b280de802f005c249801b0c06096c027805d1a2612a4232809680bb012400b8603009e096c14e404f802e345c00a80050c06045c12d828f024604a40278d130816013666d822501a5006e00b849301fd005e2f9801b1d12344c266828b052a096c0018049002e0d2c06288b3038606fc20585210192090c0078093027600ca00bc28b052a000c024800100da01f400b808701aa17040638bf7016e08c421087a6803702ac0268001053e048c02484c1099a11dc587809f014e1084689808502520f9400d8065017202dc5448aed01f6076c02e406580021f6412b824f0f4d006e5878065067e01c43e3832d003606745a940858222045c042404d800201240268089098213340328477161e027c2108191032e074c0d381ab15d6006c05785aa811300040588089032e022a058c7db0092000402684c1099a019423b8b0f0352027c210822d1371022e0448b0d03222bd2037c08b00de067417780b1184e144c60d40b18a22143c60e40a384ea0b0a032c65b00ca065c05140a7809a039c5ef819d01b1028e0c88afc813f01240114085810a000204cc0490539025e03a81de810b096412980818f56) (q (ReplayFast.packedGroup 2 0x204001800f001621240008d770852370c0708d3513b214bc4958eb502ca08541478b02801f002c0a187aa8017000c0008253013d00260018e12800f000c07b40058006048c0018039000a062403d816b000600e40028d3b012a062403d8049005a00bc00e8012800b000c01c8949000e012401680910252) (ReplayFast.packedGroup 1 0xd0006045c00380010012001426b8e188013002400b4003800601240058001004609641298a0080170124005800300020964011400b8016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19131 : (runProg 6 (evenMask 217) (s19131,get4 s19131 0) p19131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h70 h78 h88 h90 h96 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u96 (R u88 Z1236 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1242 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1245 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1247 88) 96) 120)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s19131 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4940 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1388,(R Z5745 u126 126),Z1388,Z1388⟩,⟨(R u45 Z2337 45),Z7453,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3722⟩,⟨⟨Z263,(R Z5199 u84 84),Z263,Z263⟩,⟨Z1611,Z6600,Z1611,Z1611⟩,⟨Z2628,Z7725,Z2628,Z2628⟩,(R Z4112 u124 124)⟩,⟨⟨(R Z612 u80 80),(R (R Z5316 u84 84) u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1943,(R Z6945 u70 70),Z1943,Z1943⟩,(R u107 Z3041 107),Z4632⟩,⟨⟨Z1005,(R (R Z5478 u86 86) u124 124),Z1005,Z1005⟩,⟨Z2178,Z7161,Z2178,Z2178⟩,Z3378,(R (R Z4812 u72 72) u86 86)⟩⟩,⟨⟨⟨Z35,(R Z4967 u87 87),Z35,Z35⟩,⟨(R u26 Z1428 26),(R Z5825 u124 124),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u16 Z2455 16),Z7484,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3816⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5223 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6787,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2756 u56 56),Z7764,(R Z2756 u56 56),(R Z2756 u56 56)⟩,(R Z4246 u126 126)⟩,⟨⟨(R u78 Z716 78),(R Z5352 u84 84),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R Z1993 u70 70),(R Z6992 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z3105,Z4708⟩,⟨⟨Z1114,(R (R Z5501 u86 86) u126 126),Z1114,Z1114⟩,⟨(R u107 Z2228 107),Z7238,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3491,(R Z4850 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5003,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1504,(R Z5867 u124 124),Z1504,Z1504⟩,⟨(R u113 Z2515 113),Z7578,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3878⟩,⟨⟨(R u65 Z446 65),Z5260,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1782,Z6862,Z1782,Z1782⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7791,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,(R Z4378 u87 87)⟩,⟨⟨(R u16 Z786 16),(R (R Z5410 u84 84) u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z2048,(R Z7023 u70 70),Z2048,Z2048⟩,Z3181,(R Z4750 u72 72)⟩,⟨⟨(R Z1304 u90 90),(R Z5561 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2248 43),Z7288,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3579,(R (R Z4881 u72 72) u126 126)⟩⟩,⟨⟨⟨Z176,Z5035,Z176,Z176⟩,⟨Z1584,Z6348,Z1584,Z1584⟩,⟨(R u113 Z2551 113),Z7611,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z4004 u72 72)⟩,⟨⟨(R u107 Z545 107),Z5291,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1876,(R Z6902 u70 70),Z1876,Z1876⟩,Z2947,(R Z4506 u126 126)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5446 u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u120 Z2081 120),Z7128,(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z3263,(R (R Z4792 u72 72) u84 84)⟩,⟨⟨(R u26 Z1321 26),Z5682,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 Z2312 45),Z7434,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3672,(R (R Z4903 u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4950 u84 84) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1399,(R Z5752 u126 126),Z1399,Z1399⟩,⟨(R u109 Z2360 109),Z7458,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3758⟩,⟨⟨(R Z272 u14 14),(R (R Z5206 u84 84) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u96 Z1652 96),(R Z6718 u70 70),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2651 u56 56),Z7732,(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R Z4194 u86 86)⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5324 u84 84) u86 86) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1956,(R Z6961 u70 70),Z1956,Z1956⟩,Z3053,Z4652⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R Z5483 u86 86),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z2203,Z7191,Z2203,Z2203⟩,Z3433,(R (R Z4819 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4974 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1466,(R Z5830 u126 126),Z1466,Z1466⟩,⟨(R Z2484 u80 80),Z7491,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3854⟩,⟨⟨(R u16 Z355 16),(R Z5229 u87 87),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1742,Z6808,Z1742,Z1742⟩,⟨(R (R Z2785 u86 86) u126 126),Z7773,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,(R Z4294 u84 84)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z5370 u84 84) u124 124),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1997,(R Z7000 u70 70),Z1997,Z1997⟩,(R u109 Z3143 109),(R Z4734 u72 72)⟩,⟨⟨Z1163,(R (R Z5508 u86 86) u126 126),Z1163,Z1163⟩,⟨(R u107 Z2234 107),Z7247,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3500,(R (R Z4856 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5010 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1514,(R Z6088 u70 70),Z1514,Z1514⟩,⟨(R u113 Z2519 113),Z7586,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3882⟩,⟨⟨Z489,Z5267,Z489,Z489⟩,⟨(R u107 Z1818 107),Z6870,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7796,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,(R Z4400 u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5417 u84 84) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2053,(R Z7030 u70 70),Z2053,Z2053⟩,Z3211,(R Z4772 u72 72)⟩,⟨⟨(R u26 Z1309 26),(R (R Z5575 u87 87) u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2252 43),Z7401,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3613,(R (R Z4886 u72 72) u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z5042,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1588,Z6504,Z1588,Z1588⟩,⟨(R u113 Z2555 113),Z7632,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4024 u72 72)⟩,⟨⟨(R u107 Z554 107),Z5298,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1884,(R Z6916 u70 70),Z1884,Z1884⟩,(R u26 Z2965 26),Z4534⟩,⟨⟨Z982,(R (R Z5451 u86 86) u124 124),Z982,Z982⟩,⟨(R u120 Z2089 120),Z7133,(R u120 Z2089 120),(R u120 Z2089 120)⟩,Z3270,(R (R (R Z4797 u72 72) u84 84) u126 126)⟩,⟨⟨(R u26 Z1325 26),Z5693,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 Z2323 109),Z7439,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3682,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4957 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1411,(R Z5805 u126 126),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7466,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3763⟩,⟨⟨Z309,(R Z5213 u86 86),Z309,Z309⟩,⟨(R u96 Z1658 96),Z6740,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2694 49),Z7738,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4208⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5329 u84 84) u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1965,(R Z6966 u70 70),Z1965,Z1965⟩,Z3067,Z4672⟩,⟨⟨Z1100,(R (R Z5491 u86 86) u124 124),Z1100,Z1100⟩,⟨(R u43 Z2213 43),Z7198,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3460,(R (R (R Z4824 u72 72) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4991,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1477,Z5842,Z1477,Z1477⟩,⟨(R u113 Z2506 113),Z7520,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3861⟩,⟨⟨(R u16 Z362 16),Z5247,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1769,Z6839,Z1769,Z1769⟩,⟨(R Z2810 u56 56),Z7781,(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z4322 u86 86)⟩,⟨⟨(R u16 Z732 16),(R (R Z5387 u84 84) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z2018,(R Z7005 u70 70),Z2018,Z2018⟩,(R u109 Z3151 109),(R Z4740 u72 72)⟩,⟨⟨Z1167,(R (R Z5530 u87 87) u126 126),Z1167,Z1167⟩,⟨(R u107 Z2240 107),Z7255,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3564,(R Z4870 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5026 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1519,Z6308,Z1519,Z1519⟩,⟨(R u49 Z2523 49),Z7595,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3886⟩,⟨⟨(R u78 Z503 78),(R Z5282 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1849,Z6880,Z1849,Z1849⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7829,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩,(R (R Z4416 u87 87) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5423 u86 86) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2060,(R Z7036 u70 70),Z2060,Z2060⟩,Z3234,(R Z4779 u72 72)⟩,⟨⟨(R u26 Z1313 26),(R (R (R Z5584 u87 87) u124 124) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2273 107),Z7413,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3635,(R (R Z4891 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5048 u124 124),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1592,Z6561,Z1592,Z1592⟩,⟨Z2574,Z7693,Z2574,Z2574⟩,(R Z4048 u72 72)⟩,⟨⟨Z565,(R Z5304 u124 124),Z565,Z565⟩,⟨Z1889,(R Z6936 u70 70),Z1889,Z1889⟩,(R (R Z2996 u90 90) u124 124),(R Z4546 u126 126)⟩,⟨⟨(R Z988 u87 87),(R Z5456 u86 86),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7139,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u96 Z3300 96),(R (R Z4802 u72 72) u86 86)⟩,⟨⟨(R u26 Z1333 26),(R (R Z5705 u124 124) u126 126),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u109 Z2327 109),Z7443,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3708,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4961 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1417 26),(R (R Z5814 u124 124) u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7479,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3799⟩,⟨⟨Z341,(R Z5217 u86 86),Z341,Z341⟩,⟨(R u96 (R u88 Z1666 88) 96),Z6758,(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,⟨(R u113 Z2726 113),Z7747,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4228⟩,⟨⟨(R u109 Z657 109),(R (R Z5335 u84 84) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1980,(R Z6982 u70 70),Z1980,Z1980⟩,Z3074,Z4692⟩,⟨⟨Z1104,(R (R Z5496 u86 86) u124 124),Z1104,Z1104⟩,⟨(R u43 Z2224 43),Z7217,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3465,(R Z4843 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4997,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1490,Z5856,Z1490,Z1490⟩,⟨(R u113 Z2510 113),Z7534,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3873⟩,⟨⟨(R u16 Z371 16),Z5253,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1776,Z6852,Z1776,Z1776⟩,⟨(R u120 Z2819 120),Z7787,(R u120 Z2819 120),(R u120 Z2819 120)⟩,(R (R Z4358 u86 86) u124 124)⟩,⟨⟨(R Z774 u80 80),(R Z5396 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z2032,(R Z7017 u70 70),Z2032,Z2032⟩,Z3173,(R Z4745 u72 72)⟩,⟨⟨(R u26 Z1255 26),(R Z5537 u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2244 43),Z7264,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3572,(R Z4876 u72 72)⟩⟩,⟨⟨⟨Z159,Z5030,Z159,Z159⟩,⟨(R u26 Z1537 26),Z6320,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u49 Z2529 49),Z7601,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z3991 u72 72) u86 86)⟩,⟨⟨(R u43 Z522 43),Z5286,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1858,(R Z6891 u70 70),Z1858,Z1858⟩,(R u113 Z2928 113),Z4488⟩,⟨⟨(R u26 Z897 26),(R (R (R Z5428 u86 86) u87 87) u124 124),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨Z2076,Z7078,Z2076,Z2076⟩,Z3258,(R (R (R Z4784 u72 72) u84 84) u86 86)⟩,⟨⟨(R u26 Z1317 26),(R Z5661 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2301 45),Z7419,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3653,(R (R Z4896 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5055 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1604 96),Z6588,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2605 113),Z7701,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4068 u87 87)⟩,⟨⟨Z589,(R Z5311 u124 124),Z589,Z589⟩,⟨(R u109 Z1918 109),(R Z6941 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u43 Z3005 43),Z4600⟩,⟨⟨Z998,(R (R Z5461 u86 86) u124 124),Z998,Z998⟩,⟨Z2155,Z7144,Z2155,Z2155⟩,Z3339,(R (R Z4807 u72 72) u86 86)⟩,⟨⟨Z1381,Z5731,Z1381,Z1381⟩,⟨(R u45 Z2331 45),Z7448,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3715,(R Z4935 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4946 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1389,Z5746,Z1389,Z1389⟩,⟨(R u109 Z2356 109),Z7455,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3733⟩,⟨⟨(R Z268 u14 14),(R Z5201 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1614,Z6625,Z1614,Z1614⟩,⟨Z2648,Z7726,Z2648,Z2648⟩,(R Z4114 u126 126)⟩,⟨⟨(R Z613 u80 80),(R (R Z5319 u84 84) u86 86),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1944,(R Z6949 u70 70),Z1944,Z1944⟩,(R u107 Z3042 107),(R Z4640 u124 124)⟩,⟨⟨Z1009,(R (R Z5479 u86 86) u126 126),Z1009,Z1009⟩,⟨Z2197,Z7168,Z2197,Z2197⟩,Z3380,(R (R Z4814 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4968 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1429 26),(R Z5826 u126 126),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨Z2456,Z7485,Z2456,Z2456⟩,Z3818⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z5224 u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6789,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2757 u56 56),Z7765,(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4248 u126 126)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z5360 u84 84) u124 124),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R Z1994 u70 70),(R Z6996 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u45 Z3108 45),(R (R Z4724 u124 124) u126 126)⟩,⟨⟨Z1115,(R Z5502 u86 86),Z1115,Z1115⟩,⟨(R u107 Z2229 107),Z7239,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3495,(R Z4851 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5004,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1506,(R Z5868 u126 126),Z1506,Z1506⟩,⟨(R u113 Z2516 113),Z7579,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3879⟩,⟨⟨Z459,Z5262,Z459,Z459⟩,⟨Z1784,Z6863,Z1784,Z1784⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7792,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,(R Z4388 u87 87)⟩,⟨⟨(R u16 Z795 16),(R Z5411 u84 84),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z2049,(R Z7026 u70 70),Z2049,Z2049⟩,Z3182,(R (R Z4768 u72 72) u84 84)⟩,⟨⟨(R Z1305 u90 90),(R (R Z5570 u87 87) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2249 43),Z7289,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3589,(R Z4882 u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5036,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1585,Z6448,Z1585,Z1585⟩,⟨(R u113 Z2552 113),Z7623,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u107 Z547 107),Z5292,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1878,(R Z6906 u70 70),Z1878,Z1878⟩,Z2958,(R Z4508 u126 126)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z5447 u86 86),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u120 Z2083 120),Z7129,(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z3264,(R (R Z4793 u72 72) u84 84)⟩,⟨⟨(R u26 Z1322 26),(R Z5684 u124 124),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 Z2315 109),Z7435,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3675,(R Z4921 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4952 u86 86) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1407,Z5789,Z1407,Z1407⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7459,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3759⟩,⟨⟨(R Z273 u14 14),(R (R Z5208 u86 86) u87 87),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u96 (R u88 Z1653 88) 96),(R Z6722 u70 70),(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7733,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,(R Z4196 u86 86)⟩,⟨⟨Z618,(R (R (R Z5325 u84 84) u86 86) u126 126),Z618,Z618⟩,⟨Z1959,(R Z6962 u70 70),Z1959,Z1959⟩,Z3057,Z4656⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(R (R Z5485 u86 86) u124 124),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z2204,Z7192,Z2204,Z2204⟩,Z3437,(R (R Z4820 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4976 u87 87) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1467,(R (R Z5835 u124 124) u126 126),Z1467,Z1467⟩,⟨(R Z2485 u80 80),Z7492,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3858⟩,⟨⟨Z357,(R Z5230 u87 87),Z357,Z357⟩,⟨Z1754,Z6809,Z1754,Z1754⟩,⟨Z2787,Z7774,Z2787,Z2787⟩,(R (R Z4302 u84 84) u124 124)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5371 u84 84) u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z2003,(R Z7001 u70 70),Z2003,Z2003⟩,(R u109 Z3145 109),(R (R Z4735 u72 72) u84 84)⟩,⟨⟨Z1164,(R Z5521 u87 87),Z1164,Z1164⟩,⟨(R u107 Z2236 107),Z7248,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3501,(R (R Z4857 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5022,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1515,(R Z6100 u70 70),Z1515,Z1515⟩,⟨(R u113 Z2520 113),Z7587,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3883⟩,⟨⟨(R u78 Z496 78),Z5278,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u107 Z1827 107),Z6872,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7811,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩,(R Z4404 u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5419 u86 86) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2054,(R Z7031 u70 70),Z2054,Z2054⟩,Z3216,(R Z4773 u72 72)⟩,⟨⟨(R u26 Z1310 26),(R (R Z5578 u87 87) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2269 107),Z7402,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3620,(R (R Z4887 u72 72) u126 126)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z5044 u124 124),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1589,Z6526,Z1589,Z1589⟩,⟨(R u113 Z2556 113),Z7688,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u107 Z556 107),(R Z5300 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1885,(R Z6932 u70 70),Z1885,Z1885⟩,(R (R Z2993 u124 124) u126 126),Z4536⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z5452 u86 86) u126 126),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u120 Z2092 120),Z7135,(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z3276,(R (R Z4798 u72 72) u84 84)⟩,⟨⟨(R u26 Z1326 26),(R Z5699 u124 124),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 Z2324 109),Z7440,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3683,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4958 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1413,Z5806,Z1413,Z1413⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7467,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3773⟩,⟨⟨Z310,(R Z5214 u86 86),Z310,Z310⟩,⟨(R u96 (R u88 Z1660 88) 96),Z6742,(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,⟨(R u113 Z2714 113),Z7739,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4212⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5331 u84 84) u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1967,(R Z6967 u70 70),Z1967,Z1967⟩,Z3070,Z4676⟩,⟨⟨Z1101,(R (R Z5492 u86 86) u126 126),Z1101,Z1101⟩,⟨(R u43 Z2217 43),Z7200,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3462,(R (R Z4825 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4993,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1487,(R (R Z5850 u124 124) u126 126),Z1487,Z1487⟩,⟨(R u113 Z2507 113),Z7522,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3863⟩,⟨⟨(R u16 Z364 16),Z5249,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1771,Z6847,Z1771,Z1771⟩,⟨(R u120 Z2815 120),Z7782,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z4324 u86 86)⟩,⟨⟨Z750,(R Z5392 u84 84),Z750,Z750⟩,⟨Z2020,(R Z7006 u70 70),Z2020,Z2020⟩,(R Z3153 u126 126),(R Z4742 u72 72)⟩,⟨⟨Z1168,(R Z5531 u87 87),Z1168,Z1168⟩,⟨(R u107 Z2241 107),Z7256,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3566,(R (R Z4873 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5027 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1524 26),Z6310,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2525 49),Z7597,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3976 u72 72)⟩,⟨⟨(R Z509 u90 90),(R Z5283 u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1850,Z6883,Z1850,Z1850⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7839,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩,(R Z4420 u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5424 u86 86) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2062,Z7069,Z2062,Z2062⟩,Z3235,(R (R Z4781 u72 72) u124 124)⟩,⟨⟨(R u26 Z1314 26),(R (R Z5585 u87 87) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2275 107),Z7414,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3639,(R (R Z4892 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5049 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1599 96),Z6562,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2576 49),Z7695,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4056⟩,⟨⟨(R u16 Z576 16),(R Z5305 u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1890,(R Z6937 u70 70),Z1890,Z1890⟩,(R (R Z2997 u90 90) u126 126),Z4589⟩,⟨⟨Z991,(R Z5457 u86 86),Z991,Z991⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7140,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u120 (R u96 Z3310 96) 120),(R (R Z4804 u72 72) u86 86)⟩,⟨⟨Z1360,Z5726,Z1360,Z1360⟩,⟨(R u109 Z2328 109),Z7444,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3710,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4963 u86 86) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1422,(R Z5816 u126 126),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7481,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3800⟩,⟨⟨Z344,(R (R Z5219 u86 86) u124 124),Z344,Z344⟩,⟨(R u96 (R u88 Z1669 88) 96),Z6782,(R u96 (R u88 Z1669 88) 96),(R u96 (R u88 Z1669 88) 96)⟩,⟨Z2734,Z7757,Z2734,Z2734⟩,Z4232⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5337 u84 84) u87 87) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1990,(R Z6988 u70 70),Z1990,Z1990⟩,Z3075,(R Z4700 u124 124)⟩,⟨⟨Z1105,(R (R Z5497 u86 86) u126 126),Z1105,Z1105⟩,⟨(R u43 Z2225 43),Z7218,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3471,(R Z4844 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4999 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1497,(R (R Z5860 u124 124) u126 126),Z1497,Z1497⟩,⟨(R u113 Z2511 113),Z7535,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3874⟩,⟨⟨(R u1 Z417 1),(R Z5256 u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1779,Z6853,Z1779,Z1779⟩,⟨(R u120 Z2821 120),Z7788,(R u120 Z2821 120),(R u120 Z2821 120)⟩,(R (R Z4360 u86 86) u124 124)⟩,⟨⟨(R Z775 u80 80),(R (R Z5400 u84 84) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z2043,(R Z7018 u70 70),Z2043,Z2043⟩,Z3176,(R Z4746 u72 72)⟩,⟨⟨Z1293,(R (R Z5539 u87 87) u124 124),Z1293,Z1293⟩,⟨(R u43 Z2245 43),Z7270,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3574,(R Z4877 u72 72)⟩⟩,⟨⟨⟨Z160,Z5031,Z160,Z160⟩,⟨(R u96 (R u78 Z1548 78) 96),Z6336,(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u49 Z2530 49),Z7602,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R Z3992 u72 72) u86 86)⟩,⟨⟨(R u43 Z528 43),Z5287,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1859,(R Z6892 u70 70),Z1859,Z1859⟩,(R u113 Z2934 113),Z4494⟩,⟨⟨Z906,(R (R (R Z5429 u86 86) u87 87) u126 126),Z906,Z906⟩,⟨Z2077,Z7086,Z2077,Z2077⟩,Z3260,(R (R (R Z4785 u72 72) u84 84) u87 87)⟩,⟨⟨(R u26 Z1318 26),Z5662,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u45 Z2306 45),Z7420,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3654,(R Z4897 u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5056 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1605 96),Z6597,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2614 113),Z7703,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4080⟩,⟨⟨Z605,(R Z5312 u126 126),Z605,Z605⟩,⟨(R u109 Z1925 109),(R Z6942 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u43 Z3009 43),Z4604⟩,⟨⟨Z999,(R (R Z5462 u86 86) u126 126),Z999,Z999⟩,⟨Z2175,Z7147,Z2175,Z2175⟩,Z3357,(R (R Z4808 u72 72) u86 86)⟩,⟨⟨Z1382,Z5738,Z1382,Z1382⟩,⟨(R u45 Z2332 45),Z7449,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3716,Z4936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4947 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1391,(R (R Z5750 u124 124) u126 126),Z1391,Z1391⟩,⟨(R u109 Z2357 109),Z7456,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3735⟩,⟨⟨(R Z269 u14 14),(R Z5203 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1617,Z6709,Z1617,Z1617⟩,⟨(R Z2649 u56 56),Z7728,(R Z2649 u56 56),(R Z2649 u56 56)⟩,(R Z4116 u126 126)⟩,⟨⟨(R Z614 u80 80),(R (R Z5321 u84 84) u86 86),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1953,(R Z6950 u70 70),Z1953,Z1953⟩,(R u107 Z3044 107),(R Z4644 u126 126)⟩,⟨⟨Z1044,(R Z5480 u86 86),Z1044,Z1044⟩,⟨Z2201,Z7172,Z2201,Z2201⟩,Z3390,(R (R Z4815 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4970 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1445 96),Z5827,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2482,Z7486,Z2482,Z2482⟩,Z3825⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z5226 u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6792,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u120 Z2763 120),Z7768,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z4252⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z5362 u84 84),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R Z1995 u70 70),(R Z6997 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u45 Z3115 45),(R Z4728 u124 124)⟩,⟨⟨Z1159,(R (R (R Z5506 u86 86) u124 124) u126 126),Z1159,Z1159⟩,⟨(R u107 Z2230 107),Z7244,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3496,(R Z4853 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5006,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1507,(R Z6044 u70 70),Z1507,Z1507⟩,⟨(R u113 Z2517 113),Z7580,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3880⟩,⟨⟨(R u26 Z475 26),Z5263,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u43 Z1789 43),Z6865,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7793,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩,(R Z4392 u87 87)⟩,⟨⟨(R (R u16 (R Z798 u14 14) 16) u32 32),(R (R (R Z5415 u84 84) u124 124) u126 126),(R (R u16 (R Z798 u14 14) 16) u32 32),(R (R u16 (R Z798 u14 14) 16) u32 32)⟩,⟨Z2050,(R Z7027 u70 70),Z2050,Z2050⟩,Z3183,(R (R Z4769 u72 72) u86 86)⟩,⟨⟨Z1306,(R Z5572 u87 87),Z1306,Z1306⟩,⟨(R u43 Z2250 43),Z7292,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3591,(R Z4883 u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5037,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1586,Z6494,Z1586,Z1586⟩,⟨(R u113 Z2553 113),Z7628,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4016 u72 72)⟩,⟨⟨(R u107 Z548 107),Z5293,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1879,(R Z6907 u70 70),Z1879,Z1879⟩,(R u26 Z2959 26),Z4512⟩,⟨⟨Z941,(R Z5448 u86 86),Z941,Z941⟩,⟨Z2086,Z7130,Z2086,Z2086⟩,Z3265,(R (R Z4794 u72 72) u84 84)⟩,⟨⟨(R u26 Z1323 26),Z5686,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 Z2316 109),Z7436,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3677,(R Z4922 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4954 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1408,Z5790,Z1408,Z1408⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7460,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3760⟩,⟨⟨Z300,(R Z5210 u86 86),Z300,Z300⟩,⟨(R u96 Z1655 96),(R Z6725 u70 70),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2682 49),Z7736,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4200 u87 87)⟩,⟨⟨(R u45 Z634 45),(R (R Z5326 u84 84) u86 86),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1962,(R Z6963 u70 70),Z1962,Z1962⟩,Z3063,(R Z4664 u124 124)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R Z5486 u86 86) u126 126),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2206,Z7193,Z2206,Z2206⟩,Z3439,(R (R Z4821 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4977 u87 87) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1468,(R Z5837 u126 126),Z1468,Z1468⟩,⟨(R Z2486 u80 80),Z7513,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3859⟩,⟨⟨(R u16 Z358 16),(R (R Z5233 u87 87) u126 126),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1756,Z6812,Z1756,Z1756⟩,⟨Z2807,Z7775,Z2807,Z2807⟩,(R (R Z4304 u84 84) u124 124)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z5372 u84 84),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z2006,(R Z7003 u70 70),Z2006,Z2006⟩,(R u109 Z3147 109),(R (R Z4736 u72 72) u86 86)⟩,⟨⟨Z1165,(R Z5527 u87 87),Z1165,Z1165⟩,⟨(R u107 Z2238 107),Z7251,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3517,(R Z4858 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5023,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1516,Z6161,Z1516,Z1516⟩,⟨(R u113 Z2521 113),Z7588,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3884⟩,⟨⟨(R u78 Z498 78),Z5279,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1837,Z6877,Z1837,Z1837⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7817,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩,(R (R Z4410 u87 87) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5420 u86 86) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2056,(R Z7032 u70 70),Z2056,Z2056⟩,Z3220,(R Z4776 u72 72)⟩,⟨⟨(R u26 Z1311 26),(R (R Z5579 u87 87) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2270 107),Z7407,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3632,(R Z4888 u72 72)⟩⟩,⟨⟨⟨Z194,(R Z5045 u126 126),Z194,Z194⟩,⟨Z1590,Z6528,Z1590,Z1590⟩,⟨(R u113 Z2557 113),Z7689,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R (R Z4040 u72 72) u124 124)⟩,⟨⟨(R u107 Z557 107),(R Z5301 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1886,(R Z6933 u70 70),Z1886,Z1886⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z4542 u124 124)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5453 u86 86),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R Z2097 u72 72),Z7136,(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u120 Z3298 120),(R (R (R Z4799 u72 72) u86 86) u87 87)⟩,⟨⟨(R u26 Z1327 26),(R Z5700 u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2325 109),Z7441,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3684,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4959 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1415 26),(R Z5808 u124 124),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7475,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3794⟩,⟨⟨Z320,(R Z5215 u86 86),Z320,Z320⟩,⟨(R u96 (R u88 Z1662 88) 96),Z6743,(R u96 (R u88 Z1662 88) 96),(R u96 (R u88 Z1662 88) 96)⟩,⟨(R u113 Z2720 113),Z7740,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4220⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5332 u84 84) u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1969,(R Z6968 u70 70),Z1969,Z1969⟩,Z3072,(R Z4684 u124 124)⟩,⟨⟨Z1102,(R Z5493 u86 86),Z1102,Z1102⟩,⟨(R u43 Z2222 43),Z7201,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3463,(R Z4838 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4994,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1488,(R Z5854 u124 124),Z1488,Z1488⟩,⟨(R u113 Z2508 113),Z7531,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3866⟩,⟨⟨Z366,Z5251,Z366,Z366⟩,⟨Z1772,Z6850,Z1772,Z1772⟩,⟨(R u120 Z2816 120),Z7783,(R u120 Z2816 120),(R u120 Z2816 120)⟩,(R Z4350 u86 86)⟩,⟨⟨(R Z772 u80 80),(R (R Z5394 u84 84) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z2021,(R Z7008 u70 70),Z2021,Z2021⟩,Z3169,(R Z4743 u72 72)⟩,⟨⟨(R Z1173 u24 24),(R Z5533 u87 87),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2242,Z7257,Z2242,Z2242⟩,Z3569,(R (R Z4874 u72 72) u126 126)⟩⟩,⟨⟨⟨Z141,Z5028,Z141,Z141⟩,⟨(R u26 Z1526 26),Z6312,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u49 Z2526 49),Z7599,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3984 u72 72)⟩,⟨⟨Z512,Z5284,Z512,Z512⟩,⟨Z1853,(R Z6886 u70 70),Z1853,Z1853⟩,⟨(R u113 Z2921 113),Z7845,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4470⟩,⟨⟨Z883,(R (R Z5425 u86 86) u87 87),Z883,Z883⟩,⟨Z2064,Z7071,Z2064,Z2064⟩,Z3236,(R (R Z4782 u72 72) u126 126)⟩,⟨⟨(R u26 Z1315 26),(R (R Z5586 u87 87) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2277 107),Z7415,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3641,(R Z4893 u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5050,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1601 96),Z6563,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 Z2579 49),Z7696,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4062 u86 86)⟩,⟨⟨(R u16 Z577 16),Z5306,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u45 Z1892 45),(R Z6938 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126),Z4592⟩,⟨⟨Z992,(R Z5458 u86 86),Z992,Z992⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7141,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3321,(R (R Z4805 u72 72) u86 86)⟩,⟨⟨Z1361,Z5727,Z1361,Z1361⟩,⟨Z2329,Z7445,Z2329,Z2329⟩,Z3712,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4964 u86 86) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1423,Z5817,Z1423,Z1423⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7482,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3810⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z5220 u86 86) u126 126),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u96 (R Z1674 u80 80) 96),Z6783,(R u96 (R Z1674 u80 80) 96),(R u96 (R Z1674 u80 80) 96)⟩,⟨Z2754,Z7761,Z2754,Z2754⟩,Z4236⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5338 u84 84) u87 87) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1991 u70 70),(R Z6990 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z3077,(R Z4702 u126 126)⟩,⟨⟨Z1112,(R Z5498 u86 86),Z1112,Z1112⟩,⟨(R u107 Z2226 107),Z7225,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3488,(R (R Z4846 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5000 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1501,(R Z5862 u126 126),Z1501,Z1501⟩,⟨(R u113 Z2512 113),Z7536,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3875⟩,⟨⟨(R u65 Z437 65),Z5257,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1780,Z6854,Z1780,Z1780⟩,⟨(R Z2839 u87 87),Z7789,(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R (R Z4362 u86 86) u126 126)⟩,⟨⟨(R u16 Z782 16),(R (R Z5405 u84 84) u124 124),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z2044,(R Z7020 u70 70),Z2044,Z2044⟩,Z3179,(R (R Z4748 u72 72) u124 124)⟩,⟨⟨(R Z1301 u90 90),(R (R Z5540 u87 87) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2246 43),Z7276,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3575,(R Z4878 u72 72)⟩⟩,⟨⟨⟨Z161,(R Z5033 u124 124),Z161,Z161⟩,⟨Z1572,Z6342,Z1572,Z1572⟩,⟨(R u49 Z2532 49),Z7604,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R Z3996 u72 72) u87 87)⟩,⟨⟨(R u43 Z531 43),(R Z5289 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1862,(R Z6897 u70 70),Z1862,Z1862⟩,(R u113 Z2937 113),Z4496⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R Z5443 u86 86),(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨(R u120 Z2078 120),Z7087,(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z3261,(R (R Z4790 u72 72) u84 84)⟩,⟨⟨(R u26 Z1319 26),Z5675,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u45 Z2309 45),Z7421,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3656,(R (R (R Z4901 u72 72) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5193 u84 84) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1608 96),Z6598,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2616 113),Z7704,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4096⟩,⟨⟨Z606,(R (R (R Z5313 u84 84) u86 86) u87 87),Z606,Z606⟩,⟨(R u109 Z1930 109),(R Z6943 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u43 Z3018 43),(R Z4612 u124 124)⟩,⟨⟨Z1003,(R Z5463 u86 86),Z1003,Z1003⟩,⟨Z2176,Z7150,Z2176,Z2176⟩,Z3372,(R (R (R Z4810 u72 72) u86 86) u124 124)⟩,⟨⟨Z1383,Z5742,Z1383,Z1383⟩,⟨(R u45 Z2334 45),Z7451,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3719,(R (R Z4937 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4949 u84 84) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1394,(R Z5751 u124 124),Z1394,Z1394⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7457,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3756⟩,⟨⟨Z270,(R (R Z5205 u84 84) u124 124),Z270,Z270⟩,⟨(R Z1624 u87 87),(R Z6716 u70 70),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R Z2650 u56 56),Z7729,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z4120⟩,⟨⟨(R Z616 u80 80),(R (R Z5322 u84 84) u86 86),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1955,(R Z6960 u70 70),Z1955,Z1955⟩,(R u107 Z3045 107),Z4648⟩,⟨⟨Z1065,(R Z5481 u86 86),Z1065,Z1065⟩,⟨Z2202,Z7189,Z2202,Z2202⟩,Z3432,(R (R Z4818 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4971 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1463 u84 84) u90 90) u124 124),(R Z5829 u124 124),(R (R (R Z1463 u84 84) u90 90) u124 124),(R (R (R Z1463 u84 84) u90 90) u124 124)⟩,⟨(R Z2483 u80 80),Z7488,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3830⟩,⟨⟨Z354,(R Z5227 u87 87),Z354,Z354⟩,⟨Z1731,Z6797,Z1731,Z1731⟩,⟨(R u120 Z2772 120),Z7772,(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R Z4288 u84 84)⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5368 u84 84),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1996,(R Z6999 u70 70),Z1996,Z1996⟩,(R u45 Z3121 45),(R Z4732 u126 126)⟩,⟨⟨Z1161,(R (R Z5507 u86 86) u124 124),Z1161,Z1161⟩,⟨(R u107 Z2233 107),Z7246,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3498,(R Z4854 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5007,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1513,(R Z6068 u70 70),Z1513,Z1513⟩,⟨(R u113 Z2518 113),Z7584,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3881⟩,⟨⟨(R u78 Z486 78),(R Z5266 u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u107 Z1815 107),Z6867,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7795,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩,(R Z4396 u87 87)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5416 u84 84) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2051,(R Z7029 u70 70),Z2051,Z2051⟩,Z3184,(R (R Z4770 u72 72) u87 87)⟩,⟨⟨(R u26 Z1308 26),(R (R Z5574 u87 87) u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2251 43),Z7400,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3596,(R Z4884 u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5040 u126 126),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1587,Z6496,Z1587,Z1587⟩,⟨(R u113 Z2554 113),Z7629,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4020 u72 72)⟩,⟨⟨(R u107 Z551 107),(R Z5296 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1882,(R Z6915 u70 70),Z1882,Z1882⟩,(R u26 Z2962 26),Z4528⟩,⟨⟨Z959,(R Z5449 u86 86),Z959,Z959⟩,⟨(R u120 Z2087 120),Z7131,(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z3267,(R (R (R Z4796 u72 72) u84 84) u124 124)⟩,⟨⟨(R u26 Z1324 26),Z5688,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 Z2317 109),Z7438,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3680,(R Z4923 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4955 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1409,Z5801,Z1409,Z1409⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7464,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3762⟩,⟨⟨Z308,(R Z5211 u86 86),Z308,Z308⟩,⟨(R u96 (R u88 Z1656 88) 96),Z6739,(R u96 (R u88 Z1656 88) 96),(R u96 (R u88 Z1656 88) 96)⟩,⟨(R u49 Z2688 49),Z7737,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4206⟩,⟨⟨(R Z639 u14 14),(R (R Z5328 u84 84) u87 87),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1964,(R Z6965 u70 70),Z1964,Z1964⟩,Z3065,(R Z4668 u126 126)⟩,⟨⟨(R Z1093 u86 86),(R Z5487 u86 86),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u43 Z2212 43),Z7196,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3447,(R (R (R Z4823 u72 72) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4978 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1471,Z5838,Z1471,Z1471⟩,⟨(R u49 Z2505 49),Z7514,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3860⟩,⟨⟨Z360,(R Z5234 u87 87),Z360,Z360⟩,⟨Z1768,Z6817,Z1768,Z1768⟩,⟨(R Z2808 u56 56),Z7780,(R Z2808 u56 56),(R Z2808 u56 56)⟩,(R (R Z4306 u84 84) u126 126)⟩,⟨⟨Z724,(R Z5384 u84 84),Z724,Z724⟩,⟨Z2017,(R Z7004 u70 70),Z2017,Z2017⟩,(R u109 Z3150 109),(R Z4739 u72 72)⟩,⟨⟨Z1166,(R (R Z5529 u87 87) u124 124),Z1166,Z1166⟩,⟨(R u107 Z2239 107),Z7253,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3540,(R Z4868 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5024,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1517,Z6306,Z1517,Z1517⟩,⟨Z2522,Z7593,Z2522,Z2522⟩,Z3885⟩,⟨⟨Z500,Z5280,Z500,Z500⟩,⟨Z1847,Z6879,Z1847,Z1847⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7822,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩,(R (R Z4412 u87 87) u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5422 u86 86) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2058,(R Z7033 u70 70),Z2058,Z2058⟩,Z3232,(R Z4778 u72 72)⟩,⟨⟨(R u26 Z1312 26),(R Z5580 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2272 107),Z7412,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3633,(R Z4889 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5046,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1591,Z6540,Z1591,Z1591⟩,⟨(R u113 Z2558 113),Z7692,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R Z4044 u72 72) u126 126)⟩,⟨⟨(R u107 Z558 107),Z5302,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1888,(R Z6935 u70 70),Z1888,Z1888⟩,(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z4544 u124 124)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5455 u86 86),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7137,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u120 (R u96 Z3299 96) 120),(R (R Z4801 u72 72) u86 86)⟩,⟨⟨(R u26 Z1330 26),Z5701,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u109 Z2326 109),Z7442,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3707,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4960 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1416 26),(R Z5809 u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7477,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3795⟩,⟨⟨Z323,(R Z5216 u86 86),Z323,Z323⟩,⟨(R u96 Z1664 96),Z6751,(R u96 Z1664 96),(R u96 Z1664 96)⟩,⟨(R u113 Z2725 113),Z7746,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4224⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5333 u84 84) u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1970,(R Z6970 u70 70),Z1970,Z1970⟩,Z3073,(R Z4688 u126 126)⟩,⟨⟨Z1103,(R Z5494 u86 86),Z1103,Z1103⟩,⟨(R u43 Z2223 43),Z7216,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3464,(R Z4842 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4996,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1489,(R Z5855 u126 126),Z1489,Z1489⟩,⟨(R u113 Z2509 113),Z7533,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3868⟩,⟨⟨(R u16 Z368 16),Z5252,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1775,Z6851,Z1775,Z1775⟩,⟨(R u120 Z2818 120),Z7786,(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z4352 u86 86)⟩,⟨⟨(R Z773 u80 80),(R (R Z5395 u84 84) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z2022,(R Z7012 u70 70),Z2022,Z2022⟩,Z3171,(R Z4744 u72 72)⟩,⟨⟨Z1254,(R Z5536 u87 87),Z1254,Z1254⟩,⟨(R u43 Z2243 43),Z7263,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3570,(R Z4875 u72 72)⟩⟩,⟨⟨⟨Z158,Z5029,Z158,Z158⟩,⟨Z1528,Z6316,Z1528,Z1528⟩,⟨(R u49 Z2528 49),Z7600,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3989 u72 72) u86 86)⟩,⟨⟨(R u43 Z519 43),Z5285,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1856,(R Z6888 u70 70),Z1856,Z1856⟩,⟨(R u113 Z2924 113),Z7851,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4484⟩,⟨⟨(R u26 Z894 26),(R (R Z5426 u86 86) u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z2067,Z7073,Z2067,Z2067⟩,Z3237,(R Z4783 u72 72)⟩,⟨⟨(R u26 Z1316 26),Z5658,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2300 45),Z7417,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3652,(R (R Z4895 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5054 u124 124) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1602 96),Z6564,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2588 49),Z7697,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4064 u86 86)⟩,⟨⟨(R u16 Z582 16),(R (R Z5310 u124 124) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u45 Z1905 45),(R Z6940 u70 70),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2999,Z4596⟩,⟨⟨Z993,(R Z5459 u86 86),Z993,Z993⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7143,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3322,(R (R Z4806 u72 72) u86 86)⟩,⟨⟨Z1371,(R Z5729 u124 124),Z1371,Z1371⟩,⟨(R u45 Z2330 45),Z7447,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3713,(R Z4934 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4965 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1427 26),Z5823,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2435,Z7483,Z2435,Z2435⟩,Z3813⟩,⟨⟨(R Z348 u72 72),(R Z5221 u86 86),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6784,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2755 u56 56),Z7762,(R Z2755 u56 56),(R Z2755 u56 56)⟩,(R Z4244 u124 124)⟩,⟨⟨(R u78 Z703 78),(R (R Z5339 u84 84) u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1992 u70 70),(R Z6991 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z3078,(R Z4704 u126 126)⟩,⟨⟨Z1113,(R (R Z5500 u86 86) u124 124),Z1113,Z1113⟩,⟨(R u107 Z2227 107),Z7226,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3489,(R (R Z4847 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5001,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1503,(R (R Z5866 u124 124) u126 126),Z1503,Z1503⟩,⟨(R u113 Z2513 113),Z7538,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3876⟩,⟨⟨(R u65 Z440 65),Z5259,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1781,Z6855,Z1781,Z1781⟩,⟨(R u120 Z2869 120),Z7790,(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R (R Z4364 u86 86) u126 126)⟩,⟨⟨(R u16 Z784 16),(R (R Z5409 u84 84) u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z2046,(R Z7021 u70 70),Z2046,Z2046⟩,Z3180,(R (R Z4749 u72 72) u126 126)⟩,⟨⟨(R Z1302 u90 90),(R Z5541 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2247 43),Z7281,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3578,(R (R Z4880 u72 72) u124 124)⟩⟩,⟨⟨⟨Z164,(R Z5034 u126 126),Z164,Z164⟩,⟨Z1583,Z6344,Z1583,Z1583⟩,⟨(R u113 Z2550 113),Z7608,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u43 Z532 43),(R Z5290 u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1875,(R Z6899 u70 70),Z1875,Z1875⟩,Z2946,(R Z4502 u124 124)⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R Z5445 u86 86),(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨Z2080,Z7105,Z2080,Z2080⟩,Z3262,(R (R Z4791 u72 72) u84 84)⟩,⟨⟨(R u26 Z1320 26),Z5681,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 Z2311 45),Z7422,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3671,(R (R Z4902 u72 72) u124 124)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z5194 u84 84) u87 87),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1610,Z6599,Z1610,Z1610⟩,⟨(R u113 Z2617 113),Z7708,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4104⟩,⟨⟨Z611,(R (R Z5315 u84 84) u86 86),Z611,Z611⟩,⟨Z1939,(R Z6944 u70 70),Z1939,Z1939⟩,(R u107 Z3037 107),(R Z4616 u126 126)⟩,⟨⟨Z1004,(R Z5474 u86 86),Z1004,Z1004⟩,⟨Z2177,Z7151,Z2177,Z2177⟩,Z3375,(R (R (R Z4811 u72 72) u86 86) u126 126)⟩,⟨⟨Z1385,(R Z5744 u124 124),Z1385,Z1385⟩,⟨(R u45 Z2335 45),Z7452,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3721,(R (R Z4938 u84 84) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19131 ok19131)
