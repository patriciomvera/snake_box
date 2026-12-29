import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s25667 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 7188076613873680) (lf 3589) (lf 3589)) (node (lf 20217230544935) (lf 33336389696) (lf 20217230544935) (lf 20217230544935)) (node (lf 15833181032070) (lf 12938341545998) (lf 15833181032070) (lf 15833181032070)) (lf 65920747)) (node (node (lf 20573393541) (lf 22588444696) (lf 20573393541) (lf 20573393541)) (node (lf 14645746213) (lf 14522665423892) (lf 14645746213) (lf 14645746213)) (node (lf 10892384841) (lf 15968193531964) (lf 10892384841) (lf 10892384841)) (lf 17075373451444)) (node (node (lf 10876100109) (lf 27421874206) (lf 10876100109) (lf 10876100109)) (node (lf 32930883221) (lf 23915700274) (lf 32930883221) (lf 32930883221)) (node (lf 31765065) (lf 6697972791801898) (lf 31765065) (lf 31765065)) (lf 206095)) (node (node (lf 9857679021583368) (lf 28506630216) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 50428596) (lf 11703822603276) (lf 50428596) (lf 50428596)) (lf 124647) (lf 202053))) (node (node (node (lf 5509637) (lf 8737288508952592) (lf 5509637) (lf 5509637)) (node (lf 6587436553) (lf 33339535436) (lf 6587436553) (lf 6587436553)) (node (lf 15969948371080) (lf 12251944214548) (lf 15969948371080) (lf 15969948371080)) (lf 62245549)) (node (node (lf 19667467) (lf 24467500056) (lf 19667467) (lf 19667467)) (node (lf 16243074880652) (lf 31733923948) (lf 16243074880652) (lf 16243074880652)) (node (lf 15727897109) (lf 13078728564772) (lf 15727897109) (lf 15727897109)) (lf 16271069753)) (node (node (lf 21512920204) (lf 86056) (lf 21512920204) (lf 21512920204)) (node (lf 5588619561984091158) (lf 16247778498628) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 63051) (lf 15968178829360) (lf 63051) (lf 63051)) (lf 213279)) (node (node (lf 38141982740) (lf 114784) (lf 38141982740) (lf 38141982740)) (node (lf 34276212407) (lf 8596275604768780) (lf 34276212407) (lf 34276212407)) (lf 61196997) (lf 217429))) (node (node (node (lf 43330181) (lf 8738937776406544) (lf 43330181) (lf 43330181)) (node (lf 31317118629) (lf 15346490689544) (lf 31317118629) (lf 31317118629)) (node (lf 14651005509) (lf 11704364717092) (lf 14651005509) (lf 14651005509)) (lf 62511336)) (node (node (lf 10346570253) (lf 27688737816) (lf 10346570253) (lf 10346570253)) (node (lf 24474904210) (lf 29974093862) (lf 24474904210) (lf 24474904210)) (node (lf 45639) (lf 8316453114640420) (lf 45639) (lf 45639)) (lf 6885977045520137278)) (node (node (lf 24333593235) (lf 8739490753450024) (lf 24333593235) (lf 24333593235)) (node (lf 8739122729) (lf 21510512648) (lf 8739122729) (lf 8739122729)) (node (lf 49757) (lf 15968178829368) (lf 49757) (lf 49757)) (lf 208167)) (node (node (lf 21650813585) (lf 28501387316) (lf 21650813585) (lf 21650813585)) (node (lf 17070649) (lf 12938067861516) (lf 17070649) (lf 17070649)) (lf 62770887) (lf 199017))) (node (node (node (lf 52252295) (lf 8953892301238288) (lf 52252295) (lf 52252295)) (node (lf 8200149547) (lf 29967278092) (lf 8200149547) (lf 8200149547)) (node (lf 8318657665534092) (lf 16378094476330) (lf 8318657665534092) (lf 8318657665534092)) (lf 13096848487663668)) (node (node (lf 10611335695) (lf 34132786206) (lf 10611335695) (lf 10611335695)) (node (lf 8202250789) (lf 16246161070122) (lf 8202250789) (lf 8202250789)) (node (lf 108183) (lf 8316453383075878) (lf 108183) (lf 108183)) (lf 199939)) (node (node (lf 14433815) (lf 27427641396) (lf 14433815) (lf 14433815)) (node (lf 5624718865319612440) (lf 6909074462504968) (lf 5624718865319612440) (lf 5624718865319612440)) (lf 115297) (lf 219447)) (node (node (lf 10277415978813956) (lf 7191381591232576) (lf 10277415978813956) (lf 10277415978813956)) (node (lf 27567426181) (lf 6909212438330380) (lf 27567426181) (lf 27567426181)) (lf 61197001) (lf 200053)))) (node (node (node (node (lf 9735) (lf 5921851526102032) (lf 9735) (lf 9735)) (node (lf 31052354215) (lf 7895482428857416) (lf 31052354215) (lf 31052354215)) (node (lf 14112033289) (lf 21513662484) (lf 14112033289) (lf 14112033289)) (lf 61707947)) (node (node (lf 27017945737) (lf 24467500056) (lf 27017945737) (lf 27017945737)) (node (lf 23264578189) (lf 15972888006676) (lf 23264578189) (lf 23264578189)) (node (lf 10892382737) (lf 11429457447972) (lf 10892382737) (lf 10892382737)) (lf 65400563)) (node (node (lf 6581131785) (lf 30106239006) (lf 6581131785) (lf 6581131785)) (node (lf 32930876053) (lf 31197024312) (lf 32930876053) (lf 32930876053)) (node (lf 56994505) (lf 8316453919946794) (lf 56994505) (lf 56994505)) (lf 202005)) (node (node (lf 29167530633) (lf 27702369356) (lf 29167530633) (lf 29167530633)) (node (lf 97855) (lf 12940773193740) (lf 97855) (lf 97855)) (lf 28627557) (lf 213321))) (node (node (node (lf 9705989) (lf 24465402896) (lf 9705989) (lf 9705989)) (node (lf 14103629321) (lf 33340059726) (lf 14103629321) (lf 14103629321)) (node (lf 104011) (lf 6626913899537428) (lf 104011) (lf 104011)) (lf 25168269071462)) (node (node (lf 40704651) (lf 7472301445513240) (lf 40704651) (lf 40704651)) (node (lf 8737020433) (lf 29973569572) (lf 8737020433) (lf 8737020433)) (node (lf 6128983214411523092) (lf 16377276031012) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 17144231350488)) (node (node (lf 13380115) (lf 7471478959269928) (lf 13380115) (lf 13380115)) (node (lf 25683644055) (lf 16386432490600) (lf 25683644055) (lf 25683644055)) (node (lf 113355) (lf 13494536666160) (lf 113355) (lf 113355)) (lf 220447)) (node (node (lf 19666394950670) (lf 7190143030029364) (lf 19666394950670) (lf 19666394950670)) (node (lf 34141732534) (lf 11701114131468) (lf 34141732534) (lf 34141732534)) (lf 62245541) (lf 214359))) (node (node (node (lf 69127) (lf 26881331216) (lf 69127) (lf 69127)) (node (lf 31182900388) (lf 15349711927304) (lf 31182900388) (lf 31182900388)) (node (lf 5984022775292528652) (lf 15964972306468) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 122088)) (node (node (lf 27552717451) (lf 30104666136) (lf 27552717451) (lf 27552717451)) (node (lf 32528492178) (lf 15349988228134) (lf 32528492178) (lf 32528492178)) (node (lf 42519) (lf 22294847526) (lf 42519) (lf 42519)) (lf 34290392767)) (node (node (lf 28628560517) (lf 27424495656) (lf 28628560517) (lf 28628560517)) (node (lf 16255315481) (lf 11288268785672) (lf 16255315481) (lf 16255315481)) (node (lf 59095765) (lf 13494536666168) (lf 59095765) (lf 59095765)) (lf 207147)) (node (node (lf 30241275537) (lf 7050093003833398) (lf 30241275537) (lf 30241275537)) (node (lf 25954187937) (lf 16236615327756) (lf 25954187937) (lf 25954187937)) (lf 8671741968485542) (lf 209257))) (node (node (node (lf 9808650761) (lf 6766277536267288) (lf 9808650761) (lf 9808650761)) (node (lf 6051088909) (lf 15350786721804) (lf 6051088909) (lf 6051088909)) (node (lf 14918915655) (lf 25274906672) (lf 14918915655) (lf 14918915655)) (lf 33484564181)) (node (node (lf 27821153931) (lf 7049402587835422) (lf 27821153931) (lf 27821153931)) (node (lf 15718443557) (lf 29977240624) (lf 15718443557) (lf 15718443557)) (node (lf 126663) (lf 22831718442) (lf 126663) (lf 126663)) (lf 206083)) (node (node (lf 48050839) (lf 33333243956) (lf 48050839) (lf 48050839)) (node (lf 32274987) (lf 8386818101245960) (lf 32274987) (lf 32274987)) (lf 15491736383648) (lf 208185)) (node (node (lf 24338846373) (lf 8739493974675520) (lf 24338846373) (lf 24338846373)) (node (lf 28642216581) (lf 21512085518) (lf 28642216581) (lf 28642216581)) (lf 65393353) (lf 203659)))) (node (node (node (node (lf 71301) (lf 21244165136) (lf 71301) (lf 71301)) (node (lf 15829951401606) (lf 30117249096) (lf 15829951401606) (lf 15829951401606)) (node (lf 5912387943877872648) (lf 6274108103346196) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 12814616116631596)) (node (node (lf 7047339141565572) (lf 6415945641256984) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31855040141) (lf 28364587050) (lf 31855040141) (lf 31855040141)) (node (lf 13040392721) (lf 8174203796737060) (lf 13040392721) (lf 13040392721)) (lf 66973427)) (node (node (lf 9573450028423176) (lf 8737566608087080) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 16791892478100) (lf 15971287879740) (lf 16791892478100) (lf 16791892478100)) (node (lf 65389273) (lf 23905461296) (lf 65389273) (lf 65389273)) (lf 214297)) (node (node (lf 14864921996424) (lf 30118821966) (lf 14864921996424) (lf 14864921996424)) (node (lf 8740695583) (lf 16239308101644) (lf 8740695583) (lf 8740695583)) (lf 30726757) (lf 216397))) (node (node (node (lf 18106885) (lf 33323806736) (lf 18106885) (lf 18106885)) (node (lf 7661177353) (lf 34146942036) (lf 7661177353) (lf 7661177353)) (node (lf 53843595) (lf 19885223956) (lf 53843595) (lf 53843595)) (lf 62772943)) (node (node (lf 44899979) (lf 7895063669542936) (lf 44899979) (lf 44899979)) (node (lf 20897309151248) (lf 15349719267364) (lf 20897309151248) (lf 20897309151248)) (node (lf 32941386389) (lf 8597240898675748) (lf 32941386389) (lf 32941386389)) (lf 33484820696)) (node (node (lf 7400970914441363) (lf 24471694376) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16930540709014) (lf 9638992943112) (lf 16930540709014) (lf 16930540709014)) (node (lf 128723) (lf 6697973865543730) (lf 128723) (lf 128723)) (lf 204069)) (node (node (lf 21650814607) (lf 7472305203609652) (lf 21650814607) (lf 21650814607)) (node (lf 34141465758) (lf 6696731814679564) (lf 34141465758) (lf 34141465758)) (lf 118375) (lf 218459))) (node (node (node (lf 37556871) (lf 27418204176) (lf 37556871) (lf 37556871)) (node (lf 20492642702858) (lf 18278555656) (lf 20492642702858) (lf 20492642702858)) (node (lf 31867640517) (lf 22858981418) (lf 31867640517) (lf 31867640517)) (lf 64875251)) (node (node (lf 11839114384516) (lf 6766965536346142) (lf 11839114384516) (lf 11839114384516)) (node (lf 7664330261) (lf 28364533802) (lf 7664330261) (lf 7664330261)) (node (lf 6165082517612825622) (lf 6626916315456550) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 17556546632894)) (node (node (lf 14588969297028) (lf 34135407656) (lf 14588969297028) (lf 14588969297028)) (node (lf 16255314457) (lf 6626362533106696) (lf 16255314457) (lf 16255314457)) (node (lf 49759) (lf 8317006091683900) (lf 49759) (lf 49759)) (lf 204081)) (node (node (lf 30249665177) (lf 26891292726) (lf 30249665177) (lf 30249665177)) (node (lf 50690208) (lf 16236615331852) (lf 50690208) (lf 50690208)) (lf 12674634408824872) (lf 204141))) (node (node (node (lf 4758337232222555140) (lf 8736602387921944) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14641550861) (lf 15346492262414) (lf 14641550861) (lf 14641550861)) (node (lf 6020685853485730830) (lf 31985818672) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 33484556981)) (node (node (lf 7258857692533894) (lf 7190827272011806) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 15719492117) (lf 29980392496) (lf 15719492117) (lf 15719492117)) (node (lf 111193) (lf 22838009898) (lf 111193) (lf 111193)) (lf 200969)) (node (node (lf 48053911) (lf 28501911606) (lf 48053911) (lf 48053911)) (node (lf 96829) (lf 16373517950984) (lf 96829) (lf 96829)) (lf 54885) (lf 219451)) (node (node (lf 30783396517) (lf 8739768852584512) (lf 30783396517) (lf 30783396517)) (node (lf 15696547383940) (lf 6626088460504078) (lf 15696547383940) (lf 15696547383940)) (lf 8741766846058664) (lf 213919)))) (node (node (node (node (lf 75403) (lf 6766963657297936) (lf 75403) (lf 75403)) (node (lf 7661178405) (lf 8739907902151756) (lf 7661178405) (lf 7661178405)) (node (lf 31325522569) (lf 8596276678510612) (lf 31325522569) (lf 31325522569)) (lf 62248653)) (node (node (lf 7048439728771716) (lf 7260370577680408) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 31859235469) (lf 29979918396) (lf 31859235469) (lf 31859235469)) (node (lf 109267) (lf 11704343745572) (lf 109267) (lf 109267)) (lf 64868023)) (node (node (lf 21647138441) (lf 26887622696) (lf 21647138441) (lf 21647138441)) (node (lf 7664854567) (lf 29980401726) (lf 7664854567) (lf 7664854567)) (node (lf 65385113) (lf 31165804592) (lf 65385113) (lf 65385113)) (lf 217373)) (node (node (lf 21247108234) (lf 30120394836) (lf 21247108234) (lf 21247108234)) (node (lf 33324599) (lf 6625950753114124) (lf 33324599) (lf 33324599)) (lf 30722597) (lf 201041))) (node (node (node (lf 51712645) (lf 7049400708787216) (lf 51712645) (lf 51712645)) (node (lf 14107828777) (lf 34156379256) (lf 14107828777) (lf 14107828777)) (node (lf 105037) (lf 8597925945964564) (lf 105037) (lf 105037)) (lf 34288293583)) (node (node (lf 7118946179815563) (lf 8739763483875352) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 91699) (lf 16247770109988) (lf 91699) (lf 91699)) (node (lf 8600134121530516) (lf 16789594468388) (lf 8600134121530516) (lf 8600134121530516)) (lf 66975475)) (node (node (lf 22295061) (lf 25813876776) (lf 22295061) (lf 22295061)) (node (lf 8739122741) (lf 9776440286216) (lf 8739122741) (lf 8739122741)) (node (lf 128667) (lf 8597929972496434) (lf 128667) (lf 128667)) (lf 200999)) (node (node (lf 7821947101064334) (lf 8739767241971764) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8740696625) (lf 8315212942824460) (lf 8740696625) (lf 8740696625)) (lf 62771943) (lf 213345))) (node (node (node (lf 39657095) (lf 27686640656) (lf 39657095) (lf 39657095)) (node (lf 31452124810) (lf 15344344246284) (lf 31452124810) (lf 31452124810)) (node (lf 16247378252996) (lf 13491876431914) (lf 16247378252996) (lf 16247378252996)) (lf 65922739)) (node (node (lf 14041895736452) (lf 24200636446) (lf 14041895736452) (lf 14041895736452)) (node (lf 15719492147) (lf 14526160865322) (lf 15719492147) (lf 15719492147)) (node (lf 126681) (lf 15965226037286) (lf 126681) (lf 126681)) (lf 33342017)) (node (node (lf 77335) (lf 25814925356) (lf 77335) (lf 77335)) (node (lf 16255308313) (lf 6626912288924680) (lf 16255308313) (lf 16255308313)) (node (lf 115423) (lf 16380497272892) (lf 115423) (lf 115423)) (lf 212277)) (node (node (lf 15418974878872) (lf 28501911606) (lf 15418974878872) (lf 15418974878872)) (node (lf 11406619797654020) (lf 8175712404011020) (lf 11406619797654020) (lf 11406619797654020)) (lf 61197993) (lf 205711))) (node (node (node (lf 20573393543) (lf 6415121007530008) (lf 20573393543) (lf 20573393543)) (node (lf 8200149517) (lf 14525079779342) (lf 8200149517) (lf 8200149517)) (node (lf 15283559959694) (lf 31180509240) (lf 15283559959694) (lf 15283559959694)) (lf 17075377129652)) (node (node (lf 14177456166022) (lf 8739489411272734) (lf 14177456166022) (lf 14177456166022)) (node (lf 25414690453) (lf 31197024304) (lf 25414690453) (lf 25414690453)) (node (lf 23374361) (lf 16790399770666) (lf 23374361) (lf 23374361)) (lf 199949)) (node (node (lf 7656974857) (lf 30115151936) (lf 7656974857) (lf 7656974857)) (node (lf 31277) (lf 11015017211916) (lf 31277) (lf 31277)) (lf 118501) (lf 213313)) (node (node (lf 15692244011652) (lf 27699223616) (lf 15692244011652) (lf 15692244011652)) (node (lf 54366919) (lf 15962004807694) (lf 54366919) (lf 54366919)) (lf 29152811) (lf 219519))))) (node (node (node (node (node (lf 5637) (lf 8736188997316624) (lf 5637) (lf 5637)) (node (lf 20217226874374) (lf 8953898743689280) (lf 20217226874374) (lf 20217226874374)) (node (lf 102985) (lf 8175712672446478) (lf 102985) (lf 102985)) (lf 62772939)) (node (node (lf 22720877189) (lf 6345027140737048) (lf 22720877189) (lf 22720877189)) (node (lf 14641547789) (lf 15347299144724) (lf 14641547789) (lf 14641547789)) (node (lf 13040393805) (lf 16380510395452) (lf 13040393805) (lf 13040393805)) (lf 33354359)) (node (node (lf 6581132809) (lf 8739901728136222) (lf 6581132809) (lf 6581132809)) (node (lf 25414683285) (lf 28369254456) (lf 25414683285) (lf 25414683285)) (node (lf 23368217) (lf 6909079025907754) (lf 23368217) (lf 23368217)) (lf 211217)) (node (node (lf 9857679021582344) (lf 33338486856) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 50428588) (lf 21511561228) (lf 50428588) (lf 50428588)) (lf 124651) (lf 204101))) (node (node (node (lf 9703941) (lf 22586347536) (lf 9703941) (lf 9703941)) (node (lf 14105727527) (lf 34144844876) (lf 14105727527) (lf 14105727527)) (node (lf 8177644761352328) (lf 19878928404) (lf 8177644761352328) (lf 8177644761352328)) (lf 62233261)) (node (node (lf 11279883) (lf 7050088977301528) (lf 11279883) (lf 11279883)) (node (lf 16243074877580) (lf 15346766466084) (lf 16243074877580) (lf 16243074877580)) (node (lf 15725791765) (lf 22032703524) (lf 15725791765) (lf 15725791765)) (lf 31773241)) (node (node (lf 21512920200) (lf 34135407656) (lf 21512920200) (lf 21512920200)) (node (lf 25683650215) (lf 31197024336) (lf 25683650215) (lf 25683650215)) (node (lf 12182189159523402) (lf 16243057784880) (lf 12182189159523402) (lf 12182189159523402)) (lf 215327)) (node (node (lf 38141982732) (lf 34150087776) (lf 38141982732) (lf 38141982732)) (node (lf 34276212383) (lf 5992769489751052) (lf 34276212383) (lf 34276212383)) (lf 61196965) (lf 218453))) (node (node (node (lf 51718789) (lf 25807585296) (lf 51718789) (lf 51718789)) (node (lf 31317118601) (lf 14522662278152) (lf 31317118601) (lf 31317118601)) (node (lf 10891856397) (lf 22053675044) (lf 10891856397) (lf 10891856397)) (lf 62511336)) (node (node (lf 20208141) (lf 8740313239693336) (lf 20208141) (lf 20208141)) (node (lf 32528492723) (lf 29974097958) (lf 32528492723) (lf 32528492723)) (node (lf 61017) (lf 8386821859342372) (lf 61017) (lf 61017)) (lf 34291445487)) (node (node (lf 28628560531) (lf 26887622696) (lf 28628560531) (lf 28628560531)) (node (lf 8739122713) (lf 21510516744) (lf 8739122713) (lf 8739122713)) (node (lf 24422989) (lf 16243057784888) (lf 24422989) (lf 24422989)) (lf 197931)) (node (node (lf 25946308249) (lf 30112006196) (lf 25946308249) (lf 25946308249)) (node (lf 17070641) (lf 13075507339276) (lf 17070641) (lf 17070641)) (lf 62770855) (lf 201065))) (node (node (node (lf 70153) (lf 34129116176) (lf 70153) (lf 70153)) (node (lf 6588487181) (lf 29967282188) (lf 6588487181) (lf 6588487181)) (node (lf 16247378249868) (lf 16790411339818) (lf 16247378249868) (lf 16247378249868)) (lf 6705586425683814452)) (node (node (lf 9501844199707654) (lf 6415946446563358) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 8202250773) (lf 16383600024618) (lf 8202250773) (lf 8202250773)) (node (lf 114375) (lf 8386822127777830) (lf 114375) (lf 114375)) (lf 201607)) (node (node (lf 40185491) (lf 27696077876) (lf 40185491) (lf 40185491)) (node (lf 16546355) (lf 12937536239624) (lf 16546355) (lf 16546355)) (lf 12391577405141072) (lf 198969)) (node (node (lf 10280715588489253) (lf 7261750335934528) (lf 10280715588489253) (lf 10280715588489253)) (node (lf 30791799493) (lf 8316587332369420) (lf 30791799493) (lf 30791799493)) (lf 61196969) (lf 202101)))) (node (node (node (node (lf 9739) (lf 21244165136) (lf 9739) (lf 9739)) (node (lf 24471752326) (lf 8739907365280840) (lf 24471752326) (lf 24471752326)) (node (lf 14114132489) (lf 12940775290900) (lf 14114132489) (lf 14114132489)) (lf 8812479994762410)) (node (node (lf 27022140041) (lf 27420301336) (lf 27022140041) (lf 27022140041)) (node (lf 31855040165) (lf 16247765915668) (lf 31855040165) (lf 31855040165)) (node (lf 13040393745) (lf 11429459545124) (lf 13040393745) (lf 13040393745)) (lf 66974455)) (node (node (lf 10876099081) (lf 33327476766) (lf 10876099081) (lf 10876099081)) (node (lf 12943601780884) (lf 31733897272) (lf 12943601780884) (lf 12943601780884)) (node (lf 65385173) (lf 8386822664648746) (lf 65385173) (lf 65385173)) (lf 205077)) (node (node (lf 11015690987656) (lf 33339535436) (lf 11015690987656) (lf 11015690987656)) (node (lf 17071671) (lf 13490529011724) (lf 17071671) (lf 17071671)) (lf 30724709) (lf 214345))) (node (node (node (lf 18094597) (lf 26881331216) (lf 18094597) (lf 18094597)) (node (lf 7663276581) (lf 34145369166) (lf 7663276581) (lf 7663276581)) (node (lf 20748875) (lf 12251952079892) (lf 20748875) (lf 20748875)) (lf 25168269071438)) (node (node (lf 44898955) (lf 8738938850148376) (lf 44898955) (lf 44898955)) (node (lf 8737018385) (lf 15348377084964) (lf 8737018385) (lf 8737018385)) (node (lf 32941388501) (lf 16789594464292) (lf 32941388501) (lf 32941388501)) (lf 33484826856)) (node (node (lf 40708755) (lf 8738116363905064) (lf 40708755) (lf 40708755)) (node (lf 33201942183) (lf 16799286225004) (lf 33201942183) (lf 33201942183)) (node (lf 128733) (lf 12943168139314) (lf 128733) (lf 128733)) (lf 198949)) (node (node (lf 19666403081750) (lf 24474840116) (lf 19666403081750) (lf 19666403081750)) (node (lf 17480567057566) (lf 6274519346467852) (lf 17480567057566) (lf 17480567057566)) (lf 64342725) (lf 221527))) (node (node (node (lf 3936775) (lf 8950593766330384) (lf 3936775) (lf 3936775)) (node (lf 15965644998792) (lf 15349980363784) (lf 15965644998792) (lf 15965644998792)) (node (lf 5984586550283113484) (lf 16239850215460) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 121064)) (node (node (lf 27560057483) (lf 33325903896) (lf 27560057483) (lf 27560057483)) (node (lf 92725) (lf 28364529706) (lf 92725) (lf 92725)) (node (lf 48711) (lf 12941557522470) (lf 48711) (lf 48711)) (lf 17557085609182)) (node (node (lf 28635902613) (lf 27692932136) (lf 28635902613) (lf 28635902613)) (node (lf 8739121705) (lf 6626087655197704) (lf 8739121705) (lf 8739121705)) (node (lf 59095757) (lf 8316593774820412) (lf 59095757) (lf 59095757)) (lf 198961)) (node (node (lf 30249665183) (lf 7190830493237302) (lf 30249665183) (lf 30249665183)) (node (lf 50691260) (lf 16786373238796) (lf 50691260) (lf 50691260)) (lf 119401) (lf 199021))) (node (node (node (lf 9808654857) (lf 7047752515075096) (lf 9808654857) (lf 9808654857)) (node (lf 14641550885) (lf 15972885909516) (lf 14641550885) (lf 14641550885)) (node (lf 6020685853485732934) (lf 26348652592) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 33484564149)) (node (node (lf 27824824975) (lf 24469072926) (lf 27824824975) (lf 27824824975)) (node (lf 15718443541) (lf 58486832) (lf 15718443541) (lf 15718443541)) (node (lf 102039) (lf 12942094393386) (lf 102039) (lf 102039)) (lf 209815)) (node (node (lf 41758355) (lf 92212) (lf 41758355) (lf 41758355)) (node (lf 16541227) (lf 13487292057608) (lf 16541227) (lf 16541227)) (lf 30257297568) (lf 210235)) (node (node (lf 30781297317) (lf 26893914176) (lf 30781297317) (lf 30781297317)) (node (lf 15696548434117) (lf 12940773718030) (lf 15696548434117) (lf 15696548434117)) (lf 65393321) (lf 215971)))) (node (node (node (node (lf 75397) (lf 22586347536) (lf 75397) (lf 75397)) (node (lf 30917873286) (lf 33338486856) (lf 30917873286) (lf 30917873286)) (node (lf 5912387943877871624) (lf 11289873106964) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 25028547090476)) (node (node (lf 7048438653193348) (lf 6767789364766744) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 25412586125) (lf 29975199786) (lf 25412586125) (lf 25412586125)) (node (lf 13040390673) (lf 11704335356964) (lf 13040390673) (lf 13040390673)) (lf 64874167)) (node (node (lf 9575649051678728) (lf 23129511976) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 8597930391455892) (lf 15972898492476) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 59093657) (lf 12943168136240) (lf 59093657) (lf 59093657)) (lf 211229)) (node (node (lf 14864921995400) (lf 33340059726) (lf 14864921995400) (lf 14864921995400)) (node (lf 17062723127) (lf 16789063919628) (lf 17062723127) (lf 17062723127)) (lf 28625477) (lf 210255))) (node (node (node (lf 37032581) (lf 73744) (lf 37032581) (lf 37032581)) (node (lf 14107824677) (lf 33344778336) (lf 14107824677) (lf 14107824677)) (node (lf 61710027) (lf 15962810118164) (lf 61710027) (lf 61710027)) (lf 66969319)) (node (node (lf 53288587) (lf 8739488605966360) (lf 53288587) (lf 53288587)) (node (lf 20899323729936) (lf 15349987703844) (lf 20899323729936) (lf 20899323729936)) (node (lf 32939281045) (lf 12941289091108) (lf 32939281045) (lf 32939281045)) (lf 33484296408)) (node (node (lf 76309) (lf 7050091124785192) (lf 76309) (lf 76309)) (node (lf 16929599868054) (lf 6624300948789256) (lf 16929599868054) (lf 16929599868054)) (node (lf 108187) (lf 12943173384242) (lf 108187) (lf 108187)) (lf 207141)) (node (node (lf 25677872791) (lf 7894517671821364) (lf 25677872791) (lf 25677872791)) (node (lf 98881) (lf 6907838048785420) (lf 98881) (lf 98881)) (lf 29151847) (lf 221531))) (node (node (node (lf 39654023) (lf 8950868644239376) (lf 39654023) (lf 39654023)) (node (lf 45176458) (lf 15972884860936) (lf 45176458) (lf 45176458)) (node (lf 29715958413) (lf 12254925841450) (lf 29715958413) (lf 29715958413)) (lf 65923827)) (node (node (lf 14038137640068) (lf 7048440515153950) (lf 14038137640068) (lf 14038137640068)) (node (lf 15718443571) (lf 14525087119402) (lf 15718443571) (lf 15718443571)) (node (lf 111315) (lf 12254367999014) (lf 111315) (lf 111315)) (lf 8989227831901374)) (node (node (lf 14592728181394) (lf 88108) (lf 14592728181394) (lf 14592728181394)) (node (lf 8739115545) (lf 11700585649160) (lf 8739115545) (lf 8739115545)) (node (lf 48719) (lf 8387374836385852) (lf 48719) (lf 48719)) (lf 207153)) (node (node (lf 30249665169) (lf 8950598866604086) (lf 30249665169) (lf 30249665169)) (node (lf 100933) (lf 6697968765270028) (lf 100933) (lf 100933)) (lf 12674634408300584) (lf 209261))) (node (node (node (lf 4758337233296296964) (lf 21246262296) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8200149541) (lf 14522663851022) (lf 8200149541) (lf 8200149541)) (node (lf 32132404879) (lf 32791128112) (lf 32132404879) (lf 32132404879)) (lf 33484548789)) (node (node (lf 14175577117830) (lf 7472302250819614) (lf 14175577117830) (lf 14175577117830)) (node (lf 15717386773) (lf 28371355696) (lf 15717386773) (lf 15717386773)) (node (lf 25473621) (lf 15965762904106) (lf 25473621) (lf 25473621)) (lf 201993)) (node (node (lf 48049799) (lf 93238) (lf 48049799) (lf 48049799)) (node (lf 17070645) (lf 16785836384264) (lf 17070645) (lf 17070645)) (lf 54887) (lf 220475)) (node (node (lf 12392635386500) (lf 27430787136) (lf 12392635386500) (lf 12392635386500)) (node (lf 15696548432516) (lf 6626363338413070) (lf 15696548432516) (lf 15696548432516)) (lf 120427) (lf 210303)))) (node (node (node (node (lf 19632032900) (lf 7048438636105744) (lf 19632032900) (lf 19632032900)) (node (lf 5513169417) (lf 27702369356) (lf 5513169417) (lf 5513169417)) (node (lf 31329718921) (lf 6626089265810452) (lf 31329718921) (lf 31329718921)) (lf 62248621)) (node (node (lf 71179) (lf 7471476811786264) (lf 71179) (lf 71179)) (node (lf 12942525941900) (lf 29980442686) (lf 12942525941900) (lf 12942525941900)) (node (lf 124627) (lf 8315216164049956) (lf 124627) (lf 124627)) (lf 127609)) (node (node (lf 21647137417) (lf 27692932136) (lf 21647137417) (lf 21647137417)) (node (lf 8470687271) (lf 15972899016766) (lf 8470687271) (lf 8470687271)) (node (lf 47691) (lf 13081949796400) (lf 47691) (lf 47691)) (lf 218397)) (node (node (lf 16001549) (lf 33341632596) (lf 16001549) (lf 16001549)) (node (lf 33324575) (lf 6696319497816076) (lf 33324575) (lf 33324575)) (lf 26511909) (lf 211285))) (node (node (node (lf 39131781) (lf 8738250581634064) (lf 39131781) (lf 39131781)) (node (lf 14105727497) (lf 15343269451784) (lf 14105727497) (lf 14105727497)) (node (lf 10891859525) (lf 13488902670356) (lf 10891859525) (lf 10891859525)) (lf 34288291535)) (node (node (lf 72205) (lf 27420301336) (lf 72205) (lf 72205)) (node (lf 14445107) (lf 16385209064484) (lf 14445107) (lf 14445107)) (node (lf 8599858840176788) (lf 6909078220601380) (lf 8599858840176788) (lf 8599858840176788)) (lf 66975467)) (node (node (lf 11422413333) (lf 7191378370007080) (lf 11422413333) (lf 11422413333)) (node (lf 7664855593) (lf 6624850704607240) (lf 7664855593) (lf 7664855593)) (node (lf 8811378329097370) (lf 13081949796408) (lf 8811378329097370) (lf 8811378329097370)) (lf 202023)) (node (node (lf 7824008820896918) (lf 27427641396) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 17071673) (lf 8596687921632268) (lf 17071673) (lf 17071673)) (lf 64869095) (lf 215393))) (node (node (node (lf 43851399) (lf 28491950096) (lf 43851399) (lf 43851399)) (node (lf 61429386) (lf 29972568076) (lf 61429386) (lf 61429386)) (node (lf 15145852569740) (lf 22858997802) (lf 15145852569740) (lf 15145852569740)) (lf 8813030826419378)) (node (node (lf 14041896524420) (lf 25811255326) (lf 14041896524420) (lf 14041896524420)) (node (lf 7126927893) (lf 15350794586154) (lf 7126927893) (lf 7126927893)) (node (lf 111255) (lf 6909078489036838) (lf 111255) (lf 111255)) (lf 31769153)) (node (node (lf 8139287) (lf 8739766168229932) (lf 8139287) (lf 8139287)) (node (lf 5622748059043647512) (lf 12250341467144) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 114383) (lf 8389848737566780) (lf 114383) (lf 114383)) (lf 219445)) (node (node (lf 15418974878864) (lf 30112530486) (lf 15418974878864) (lf 15418974878864)) (node (lf 11406619798702596) (lf 8316449893414924) (lf 11406619798702596) (lf 11406619798702596)) (lf 33481412297) (lf 209263))) (node (node (node (lf 22720877191) (lf 6766964731039768) (lf 22720877191) (lf 22720877191)) (node (lf 14645748269) (lf 29967818766) (lf 14645748269) (lf 14645748269)) (node (lf 16385086166158) (lf 32791128120) (lf 16385086166158) (lf 16385086166158)) (lf 17075377121460)) (node (node (lf 74257) (lf 26885001246) (lf 74257) (lf 74257)) (node (lf 32932981427) (lf 31733897264) (lf 32932981427) (lf 32932981427)) (node (lf 25473609) (lf 6626916852327466) (lf 25473609) (lf 25473609)) (lf 203021)) (node (node (lf 9855475836790792) (lf 98368) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 17070645) (lf 5991532539160588) (lf 17070645) (lf 17070645)) (lf 120549) (lf 222127)) (node (node (lf 15692245060228) (lf 8740318608402496) (lf 15692245060228) (lf 15692245060228)) (node (lf 52792967) (lf 6626913094231054) (lf 52792967) (lf 52792967)) (lf 62773995) (lf 5921439209238544))))) (node (node (node (node (node (lf 9733) (lf 20438855696) (lf 9733) (lf 9733)) (node (lf 10351222039006726) (lf 34141699136) (lf 10351222039006726) (lf 10351222039006726)) (node (lf 14114132549) (lf 11703824700436) (lf 14114132549) (lf 14114132549)) (lf 62772907)) (node (node (lf 27015844485) (lf 6415395885439000) (lf 27015844485) (lf 27015844485)) (node (lf 14645746189) (lf 29969375252) (lf 14645746189) (lf 14645746189)) (node (lf 10892384785) (lf 26348658756) (lf 10892384785) (lf 10892384785)) (lf 31780407)) (node (node (lf 10876100105) (lf 27690310686) (lf 10876100105) (lf 10876100105)) (node (lf 32932981413) (lf 29979867192) (lf 32932981413) (lf 32932981413)) (node (lf 31765017) (lf 12942099642410) (lf 31765017) (lf 31765017)) (lf 216337)) (node (node (lf 21649239689) (lf 102472) (lf 21649239689) (lf 21649239689)) (node (lf 49637548) (lf 12253578421260) (lf 49637548) (lf 49637548)) (lf 32542149860) (lf 206149))) (node (node (node (lf 18092549) (lf 8948394743058448) (lf 18092549) (lf 18092549)) (node (lf 7661178377) (lf 28508203086) (lf 7661178377) (lf 7661178377)) (node (lf 15971962424456) (lf 12939141603348) (lf 15971962424456) (lf 15971962424456)) (lf 16317982808236)) (node (node (lf 19682827) (lf 7190826466705432) (lf 19682827) (lf 19682827)) (node (lf 8737020457) (lf 14522669618212) (lf 8737020457) (lf 8737020457)) (node (lf 6128983214411523140) (lf 15964957597732) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 33485089513)) (node (node (lf 21512919176) (lf 7049266491058216) (lf 21512919176) (lf 21512919176)) (node (lf 25683650199) (lf 32002333776) (lf 25683650199) (lf 25683650199)) (node (lf 114397) (lf 16380497262640) (lf 114397) (lf 114397)) (lf 217375)) (node (node (lf 19528695162892) (lf 127096) (lf 19528695162892) (lf 19528695162892)) (node (lf 34275683999) (lf 11426236222476) (lf 34275683999) (lf 34275683999)) (lf 64346853) (lf 221525))) (node (node (node (lf 51726981) (lf 7191375148781584) (lf 51726981) (lf 51726981)) (node (lf 31317117577) (lf 29966229512) (lf 31317117577) (lf 31317117577)) (node (lf 14651005453) (lf 22053679140) (lf 14651005453) (lf 14651005453)) (lf 62511336)) (node (node (lf 4830535838627795972) (lf 28494047256) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 16654588274322) (lf 14525086070822) (lf 16654588274322) (lf 16654588274322)) (node (lf 45591) (lf 8597928093448228) (lf 45591) (lf 45591)) (lf 34291445439)) (node (node (lf 28635900563) (lf 8950596987555880) (lf 28635900563) (lf 28635900563)) (node (lf 16257413687) (lf 16789062871048) (lf 16257413687) (lf 16257413687)) (node (lf 47701) (lf 16380497262648) (lf 47701) (lf 47701)) (lf 199979)) (node (node (lf 30241275545) (lf 33333243956) (lf 30241275545) (lf 30241275545)) (node (lf 17068593) (lf 13487825772556) (lf 17068593) (lf 17068593)) (lf 64868007) (lf 202089))) (node (node (node (lf 5509489161) (lf 21246262296) (lf 5509489161) (lf 5509489161)) (node (lf 14642600491) (lf 14525079255052) (lf 14642600491) (lf 14642600491)) (node (lf 10892383759) (lf 23932724272) (lf 10892383759) (lf 10892383759)) (lf 13096641922902068)) (node (node (lf 9505142734590982) (lf 8738115021727774) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 15719494197) (lf 16795916888106) (lf 15719494197) (lf 15719494197)) (node (lf 126687) (lf 8597928361883686) (lf 126687) (lf 126687)) (lf 203659)) (node (node (lf 41759383) (lf 28501387316) (lf 41759383) (lf 41759383)) (node (lf 16546347) (lf 8175711867140104) (lf 16546347) (lf 16546347)) (lf 30257297624) (lf 202041)) (node (node (lf 10280714513697284) (lf 7472856570040384) (lf 10280714513697284) (lf 10280714513697284)) (node (lf 28641168005) (lf 8601223407130636) (lf 28641168005) (lf 28641168005)) (lf 33481411273) (lf 205173)))) (node (node (node (node (lf 17732043541508) (lf 6344063994313744) (lf 17732043541508) (lf 17732043541508)) (node (lf 30917873831) (lf 27701320776) (lf 30917873831) (lf 30917873831)) (node (lf 5912387943877872708) (lf 13078214245396) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 121453)) (node (node (lf 27022144137) (lf 77848) (lf 27022144137) (lf 27022144137)) (node (lf 25412589197) (lf 29973626916) (lf 25412589197) (lf 25412589197)) (node (lf 13040392777) (lf 6626091413294116) (lf 13040392777) (lf 13040392777)) (lf 65400551)) (node (node (lf 10884489741) (lf 34132786206) (lf 10884489741) (lf 10884489741)) (node (lf 16792832795812) (lf 32002333752) (lf 16792832795812) (lf 16792832795812)) (node (lf 56994457) (lf 8597928898754602) (lf 56994457) (lf 56994457)) (lf 211225)) (node (node (lf 14864921996436) (lf 104524) (lf 14864921996436) (lf 14864921996436)) (node (lf 17071647) (lf 21511577612) (lf 17071647) (lf 17071647)) (lf 27576901) (lf 211277))) (node (node (node (lf 9710085) (lf 27418204176) (lf 9710085) (lf 9710085)) (node (lf 6587435529) (lf 30120394836) (lf 6587435529) (lf 6587435529)) (node (lf 54368971) (lf 8597238751192084) (lf 54368971) (lf 54368971)) (lf 25168269069390)) (node (node (lf 53287563) (lf 25809682456) (lf 53287563) (lf 53287563)) (node (lf 10700453749739536) (lf 29973573668) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 32941386437) (lf 12254093272100) (lf 32941386437) (lf 32941386437)) (lf 33484826840)) (node (node (lf 47000211) (lf 24203257896) (lf 47000211) (lf 47000211)) (node (lf 13081309170838) (lf 11013942417416) (lf 13081309170838) (lf 13081309170838)) (node (lf 113307) (lf 23911755826) (lf 113307) (lf 113307)) (lf 199973)) (node (node (lf 19666403081742) (lf 7050092735397940) (lf 19666403081742) (lf 19666403081742)) (node (lf 34141732510) (lf 11701116228620) (lf 34141732510) (lf 34141732510)) (lf 64342693) (lf 210267))) (node (node (node (lf 10228231) (lf 7895337473710096) (lf 10228231) (lf 10228231)) (node (lf 31182900360) (lf 18275409928) (lf 31182900360) (lf 31182900360)) (node (lf 31863445189) (lf 22322114598) (lf 31863445189) (lf 31863445189)) (lf 124531)) (node (node (lf 23257750149) (lf 34131213336) (lf 23257750149) (lf 23257750149)) (node (lf 8202250803) (lf 29975142442) (lf 8202250803) (lf 8202250803)) (node (lf 36375) (lf 22301138982) (lf 36375) (lf 36375)) (lf 17557085600958)) (node (node (lf 28635900549) (lf 30108860456) (lf 28635900549) (lf 28635900549)) (node (lf 8739121689) (lf 11425707740168) (lf 8739121689) (lf 8739121689)) (node (lf 58043085) (lf 13494271379516) (lf 58043085) (lf 58043085)) (lf 201009)) (node (node (lf 25946305169) (lf 7472305472045110) (lf 25946305169) (lf 25946305169)) (node (lf 25953925280) (lf 12938067865612) (lf 25953925280) (lf 25953925280)) (lf 12674634408839208) (lf 200045))) (node (node (node (lf 4757210232804084740) (lf 7188490004479000) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8199099917) (lf 16797519636492) (lf 8199099917) (lf 8199099917)) (node (lf 6020121941324106766) (lf 31180509232) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 32947153589)) (node (node (lf 27824823947) (lf 8949358694788126) (lf 27824823947) (lf 27824823947)) (node (lf 8201194005) (lf 28369254448) (lf 8201194005) (lf 8201194005)) (node (lf 126615) (lf 13079533871146) (lf 126615) (lf 126615)) (lf 211867)) (node (node (lf 48049811) (lf 26891292726) (lf 48049811) (lf 48049811)) (node (lf 21594306541618) (lf 15961199517704) (lf 21594306541618) (lf 21594306541618)) (lf 30257295520) (lf 212283)) (node (node (lf 24337795717) (lf 7262025213843520) (lf 24337795717) (lf 24337795717)) (node (lf 14595962014340) (lf 11289065703438) (lf 14595962014340) (lf 14595962014340)) (lf 61182633) (lf 199555)))) (node (node (node (node (lf 71303) (lf 6344751189086224) (lf 71303) (lf 71303)) (node (lf 86569) (lf 34143796296) (lf 86569) (lf 86569)) (node (lf 27030030985) (lf 6625951826855956) (lf 27030030985) (lf 27030030985)) (lf 12814616116631596)) (node (node (lf 7048439726935172) (lf 7049264343574552) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31859235493) (lf 58540080) (lf 31859235493) (lf 31859235493)) (node (lf 11827525788405776) (lf 6626366291203108) (lf 11827525788405776) (lf 11827525788405776)) (lf 66973415)) (node (node (lf 19499129481) (lf 24203257896) (lf 19499129481) (lf 19499129481)) (node (lf 16792832788628) (lf 16246165788732) (lf 16792832788628) (lf 16792832788628)) (node (lf 65385161) (lf 25248690224) (lf 65385161) (lf 65385161)) (lf 212253)) (node (node (lf 41760403) (lf 105550) (lf 41760403) (lf 41760403)) (node (lf 17062723103) (lf 5992632050796556) (lf 17062723103) (lf 17062723103)) (lf 28625445) (lf 216399))) (node (node (node (lf 39129733) (lf 24196966416) (lf 39129733) (lf 39129733)) (node (lf 14103628297) (lf 8953903038656608) (lf 14103628297) (lf 14103628297)) (node (lf 54367883) (lf 16787446984724) (lf 54367883) (lf 54367883)) (lf 62770895)) (node (node (lf 44906123) (lf 26883428376) (lf 44906123) (lf 44906123)) (node (lf 20899323727888) (lf 29973585956) (lf 20899323727888) (lf 20899323727888)) (node (lf 8600134121530564) (lf 22032707620) (lf 8600134121530564) (lf 8600134121530564)) (lf 128635)) (node (node (lf 22293011) (lf 7472303592996904) (lf 22293011) (lf 22293011)) (node (lf 16930540702870) (lf 9639001331720) (lf 16930540702870) (lf 16930540702870)) (node (lf 128715) (lf 8316454993688626) (lf 128715) (lf 128715)) (lf 208165)) (node (node (lf 25677872783) (lf 25817022516) (lf 25677872783) (lf 25677872783)) (node (lf 8740698681) (lf 11701122520076) (lf 8740698681) (lf 8740698681)) (lf 27577895) (lf 207763))) (node (node (node (lf 43848327) (lf 7895474912664592) (lf 43848327) (lf 43848327)) (node (lf 61429931) (lf 16247762769928) (lf 61429931) (lf 61429931)) (node (lf 31863442061) (lf 22858985514) (lf 31863442061) (lf 31863442061)) (lf 64349875)) (node (node (lf 7189451020506244) (lf 22590017566) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 8201201189) (lf 15349720840234) (lf 8201201189) (lf 8201201189)) (node (lf 114393) (lf 12941557526566) (lf 114393) (lf 114393)) (lf 33354337)) (node (node (lf 14592727393412) (lf 7190004517333036) (lf 14592727393412) (lf 14592727393412)) (node (lf 16257413673) (lf 12937530990600) (lf 16257413673) (lf 16257413673)) (node (lf 65119) (lf 15968178839612) (lf 65119) (lf 65119)) (lf 197939)) (node (node (lf 13215790084240) (lf 27428165686) (lf 13215790084240) (lf 13215790084240)) (node (lf 11428729413) (lf 6909074999375884) (lf 11428729413) (lf 11428729413)) (lf 65393383) (lf 197999))) (node (node (node (lf 4758337233298133510) (lf 8947708622027800) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 6588484109) (lf 29967802382) (lf 6588484109) (lf 6588484109)) (node (lf 32132402831) (lf 12943194355762) (lf 32132402831) (lf 32132402831)) (lf 32943483573)) (node (node (lf 14177456430730) (lf 8738939655454750) (lf 14177456430730) (lf 14177456430730)) (node (lf 5552520258781471764) (lf 29981968432) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 23374409) (lf 16240641859626) (lf 23374409) (lf 23374409)) (lf 206089)) (node (node (lf 6414433838244998) (lf 26893914176) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 33341) (lf 11014211902476) (lf 33341) (lf 33341)) (lf 58983) (lf 209815)) (node (node (lf 15692245061797) (lf 7895481355115584) (lf 15692245061797) (lf 15692245061797)) (node (lf 101959) (lf 19073622030) (lf 101959) (lf 101959)) (lf 29153899) (lf 211867)))) (node (node (node (node (lf 68101) (lf 7189176125509648) (lf 68101) (lf 68101)) (node (lf 14103629349) (lf 28507678796) (lf 14103629349) (lf 14103629349)) (node (lf 15971962424516) (lf 11702187873300) (lf 15971962424516) (lf 15971962424516)) (lf 31871310509)) (node (node (lf 3938827) (lf 8738114216421400) (lf 3938827) (lf 3938827)) (node (lf 16243074880676) (lf 29982015556) (lf 16243074880676) (lf 16243074880676)) (node (lf 108179) (lf 22026412068) (lf 108179) (lf 108179)) (lf 31779433)) (node (node (lf 11014615144584) (lf 28498241576) (lf 11014615144584) (lf 11014615144584)) (node (lf 7664848407) (lf 16247776925758) (lf 7664848407) (lf 7664848407)) (node (lf 63069) (lf 13494268229680) (lf 63069) (lf 63069)) (lf 220445)) (node (node (lf 38133573644) (lf 108628) (lf 38133573644) (lf 38133573644)) (node (lf 17062194719) (lf 8174063136557068) (lf 17062194719) (lf 17062194719)) (lf 62247653) (lf 212309))) (node (node (node (lf 43326085) (lf 24465402896) (lf 43326085) (lf 43326085)) (node (lf 14107824649) (lf 15343537888264) (lf 14107824649) (lf 14107824649)) (node (lf 10891859469) (lf 8598475701782548) (lf 10891859469) (lf 10891859469)) (lf 17486886587598)) (node (node (lf 11805197) (lf 8950869717981208) (lf 11805197) (lf 11805197)) (node (lf 10774259140945426) (lf 16797525927972) (lf 10774259140945426) (lf 10774259140945426)) (node (lf 8600133718083732) (lf 12941294336036) (lf 8600133718083732) (lf 8600133718083732)) (lf 130687)) (node (node (lf 22309397) (lf 7261747114709032) (lf 22309397) (lf 22309397)) (node (lf 7664855577) (lf 10188757149704) (lf 7664855577) (lf 7664855577)) (node (lf 25475669) (lf 13494268229688) (lf 25475669) (lf 25475669)) (lf 204071)) (node (node (lf 7824008820894862) (lf 27696077876) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 17071665) (lf 12250870472716) (lf 17071665) (lf 17071665)) (lf 61198023) (lf 220075))) (node (node (node (lf 52240007) (lf 30102568976) (lf 52240007) (lf 52240007)) (node (lf 88621) (lf 15346491738124) (lf 88621) (lf 88621)) (node (lf 16245364197516) (lf 15965777612842) (lf 16245364197516) (lf 16245364197516)) (lf 125557)) (node (node (lf 73231) (lf 33327476766) (lf 73231) (lf 73231)) (node (lf 15717393957) (lf 28364546090) (lf 15717393957) (lf 15717393957)) (node (lf 108231) (lf 12941562771494) (lf 108231) (lf 108231)) (lf 197891)) (node (node (lf 14430743) (lf 24474840116) (lf 14430743) (lf 14430743)) (node (lf 5624718865320142888) (lf 12937530994696) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 130783) (lf 8601229849581628) (lf 130783) (lf 130783)) (lf 210231)) (node (node (lf 15418974875792) (lf 33333768246) (lf 15418974875792) (lf 15418974875792)) (node (lf 28642218693) (lf 8386818638116876) (lf 28642218693) (lf 28642218693)) (lf 33481412265) (lf 218023))) (node (node (node (lf 27017941639) (lf 7189177199251480) (lf 27017941639) (lf 27017941639)) (node (lf 14642600461) (lf 15972886433806) (lf 14642600461) (lf 14642600461)) (node (lf 16385086164110) (lf 13081975487548) (lf 16385086164110) (lf 16385086164110)) (lf 8742593090398388)) (node (node (lf 2285640201) (lf 8950595645378590) (lf 2285640201) (lf 2285640201)) (node (lf 24340417173) (lf 32002333744) (lf 24340417173) (lf 24340417173)) (node (lf 31769177) (lf 12942094397482) (lf 31769177) (lf 31769177)) (lf 206093)) (node (node (lf 9857674860046344) (lf 34141699136) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17070637) (lf 10189285632012) (lf 17070637) (lf 17070637)) (lf 124645) (lf 198981)) (node (node (lf 85543) (lf 28504533056) (lf 85543) (lf 85543)) (node (lf 60661447) (lf 12938336301070) (lf 60661447) (lf 60661447)) (lf 62248651) (lf 6765864145661968))))) (node (node (node (node (node (lf 5639) (lf 8947295231422480) (lf 5639) (lf 5639)) (node (lf 20217230544390) (lf 27432884296) (lf 20217230544390) (lf 20217230544390)) (node (lf 10890807817) (lf 21513658388) (lf 10890807817) (lf 10890807817)) (lf 65918635)) (node (node (lf 22722978441) (lf 24199063576) (lf 22722978441) (lf 22722978441)) (node (lf 25412589221) (lf 29969379348) (lf 25412589221) (lf 25412589221)) (node (lf 13040393801) (lf 31180509264) (lf 13040393801) (lf 13040393801)) (lf 33353271)) (node (node (lf 10884489743) (lf 28495620126) (lf 10884489743) (lf 10884489743)) (node (lf 32932981397) (lf 29980392504) (lf 32932981397) (lf 32932981397)) (node (lf 59093717) (lf 8175716430542890) (lf 59093717) (lf 59093717)) (lf 198933)) (node (node (lf 21649238665) (lf 34143796296) (lf 21649238665) (lf 21649238665)) (node (lf 25819441324) (lf 21511565324) (lf 25819441324) (lf 25819441324)) (lf 117349) (lf 209221))) (node (node (node (lf 5511685) (lf 24196966416) (lf 5511685) (lf 5511685)) (node (lf 14107824679) (lf 30118821966) (lf 14107824679) (lf 14107824679)) (node (lf 15971962423432) (lf 15962810114068) (lf 15971962423432) (lf 15971962423432)) (lf 122479)) (node (node (lf 37558923) (lf 7261195211407384) (lf 37558923) (lf 37558923)) (node (lf 6588486161) (lf 15347303339044) (lf 6588486161) (lf 6588486161)) (node (lf 6128138514200037396) (lf 16239836553252) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33484559065)) (node (node (lf 75283) (lf 7260372725164072) (lf 75283) (lf 75283)) (node (lf 33201942195) (lf 16248993536104) (lf 33201942195) (lf 33201942195)) (node (lf 113363) (lf 16792815695920) (lf 113363) (lf 113363)) (lf 218399)) (node (node (lf 81439) (lf 130174) (lf 81439) (lf 81439)) (node (lf 25819966622) (lf 6626088192068620) (lf 25819966622) (lf 25819966622)) (lf 62245573) (lf 213335))) (node (node (node (lf 6907426824589445) (lf 8739487532224528) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 22726396040) (lf 29966233608) (lf 22726396040) (lf 22726396040)) (node (lf 14649952781) (lf 12941315307556) (lf 14649952781) (lf 14649952781)) (lf 122092)) (node (node (lf 23257750155) (lf 8741137873420312) (lf 23257750155) (lf 23257750155)) (node (lf 32527967890) (lf 15349719791654) (lf 32527967890) (lf 32527967890)) (node (lf 42567) (lf 6626366559638566) (lf 42567) (lf 42567)) (lf 34291441343)) (node (node (lf 24333593221) (lf 8739765631359016) (lf 24333593221) (lf 24333593221)) (node (lf 7664849433) (lf 6625950216243208) (lf 7664849433) (lf 7664849433)) (node (lf 47693) (lf 16792815695928) (lf 47693) (lf 47693)) (lf 203051)) (node (node (lf 25946308241) (lf 34138553396) (lf 25946308241) (lf 25946308241)) (node (lf 11263474171670576) (lf 15961736372236) (lf 11263474171670576) (lf 11263474171670576)) (lf 60657319) (lf 204137))) (node (node (node (lf 9804456457) (lf 6344065068055576) (lf 9804456457) (lf 9804456457)) (node (lf 8199099941) (lf 15349712975884) (lf 8199099941) (lf 8199099941)) (node (lf 14919441935) (lf 41971760) (lf 14919441935) (lf 14919441935)) (lf 13096848483985460)) (node (node (lf 21378702987) (lf 24200636446) (lf 21378702987) (lf 21378702987)) (node (lf 7664323093) (lf 16797527500842) (lf 7664323093) (lf 7664323093)) (node (lf 114327) (lf 12254897004586) (lf 114327) (lf 114327)) (lf 205711)) (node (node (lf 40185479) (lf 30112006196) (lf 40185479) (lf 40185479)) (node (lf 16016939) (lf 8316449356544008) (lf 16016939) (lf 16016939)) (lf 15491736383648) (lf 205113)) (node (node (lf 10280715587439108) (lf 7895069038252096) (lf 10280715587439108) (lf 10280715587439108)) (node (lf 30791801541) (lf 6624851509913614) (lf 30791801541) (lf 30791801541)) (lf 33481411241) (lf 209269)))) (node (node (node (node (lf 69253) (lf 8736601314180112) (lf 69253) (lf 69253)) (node (lf 30914203270) (lf 28506630216) (lf 30914203270) (lf 30914203270)) (node (lf 5911824443228325896) (lf 21513674772) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 25028547102764)) (node (node (lf 5921439234722948) (lf 34131213336) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31859235499) (lf 29974151206) (lf 31859235499) (lf 31859235499)) (node (lf 10891858449) (lf 11429465836580) (lf 10891858449) (lf 10891858449)) (lf 65400503)) (node (node (lf 10884489737) (lf 7470929203451944) (lf 10884489737) (lf 10884489737)) (node (lf 16792832795796) (lf 15349993995324) (lf 16792832795796) (lf 16792832795796)) (node (lf 59093705) (lf 8316591358901290) (lf 59093705) (lf 59093705)) (lf 213273)) (node (node (lf 14863981684872) (lf 28508203086) (lf 14863981684872) (lf 14863981684872)) (node (lf 33325631) (lf 15964430192652) (lf 33325631) (lf 33325631)) (lf 27576869) (lf 212301))) (node (node (node (lf 18098693) (lf 30102568976) (lf 18098693) (lf 18098693)) (node (lf 14105727525) (lf 33341632596) (lf 14105727525) (lf 14105727525)) (node (lf 61709003) (lf 12939141607444) (lf 61709003) (lf 61709003)) (lf 66969323)) (node (node (lf 40705675) (lf 7472851201331224) (lf 40705675) (lf 40705675)) (node (lf 20899323729960) (lf 14525085546532) (lf 20899323729960) (lf 20899323729960)) (node (lf 29718055573) (lf 6626916047021092) (lf 29718055573) (lf 29718055573)) (lf 17144231350488)) (node (node (lf 47001235) (lf 7049403930012712) (lf 47001235) (lf 47001235)) (node (lf 16930540709030) (lf 5990982246471688) (lf 16930540709030) (lf 16930540709030)) (node (lf 108235) (lf 16791473516594) (lf 108235) (lf 108235)) (lf 202021)) (node (node (lf 10069198377856014) (lf 7190830224801844) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17480567057566) (lf 6626363069977612) (lf 17480567057566) (lf 17480567057566)) (lf 60132005) (lf 212315))) (node (node (node (lf 10231303) (lf 8739762410133520) (lf 10231303) (lf 10231303)) (node (lf 31182899336) (lf 28355633160) (lf 31182899336) (lf 31182899336)) (node (lf 31863445133) (lf 12941583743014) (lf 31863445133) (lf 31863445133)) (lf 30729779)) (node (node (lf 27560059533) (lf 22590017566) (lf 27560059533) (lf 27560059533)) (node (lf 7664330277) (lf 14523744937002) (lf 7664330277) (lf 7664330277)) (node (lf 60951) (lf 15965226033190) (lf 60951) (lf 60951)) (lf 17557083503806)) (node (node (lf 12389946041476) (lf 33330098216) (lf 12389946041476) (lf 12389946041476)) (node (lf 7664325145) (lf 11700577260552) (lf 7664325145) (lf 7664325145)) (node (lf 30122813644) (lf 8176268602279996) (lf 30122813644) (lf 30122813644)) (lf 203057)) (node (node (lf 30241272465) (lf 25817546806) (lf 30241272465) (lf 30241272465)) (node (lf 50691232) (lf 15961736376332) (lf 50691232) (lf 50691232)) (lf 12673603213496360) (lf 203117))) (node (node (node (lf 4758336132710927364) (lf 7258858749180952) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14645746219) (lf 29972569102) (lf 14645746219) (lf 14645746219)) (node (lf 6020685853485732878) (lf 31717382192) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 33484557013)) (node (node (lf 10877042234502) (lf 7050089782607902) (lf 10877042234502) (lf 10877042234502)) (node (lf 15719492133) (lf 29979867184) (lf 15719492133) (lf 15719492133)) (node (lf 8670640303869078) (lf 13491852304426) (lf 8670640303869078) (lf 8670640303869078)) (lf 198921)) (node (node (lf 41758343) (lf 27696602166) (lf 41758343) (lf 41758343)) (node (lf 21594306541610) (lf 16236078473224) (lf 21594306541610) (lf 21594306541610)) (lf 52837) (lf 215355)) (node (node (lf 24338844293) (lf 7895343916161088) (lf 24338844293) (lf 24338844293)) (node (lf 15695473642116) (lf 6625951021549582) (lf 15695473642116) (lf 15695473642116)) (lf 33481396905) (lf 201607)))) (node (node (node (node (lf 75399) (lf 6415119933788176) (lf 75399) (lf 75399)) (node (lf 6587436581) (lf 7895482965728332) (lf 6587436581) (lf 6587436581)) (node (lf 31325523593) (lf 11289879398420) (lf 31325523593) (lf 31325523593)) (lf 25028545517612)) (node (node (lf 7048439728771718) (lf 7190001832978456) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31855037069) (lf 58540088) (lf 31855037069) (lf 31855037069)) (node (lf 43603) (lf 6696735035905060) (lf 43603) (lf 43603)) (lf 66973367)) (node (node (lf 21647138445) (lf 24471694376) (lf 21647138445) (lf 21647138445)) (node (lf 93751) (lf 16247776401468) (lf 93751) (lf 93751)) (node (lf 56988313) (lf 21000240) (lf 56988313) (lf 56988313)) (lf 215325)) (node (node (lf 41760395) (lf 34145369166) (lf 41760395) (lf 41760395)) (node (lf 16543263) (lf 11288797267980) (lf 16543263) (lf 16543263)) (lf 30722629) (lf 221519))) (node (node (node (lf 43324037) (lf 6767925729979408) (lf 43324037) (lf 43324037)) (node (lf 7663276553) (lf 34150087776) (lf 7663276553) (lf 7663276553)) (node (lf 16108059989642) (lf 8386819711858708) (lf 16108059989642) (lf 16108059989642)) (lf 66969295)) (node (node (lf 53302923) (lf 8950594840072216) (lf 53302923) (lf 53302923)) (node (lf 10700453749739536) (lf 15972892200996) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 7755433910044820) (lf 15964957601828) (lf 7755433910044820) (lf 7755433910044820)) (lf 65147)) (node (node (lf 13906453) (lf 7894516061208616) (lf 13906453) (lf 13906453)) (node (lf 8668436843023510) (lf 6624438387743752) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 104091) (lf 8386823738390578) (lf 104091) (lf 104091)) (lf 197927)) (node (node (lf 25677346447) (lf 26890768436) (lf 25677346447) (lf 25677346447)) (node (lf 8740698673) (lf 8174475453420556) (lf 8740698673) (lf 8740698673)) (lf 29150759) (lf 211297))) (node (node (node (lf 52236935) (lf 8739899849088016) (lf 52236935) (lf 52236935)) (node (lf 31452124810) (lf 16385201724424) (lf 31452124810) (lf 31452124810)) (node (lf 31867640461) (lf 12942120613930) (lf 31867640461) (lf 31867640461)) (lf 64874163)) (node (node (lf 14041896524426) (lf 8948396622106654) (lf 14041896524426) (lf 14041896524426)) (node (lf 8201201173) (lf 14525355555882) (lf 8201201173) (lf 8201201173)) (node (lf 111303) (lf 22301143078) (lf 111303) (lf 111303)) (lf 33354305)) (node (node (lf 14592728181380) (lf 7471479496140844) (lf 14592728181380) (lf 14592728181380)) (node (lf 16257413657) (lf 18274607112) (lf 16257413657) (lf 16257413657)) (node (lf 48671) (lf 16243057795132) (lf 48671) (lf 48671)) (lf 202035)) (node (node (lf 15414813339792) (lf 27696602166) (lf 15414813339792) (lf 15414813339792)) (node (lf 11406618723912196) (lf 12938073110540) (lf 11406618723912196) (lf 11406618723912196)) (lf 61198025) (lf 203119))) (node (node (node (lf 4758337233298133508) (lf 6344752262828056) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14642600485) (lf 29967806478) (lf 14642600485) (lf 14642600485)) (node (lf 16385086166214) (lf 25274906680) (lf 16385086166214) (lf 16385086166214)) (lf 17075377129684)) (node (node (lf 14177456430726) (lf 25811255326) (lf 14177456430726) (lf 14177456430726)) (node (lf 25414690469) (lf 58499120) (lf 25414690469) (lf 25414690469)) (node (lf 31765077) (lf 16378081337386) (lf 31765077) (lf 31765077)) (lf 208137)) (node (node (lf 78361) (lf 27430787136) (lf 78361) (lf 78361)) (node (lf 31285) (lf 6624438924614668) (lf 31285) (lf 31285)) (lf 24342023425124) (lf 211265)) (node (node (lf 15691170269828) (lf 8739906291539008) (lf 15691170269828) (lf 15691170269828)) (node (lf 20746823) (lf 12938336296974) (lf 20746823) (lf 20746823)) (lf 28628523) (lf 213375)))) (node (node (node (node (lf 3412485) (lf 7892863572529168) (lf 3412485) (lf 3412485)) (node (lf 7663276583) (lf 30118297676) (lf 7663276583) (lf 7663276583)) (node (lf 14870436743304) (lf 6626364143719444) (lf 14870436743304) (lf 14870436743304)) (lf 62245581)) (node (node (lf 11278859) (lf 24199063576) (lf 11278859) (lf 11278859)) (node (lf 16241060825228) (lf 31197053032) (lf 16241060825228) (lf 16241060825228)) (node (lf 109141) (lf 12941289087012) (lf 109141) (lf 109141)) (lf 31779385)) (node (node (lf 19498866824) (lf 30108860456) (lf 19498866824) (lf 19498866824)) (node (lf 15986880039) (lf 29981974596) (lf 15986880039) (lf 15986880039)) (node (lf 42571) (lf 25253935152) (lf 42571) (lf 42571)) (lf 210207)) (node (node (lf 38141962252) (lf 34146942036) (lf 38141962252) (lf 38141962252)) (node (lf 25954184863) (lf 8314800625960972) (lf 25954184863) (lf 25954184863)) (lf 64344805) (lf 214357))) (node (node (node (lf 51714693) (lf 7050087903559696) (lf 51714693) (lf 51714693)) (node (lf 22726658697) (lf 29972566024) (lf 22726658697) (lf 22726658697)) (node (lf 10354461197) (lf 16787446997012) (lf 10354461197) (lf 10354461197)) (lf 62773993)) (node (node (lf 20193805) (lf 8739900922829848) (lf 20193805) (lf 20193805)) (node (lf 32662973107) (lf 14522670142502) (lf 32662973107) (lf 32662973107)) (node (lf 45651) (lf 8175715625236516) (lf 45651) (lf 45651)) (lf 33349183)) (node (node (lf 4974933052512019460) (lf 7895065817026600) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 16255315509) (lf 11703821554696) (lf 16255315509) (lf 16255315509)) (node (lf 25475661) (lf 25253935160) (lf 25475661) (lf 25475661)) (lf 207143)) (node (node (lf 7824008685366414) (lf 8740316997789748) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740172337) (lf 18805186572) (lf 8740172337) (lf 8740172337)) (lf 61197991) (lf 200035))) (node (node (node (lf 43855495) (lf 33323806736) (lf 43855495) (lf 43855495)) (node (lf 6588487205) (lf 14522663326732) (lf 6588487205) (lf 6588487205)) (node (lf 16247378252940) (lf 16240655521834) (lf 16247378252940) (lf 16247378252940)) (lf 16271059509)) (node (node (lf 10607664647) (lf 80926) (lf 10607664647) (lf 10607664647)) (node (lf 15717393941) (lf 15971283161130) (lf 15717393941) (lf 15717393941)) (node (lf 126675) (lf 8175715893671974) (lf 126675) (lf 126675)) (lf 199555)) (node (node (lf 8138247) (lf 26890768436) (lf 8138247) (lf 8138247)) (node (lf 5624718383880622104) (lf 18274611208) (lf 5624718383880622104) (lf 5624718383880622104)) (lf 114335) (lf 213303)) (node (node (lf 84517) (lf 34139077686) (lf 84517) (lf 84517)) (node (lf 30789702341) (lf 8597924872222732) (lf 30789702341) (lf 30789702341)) (lf 65393381) (lf 199029))) (node (node (node (lf 27022135943) (lf 7470652178059288) (lf 27022135943) (lf 27022135943)) (node (lf 8199096845) (lf 15346493835284) (lf 8199096845) (lf 8199096845)) (node (lf 8389164117101710) (lf 13494292351036) (lf 8389164117101710) (lf 8389164117101710)) (lf 16868812368052)) (node (node (lf 6581132813) (lf 8739764289181726) (lf 6581132813) (lf 6581132813)) (node (lf 32930883237) (lf 32807643184) (lf 32930883237) (lf 32930883237)) (node (lf 25473561) (lf 16240641863722) (lf 25473561) (lf 25473561)) (lf 197903)) (node (node (lf 9857679021583380) (lf 27701320776) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25953659565) (lf 11291505739788) (lf 25953659565) (lf 25953659565)) (lf 120551) (lf 200005)) (node (node (lf 20210784423430) (lf 30115151936) (lf 20210784423430) (lf 20210784423430)) (node (lf 54365831) (lf 6909075267811342) (lf 54365831) (lf 54365831)) (lf 62248619) (lf 7047339124469776))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14b92c25b996de4878b2214496a62fb8176528949a09f893e25189425b587e621c8c2a3e58f9a36f8dc63a18e9a12886d205281462918f5a3768e06089856509fd6ae14396c61df807a383852e4b096e65b78b2214496a62fb9b464888c1e3e58f9e36f8dca3a18e123f184a2333800600586b209f52234b096e65b78b222fb96ae307855e6e88f99487cb463254e0f0fb8b462d48c95143d2c25b996ae52792aa181967a5af850e01e85260fb9b522d196d65b6894611c8d424879b6e488450f4aa96be17b96b6181967a4b096e66d1966a013850e6d496d62cb894638587b621c8e0e22396de2d49b4b2ff8c49383d66a1439b525b592c25b98b2e4aa860659e804e2519b4617b96b65af8e161ed825232796ae5a99b4a2d483ee0079b4e36f8e0e3a58fbe09f8cc605f86b21ab85596d3c13e4aa860659e85ee5ad82524b096e632796be6d18e863aa84a215e8bf218c96e25a68b861074e170948c9e3be8f0636f8dce3aa8e163f29baa15e5b4b5b5966a6d396dd143d2aa181967a01385ee5ad82524b096e632796be6d1850e14a83de0f896a65b78bee04f8b221288e863a38dbe3728e0e3e58fbe3ab857a6d2887222396d61f9893e6eaccc61a4827d6d2cc225b752ab4b096e66d19bde5b58b2e6d28b525b79b8e59a88ba22392aa1439b4e5a95b8f01e85260f95b4f2fb9ba96d2d2c25b99bde5b58b2e0fa83f2143852614a803a02096a659a96de59e813e2fb888e25184a21ed8e863f68ef94b0cb5a6d292c25b1860a14383e94b0db4a6d3851614496ae6eb81626b584b65b88afe6ec969a2db92c217f96be5ad877e10f9b8e6f552c359a96de6d19bde5b588ba22392c16ecc0b61075baf59a9b465ab967208f81fe41386126da5ba33f78e996e3c62e18c969a105841a00a8afe12d5b4f6d28b5a0fb80221295b4b2d696a66d283ea17f860a6ec96b56d2db4a6e39b4e5b15b8f5a99b4a5b78bee18285266f7966a5b5813e2238b266e85b4f5a98b5a1b886ce15096b601e85fe0fc5b4b5a98b5a14a96c61b396b617f9b5600983f16d1c5966d39b8e12e9bae0fc80266d296e66d19b56145852a5ad96a66ecc6ce5b15b4b1659b4e6eb83f2020967a01e966a00e9b8e12e9bde5b58b2e17896c6143852a5a996de6f6813e22384a26d99b496ebdb8e2d696e66eb966a1499bb16ebdb8e12e9b4e2d49bae5a996de6f68b0e1659bde5b59bab04f888e6e8cc223e58dbe3a184a16e3db4e16596ae0fa83e62d4807a5b79be26e85b4f1659b8e5af9bd25ad9b4e5b985d66f05b8f5af9bce5ad85966e396de14a9be56e3dbb65a984ba6f396b66ea96c6149966a04f9b8d6f3c4ba6ed96a61b396c6149966a04f852a5b79bce5af5bef1208c956f3d6a66e3cbee1288e8636f8e966e35bb714396c66ea9bce5ad4fa73758fa56eadbb60969ba96edc5966ed5bd76f5855d6facfda39b5be75b185c6172967a5b9825a6d55bc359e80820969bc16ebdb466e89bae5b95be313e96696eadbaa59e5bdf0228b5e0fc5ba36d196e616583e60209ba259e5bdb6d196e65b785962f98bee5a99bae0f9802212b5baf1439bb16d1d6de1658b5a0fa83f200e807a022808259a96d659e9b462fb9bad6d1d6de2c9888e3088f9e3728f026d15baf6eb96a56f5ce9e1008e773728e756f4c59616885a659e9bca5b95bcf5af859616685a216996c659e96e61439bcb0209bc72d683f502ec0ba23a8b822005bc30fd8afa1635bb36ec96c56eddb566ed5bbf1579bbb39b8fda3a55bb75b99bb317296bd6ebc50e5b19bab17196bd6e9c07a59a80225ab84fa6dc96dd6e8c5d65af5b9f3a585616e6cb5a32a83f600985896e5c7861575b936de88062e85b8f10a96ae6e2c78a1575b871dc855d6e0ce726dfcfde3a25b7b0228b5e1f75b770228b5e1f85b732ff84b16dbca1625d5b6b0cd96796d9cfda3a15b636cd8f8339b8dbe3e08b99231c02a12b48bb2318a5222e486321888bd37ecf6a37e5b5f37d9b5b3f48f016d5ccaa1635b530228b5e0fb4e5f3f48e5d6d3cb5a32a858e00983f56d2cefa6d1c27a1ed5b4330284ad6cfc48218296da5b98b162d98b996ceca922838acd6cdc09e1015b333fa8e3d07bc9a23918fd63d441eb07a802a07b5b2f32a85fe33e5b2b0268b6a1015b2732a8b3e33b5b230588bfe12d5b1f2e18bf631e5b1b2ac8d9629a88ed6b9cab22888ad157acab26b955e757a95e62775b171d79565213cb6a102484321389ae2105b132598b561f95b0f3018c0229d5b0b28b831d6c1ca2e0c84ba73f88f392e8cba62b78ba16c0ca8a253833e6bfcf3e6becfd638b5af72a0833e2b19af338a8fe23dc5aef21588916b8ca1e2ac9ae22948ac96bac2960c75ae721688f16b8c7f22ac88f16b7cab22a58ac96b6ccb21635ad730284b56b4ce3e3fa8e196b3ca320c85acb3938f7a3fc43271bb86d90c5c32626d83153cccefe3f78f316b0caae6b05ac715d86416b0c722056c2c20d54153054815a29d5abf01d81a5) (ReplayFast.packedGroup 6 0x1909c9b1b68ebf3af9c973f88ed9724c92e1ea89493aecfea3ae4ad32898ad1723cd2234a8b09722cab22878ac93cacfba3ca5c8703383016b1c2720bf4d0b342867e6b15c8315d832525cc29625c5c7f054803571ecd1e3565c7726682f971cc0ce0be5c6f2d183e971ac9f62498ac5528c9325284e533bd8e51719cf76718cfd63885c5f3468d122c24fc73f48fc5716cc6e23b5c132ae87460dd8a723664e3f7048e3d715c9fe2a89ad20d55c5335d8d722c25c4f24d8d7232d5c4b2a8891a2b15c4724c8a9a25c5c4324c897125ac7ba25a5c3f24c896970ec25a1605c371ba834170cc34270bce2a3875c2b0ad9ba60d55ad36b482fd04cc2b63ce412f04b801e04c5bd32ef9bd1709ccd63388b09708c2726f8c92e6f85c1f3179c1b3198b09705ca320c65c133fa8f6d703ca326f3432f0cb81ce0dc5bf727c892e6fd5c0b3479c0728a8bd23584fe73fa8fe5700cbd23255bff2f48c916fec7f22124f3b2ab871a0d54f133ce8fe23c44f3f3f58f3d3fbcfe23fb5bf725482fe6fccf3a3f88e1d6f9cf3a3f88e416f8c9526f6cf3e3f58e2e0d05bd33458aba2ea8b0a35d8c5e3655bcf0b483196f0c9323379b0e2c24e4f3de8e4d38acfe238a5bb70b49baf34b86616eadac26e9c3426e8ce3e3fa8e256cecab26ce5b933459b8f3399b8b2858d596dbc9fe2b15b6b01883c96d5ca9a1ee896d6d3c1566d05b472e38b8a2775b3f34b8d995b8cafe5afc0aa10756af05581a15a4c77a1574e8b3a28fde3a685653f3ce5a3f78e9a1584dbf36f96e23f396be05296925ab84563968fde3a69b896c6ca2a3564dbf36f96ad12ccbfe055852212c567b1569ba2396549f18d8b6e527521f2df8df13f3cfce5b196be05296925ab845659e921d3f3d6be05296925ab84561708fcd06dc16a29d41af06b802206d56e728c831d487c14a5a483c60f08b3248796e5231cb8630288c6109567b052969217d85f25b9967a2cc9b1301683cd5b8d6be052969217385d259e96a65b956df2d58cf15b6cbf25a64fcf0528fce5a44e6f0278e6e1018ade2b9949b0f1949a5a64e6f39b8e723f68fde3958e8a0f18ae25a64fcf0f18fca0f08b2a5b98fce5b740b307780b227756b726b89b26c656a709686026d5569b05184a159cc36a1d354a32a48971527c43210047b722387b5526db663954f0b3da8f094b0dbea395489f06c889e22b8a751fdc7f600d52ab25187b1488c02a00c84262c0859136fc14a5a484ba13a84be13b8dbd487c14a5a4803a018805a5b5967a259825a0aa4fcf2d2814a5a4803a018805a01496d659e966a2598e0d3f2cb3217783c53e8cbea3074f8b28489dd3c1c08625982a93becc362c24dd70219b11359cdd63f34d5735589b23594eab3f48f8937cc0b610948a33f78df1052c8a205283d26d192d53a1ce8e39d9b35228c8a24a94dbb36e8019384c1fe1564e0739b8fda3a58559370cdc200648a35ab88a22d496de13296a62bd84ba13e966a05584ad228c4ba5ab88a25b184f213084f636fd66a5a996de0559b71228c4ba5ab8dce59e88a200e804e017966a5b58e065b784ca36f4e0722a81b607d8e05228c4ba5ab88a25b784fa132966a36fd6a605584a5332cfd23e748a312e8dce59e9b46228966a01e83f618285ee5b996b65af8e1236f8e0621c88aa5b58b2e3324e07373967a01e83f618296e638481b2053967218296e617b96b632796be052842a6d18c4a2fd96e238196da1268b163508cc66cf8fc23f78f85381d6ae052842a120969a2db878a6cd8dc76ee856936fc4ba228966a01e83f65af85ee5ad860a5b98dce59e81f636f887206d4dbf01e8e120948c9e0529b463818dc636f96da3aa848215e86325a64e1324f89465b58e0f22a87e5371cd422c58c9e052842a6d18e163318dda3f096d637188aa3e19b91381cefa37696d622a81b5376cb2e25187b5373c08218183f5228c4ba5ab84c637296a5226c8a22268a75372cbfe12a414b5ab814a12e8dca0fb807a59a84c66e996a5372c14a12e9b525b59b465ab8b0e2d48b5a5b796e613e84ca13d966a5a996c601e9b8e055860617b967a5ad96be06c89460178872332ce161ed450f3f68ea9052d6be3328b52052966a14396c63728dce37683f1373c14a59a850e5b180826da4dcb3328b5214392c25ad8dca38383ea020861d372ccca14396c614586ce5a94ccb3739bde02296ae14396c61df92c25b996de4878b22052966a6d18dca21c87e624f9b6a17e96b63278cca3f08dc63a6817e1594dcb3739bde14396c6052966a37296b6376c5fa6da4dcb4b096e65b78b226d18c9e3768f9e3728fc630a4ddb4b096e65b78b2230b4dcf4b096e65b78b22052966a5b5888e3768dce3e88c2d376c14a59a96de4b096e62c8850e5b1921e6d1833659e80820fc85fa5ad8c9e3f28c2b34f8cc1250cf023728f9e30b46d33c1827f3ec8fc9052c50e5b1807a383851214b96a648783f2052967a17e86ce5ad414b5ab850e5b1877e01e8e0e)) (q (ReplayFast.packedGroup 6 0x3459c057abca7a2b15eab31b88ed7a9cb727145ea33668da27398d6235d8d727a7cb722cf8b097a6dc523655e9701e83f57a4db327785e8f2d28bf62c25e8b2f78d617a1c7427148d997a0c0ca6ca4c773c38e6931ccc7631c8b0979fcb4e1f75e7b1ea827a3ee5e772899add79bcd963668c4e1c49e6e2385e7320089dd3b4ca866bb8ed22525e6f3cb8e520d65e6b3899b323c99e037808ef5799db320d65e632c08cf1797cb561f55e5b05381a1795c7f223b5e530cb8285225ca422255e4f31b8d95792c8563d65e4701f87d9790c9da0c65e3f29b88bd78ecb561f85e371fb88d578cca3278bcbd63585e2b1f88b4e22f5e270438315788cd163655e1f04383212f3cbce2c25e1b2d787e56c2c11a6c25e172488ac56c9c6166c98629784c9da0c85e0b7828951783dd02782cba6781cf722b15e0326688d977fc72e75b5dfb02a849177dca1e2b65df338a833d719dc6671a5def27488fd77ac2ba1a49ac5779c74a0dd5de31cd9d11777c07e1f75ddb0ad81c20be9da37189da1775c9da0dd5dd32f58d5571dc7ee0709c767685d7375c895171dcf16208482720988222519c751f1ca1233787c670f5dcf0288121772c2b60d4c1c20d4429f048802e0a75dc73ca8e49089c1ba0895dc301d81a176fdbf20bd5dbb349857e32d5db72c2886631888ed76cc06a0485daf00c829d76acb0233b5da72098f133c48949768ce460d45d9f7238d95766c7a622e48e76c388e621b5d971fc88f1764c2ba1a48301763c7ee2365d8b01c87d93f8c2e63f85d872888ac9760c2b63bd4ed33c88f410b5c2d600d4d672d587dd340ccc21ae8d663b44cf73408afa33d5d7f2888ad959ed67a0f2481f3c4881d708ca8e09c9ac61ea9c2175ecd2e3665d772f6884175cdbf20be5d4b2a48a0e2b25d370228b5e0fd48d721588d573ac5fa120866571aca8275a5c2b2748d61708dbf27405bc32d087d56dac7f220e5b2b1a39d496c0c06a01c896d6bdc2e66bac0ae2774feb1f39c3d3f8c2da00d4fdf3349bc10d4caa60d4428728682853f6ca327474fd72a29ce93f4caae70a4fc32a29c21385c5a63854fbb24b9b013edcaa26bd4fb31789d353eacaa271a4fa32cd9b693e6cb123e847b72c987b53e4c4526ca4f7b2869ae90d6caae0d648db2a988d9254c92e254494b24b89493bdcaae0d4435f2ab835d360caaa36048e32a988e1235caa623548df2a988dd3b9cef63b94f5f3de8f5d38dcf7a38d4de73f48de53b2cfd23b24aef3f78aed370cfde3704f7f3f78fc13bfcfde3bf4e5b3f78e593dacfde3e64f233ee8f21382cfba3824f533f58f513d5cfe23d54f1f3f88f1d3accfe23ac4f5b3fa8f593b5cfea3b54eeb3ba8fb53d9ceea3e44f0f3ba8f0d380cf6a3804deb3da8de93b3cfb23b34dbb3f68db93d8cfda3ea4dff3f68dfd2bbcf7e2bb4a473d98a453d7cf622914f5b3d68a453d5cf5e29149a33d589a13d4cf522684f4f3d389a175bc2c20d5caae0d55d6b27f8ac72a88ac525aca122a68969759c2ca0dd5d6328c9d09757c3a67294ddb0178dd96cbcb5a6cb5b9b17f9b9932dc93632d426324e82612b3cab22b3497b24c897925bc93225b497724c897523ccab623c4adb2ac8ad923dcab623d48ef2ad88ed23ecab623e48ff2ad88fd369caba3694d972ae8d95367caba3675d5b0b49acd0decabe0de43732af83710ddcabe0dd4d9b2ae8d99368caba3685c4f3489c4d755ca1e6b75d5335d8d723199bd2753dc26355437f2af837d752c2ba6dbc9fe2a883027199b6d751c85a22f5c570ad9c55750cbd23545d3f019811d74eca927225d3717585e66595d333568d6274bccd26f442870c683220a19ca10cbcabe0cb5bf71a382ba6fd5d2b3458d613c0cc22332ccca3c05d2732e8d55748c2d20c75d1f3458d5a3588cd66f45d1b32e8d59745dc320bd5d132ab82b60d55c372a2827270d4f173f58f15253c92e09c9c366bf894d743c0d61a98fed38ecef638e4fef2a282720bd9c2e70d4eaf3f48ead3b6cfee3b65d0b3478d61741cd6e1cc9c812b5cab20e48ad56cfcabe1d29b3d740c92e2535cff05f834573ec26e2a28cbe6fd4acb2ac8ac973dce2a3bc584f613978e0cd9a4173cc7ee2085cbb2a39cb96f8ca8a6f85cef28c8d5973ac27a6f85ce73458d59736c27a0d04dd31869cda187401b0068f6a3745ce32ce8b09737c2b60bf415b2ab873a0565cdb02083ed735c1120c55c5b1fc9c593d1cf7a3d14f273fa8f250c1c06606842f70c1898a0bd4ad32ac838a2b45cd324b89ee09e8cbe2a2895125ac93225a5b5724c9b55733c9b62768d59732cd1a2ea8d516b1c9f26b15cc7670888a5d341cf0b28abe0e083720c8831a07382827285cc309c834125cc93225c5afb70b82fd388ca8e05f8e226be833d0a6c29a0a2803572fc6ee09b834172ec17e0cf5cb72168a7572cce260d1465f09e8a8a32f9be1196c65a276865d72bc2d2286831972acab22b45b070449b05729cab22b55ca304080f200d5c9f) (ReplayFast.packedGroup 6 0x39a8fa67eb8be63074fcb6e78491375c9c627289ce26a8fa20f08fca579805a57f88aa3759509467caba2af92461cd919d49ed4aa54596565908ea32599fbd322e03252e8c8a49e8ea149fc75a559527b554927a2ae8abe1d695661de92f549ec7661bf954e12e8ab62af955214e8c7e55d8bf249e81ea53881468079fd549ecbf212e8ab62af81f60639fd6156800e0518e9e5388e7607c80b6551905f2db84053a8e03255b94ba12e859641782ee49e87665568ea2554527b55b89c62ac8abe26a951a0ed8236520849e55a884a2059231417d51a2ac8abe41783ae49dc2361274ea33518ea21b0505f55b8ab62718ab22af89aa54683ae067823655a884a520881649f927a24192753a8c55e3b38ea13ebc78a5564c8b80c94ba3eb9552146956205584ba2ad8abe322a04e55d905e5518b6e4bf94e207a81f207d80926ee52ff02784066fa8e966e5505f81395762ada002538905e8149235417d55280094e22ac848652082064bf905e2f58daa41852ff81395762ad8ab2067956a23393124c8891a2f692fd322c52255c9b9e322601f08395696e7cab62aea01d55cc4ba2ad8abe55c94e207a822e5465573551956e5549fd2124a0213ebe03252e9552148957205584ba2ad8aba8098fae80094e2815956e6e79576807cc0a8075b9f2ad8aba2af8bea2d991c24cb8c520708f626e7605780094e22ad8aba81395764cba05323395693ebd552551849281395762fa8fad813cab62ae8c0a2dc8c793ebcab62af8fad812c2361234faf2db8c523eb8f6239d8e961018562024809e07d81e253860470589ad5810c31e0ec603f1b395d180ec2f244060373db9ead80cc3d2490602b80a8d6180bcab24a6602b3568baa70960272ae92a17abc9e67ab60232ad8abe46781c248d601f2e18c79806c632498601702881e1804d59a14494c1803c1467f5dfd6156600b2e19bb1801c0520f060032ad8abe05880b607c5ff77fd9612575845e5565fff28c8d617fec5c617399897fddff657c84665545ff7115847255b5ff334e95f17fbca2a28c81297fac16212b5fe703080b623c5fe32d99fe17f6c13e7f65fe32c79f367f7c0520f25fdb2fc85627f5db7e1285fd30278b6a6eec5626ee84057f3cade2b98c217f2c0e27f1cf0e37b464319e86417d9c06608a9f6531acc6a1fe88ed7f0c7ce22c5fbf20c8b4201c87e1095c25605780357eec9822669fb72b18e3e0d55fb35e0993e1419a457ebc4aa12d81561515fab01c8b4220c87dd7e9c51201e81b17e8d95613f97955ced73a65f97b213a9a415cedfa25e384e65ce5fa313f84f26525a9718a825a1645a1f00880320a85a03007802e0a857c710e844664f57a75e99a0268784da5f15a03137850a5d857a76a59a0213897a57e7c06e7e6cb520fb5e0b2799e097e5cd465e65f9335199f97e3c3860dd5ee32799ee17e2c6ee3f55f872d683e97badeea3905f836bc8345781ce2a7815f7f30284a97dec2ba3b9c9fe3b95113444869219f910d444d1121a892b97ddc9ee1975f732d483e937cca8e061834928dcb8637c48df2378a362b15f6f3678da234a9c517dacbda6fe5f6705381a57d8c1560694aaf020808a25b4a3f3928f2a3918aae07087ee3d48a3e2365df3390817e2a39df17d7ca0a0bf5f5b33c8b5625b5f5721a80357d4c8fa23d89d629b837d6d5ca126d55f4f01d807e25b5f4b2ce84957d1dc8e36840f704180f600d5f0301e9f017d0c14e0795c677199ac57cfcc6e2168c9223b8bb22f189d27a65b6f2499b6d7cecc6e3245f372e78f6639a5f332f68c917cbcc761eb5f2b2798a823909b3238a8ba63db833e74088862b15afb3118c953addcd209e86ee15d8eb53b9c26e2a09afa72f4ec33b98ec277f42df29a8d9d0b5c2de0b55ad309c89f26b45c9b15d872e7268ee5457c9ee280915d775ddd62b389b226d9c117c9c5466c88535775ca5a295874677587463665f2326c8d997c7ca967295d9328280ce7644ee70b09f1d268cee62684ec33938ec17b1dec60d75f1f1cb8d096b4c2c26b49d6d3adceb617a5f1b3978df57c3df0e7c79f1a67584fe5d45f1f12f84ea139975d7c6c4ce13497817c3df0e64f972e13699257c3df0e5ca84f264a5f1712f84ee1399a117c4c4ce1359a457c3c4c6130973167cda4e5e584da67c5f0b0ad9ad27445f0702187e56dbc0ce6db5ddb0339dd92ddcb7a2dd89dd458c9e627c89ea4585f032d4852e0fd5eff2af8aba1d85efb0ae82fd7bdc7aa7405ef332f90693d1d0c636a90b93adcf463ad4ebf32f9189190c2ba15d87323439d063af86416dfdb7e3a65eef7af88397b0c26e7b05eeb38a83457b9c2b67788e4634f9c626b15ee338f9ead7b7c6b20abc0ca0bd42a70ab80260a94fb7248817e3ed5d533458d9a7548da11efc7be30f88b17b6cb7e1095ed700881217b4ca2271e5be70d59be62545ecf38a83417b2c07a0685ec777188e17b0c67a0bf4ebb3ae8e197afc0721f95ebb2d68ced7adc7121e55eb3))) (q (q (ReplayFast.packedGroup 6 0x2ac8abe57e8e6e560876e52281fa02580da0bb952a08f83ad1dec77a5384b0f80081622d8848d1ded576554876604e8e1207f8e9e3a58e9a39d8de637f88a239b95461db948200f8096038818a072890255a476f1218c911dadaca360475f4b08e6d1b5c00a37586d6322876e577876a57546d700281e205d86d614d854649c875e2ae8abe1de851e1d695351decbfe2ac8abe1de83b2043848e1278b3a2df8b0a15f922212d4a4b31f8fc91d7c75e49c875e2ac93fe1d78aba502875e36a940227289aa78b475f0028a4a1d78de22c34cc33278cc1378c71e2ae8abe1c5871a4764c8b0028b0f4c495e1292c9ca2738dd6198477b2ac8abe0ed475f2ae8abe1d746d70f4927200286ea582878a577451b36c9299002caba2af86fe002851a0f4860649c86d61c6871e46b46d72ad8aba2ac89ce2af89aa1d681ea54d83b208c831d146c51a1bf8aba2af927e1bf851a5548fae147caba2af823b46d87364be400b078851a14794e204e86fe12e85962ae8abe554823a3228002002804e53f8fae18385f2156957a5558e9e3a58c9e3ab8dfe15e81c618b872e6c5451f1bf83d2182a02e49c89aa2728db6356929d08ec23a14686fe07884ba2ac8abe5389552520813a3228fae1568e9a228951a0ec83b6044810e55a926649b891a062423b14681e212e80c6147813a07e823a3788dea2288ea606286d65548fae15646d721c86fe0788ab22738abe29289aa0f783e214a860a181831e71083b21f995422239539147c51a1bf8ab22738abe26a94e2181831e0ec94dd08ec0c614686fe07881762ae8ab22af809607e80da0bb83b208e951a0f4903240f8db2412451b1de851e1bf851a0318ab22738abe26a959a3e986d681095291dec51e16584ba078a0063998dea3959bea01483be1bf851a1de95fa27195822c3a00253a4b0f2ac8abe02581fa03682ee0ec9529271c09a417477b2ae8abe1de875a578477b031919e8139b9e125451f16584ba078a0063968e9a1bf8ab62af89c61de851e04d856207da016322477b1de8ab22af81f60ed947d147c1e205d83be1478c1a1bf805216584ba8018e6637e853e2718e5a3a68aba2af8b0e058875a3a8888a32294ce58c4c8b2ac8abe3224ea32ac8abe0628c8b07d81fe0ed94dd2c3c5968018e6637e80522ad8ab22af8b0e06281f607f83b680594dd2c3c872222888e58f9faa01c96462c388061f78af612d4b0f7f89ad659249c707886fe014859612ea0063998dfa147948a2718b0e22295ed2c3cab22af8b0e06249c704d813a2d894e9147c51a57d81e2146851e04f859612ea0063998dfa01486fe27189ca2ac89ce2af89aa5228c8a062887254a83b20ed810204495ee2219e7e57946d717c86d65744c8b2ac8abe2c3c1f60ed9529147d5f614795991dece5a3a684ba158451b16584ba078a0063968e9a1bf851a5a484ba8018e5a3a694d1146c6fe37541e312e85962ae8abe3228b0e1bf877a3a885321468fce3e981e21d696393e9cdd657841e312e853249e8e5a3a68e6a3e98e566d9851a4bf8bee128814604d8b2a1588c2207d8872069801e01981e251e52ff2ac8abe5264fcf165927a3968e9a2ac8abe3f392fe526c56207d83b654952ff165927a3968e9a3959b6652692fe6e1948d526d49a6e194ed49ecfa20f083c60168b1e2cc9279526c5965a68ae22fb83c63968e9a6e196153f3d48a57d959a4bf8b2a2fb949a53a4ea312e94c23a88e5a3a694b5078cab62af813600181e20f081f63f3477b1de94c21de8c8a12e8b0e1bf853214695f65668dd65788bee2ca859601183c239a8fa63998dea3959b66128800e30886d657485f254295d60bc80e6036880652a95ed1dec59632284ba01183c23968e9a2c386fe2ae8abe52d877a1d694d32ac8abe15881f60ed95351dec59601183c23968e9a3959bea1de8ab62ac8abe07d82060ed94de05381e202480b654783fe18d952d533c4ba1dec77a15654b712e85622ac8abe07d83b652d54bb026840951dcdb651b53131e1961d4bfcab62af93112d8cab62af80a207c4b0f12e8c8a2d892fe1658b0e51d94b949ecb2a49e54bb12e8c8a2d892fe1658b0e1578b622ac8abe1d994ba1df83b654b54bb2ac8abe0ed95311dbc76e1dc960952ccbf212854ab2ad8ab2504c922242891e504547707d85614c8cb1e2d99f360f14b0f12e8e9e3a58e5e6d98fa20f083c600180460168b0e2b88b1e2cc8b2a49e852212895b654195ce22a89667c1527b49e964d4bfcb6232284ba4bf4ea30f08ea20f152ff53385964c88ea24bf83c13a8cb325368b1e5358b36534804601694763a894b14c8d4ce16583c64bfce5a3a69b9539bc09e4174dd72ae8abe1d64b63322a03212e85962ad8abe53095de4bf853a5668dd63958e6a6fa9b663d98b6257e96da53a814e07c80b6024905e5604b632ad8aba2af8c7e2fd9b1e31e95f25608b622c78b9e57b8e6e20594ea522931308a81e94bfd4c2322a03212e852216595f62ca83c6) (ReplayFast.packedGroup 6 0x57fc48e487849d06ac14e077801e06a55fb05395f702881dd044c11209255f30229e1957bc7da1f59b7a01c8b4212755e71a886924d555e302083f1575da9618655d305381dd573c25a16340ff55180fe12755b76de9495528ca0e5288d66412559b05b84b5564da2a16b9a21561c3d215155832d483f155ec9b226d866133ccaf62c18cf155dc0a204755731d09d7933bcaf62c18ced0b6c65a19a82da163556f2d5807e1f9556b34b8da1559ca127da55632d483f5556cb5a0fc486731b8865555cab61fc88e5219d4b67ce8a6a2198bc27675547551849d554dde250a4ebf3af913d553c7421e5554777e8121089c0c608948ff3bd81ba23f55431fc81d154fc0aa049553b2d68cf154dccbe25455330078022077552f2879bf9236c8560708ef677188d9225ca3a225552b2ec8bc6714552765394da67a551f4da8cbe4fe551b063819a00d55175e589465be551326c9e41543c9be24d858e199550b68e9a4e25198493c4da3a68f888269147171c68715206c0a2019812503bcf1220640eb03a800203b55070b49e1d53fc62a1858caa16451db2b389ae26d88f229b83711c7ca867bd47171c5871e4765323117932153ec4467f454f72a39cfd53bc2ba7b054eb1bf8795538ca7a78254df1759ff9536c4be7c454d72a08341259cb5625954d30b29f8d533c1567e9515f282915d531ca2273954c30b89de552dcaba71647b701587b552bc9e629e9e0d412ca0e4124f8b0e59dd534ac6126f247ff23e88f61ff9f55348cd2a3489c527078d9d239c9323e2482b29d8166239411b0b4811a3de40af02b882a20054ab18a861632a8ced529c3820b283220cb9ca1526da865e6888e69e54972838a9270f54931bf87a1523cd167ff548b2f58499520de923cd547f7eb8539488ca8a48852ff34b92fd51ed77e5e884ca5d6531329e9f827ab52ff0b489dd4b0c2ca705527f1bb834149edc6a6bc9cbd49bdee20d5522309e9be5417c6f641751c30b8866946dc7426ed51af0f4849d467ca2a7a2505f09e8a8a6ea486b28c9ce5074c1d221a88f1412ca9225b496725987e12f3cbba2f34fc327c8fc1300cb723008b0940fca223459ea13ebc1626d04e0f01f8b4e38341e307892a13e9cc162c24eaf01e9f993a9cb4601e83ed3a3c48e4894dff2df8419375c60e3564b632d1848a292c06e0fb4423121842126ace6637a80d91b2c4c67f6451f1a39ad1108cb7e02a8421103cbee128400b2af8aba10386fe1d6800a4bd8eae27289ce3228b6217b8661103c40e7bf800a10386ca2d8440f103800a1478a4a26a8fa637f8dd61e58ab62ac8abe1c4932a4d091be44688ce38fdd1238f9c6937fc42a2ad89ca2ae8ab22af8b8610780aa3a98fae4d3932a4d091be4469c0627f9de24c28e46035890e3c59cf1375c42a586903e11b8e8d26acdfe27289ce19985fe27289aa3754a4b37f89ca27389aa292866617f8dd53d1cf4642f503f59484725864a4b37f89ca26a8a4a1848dd73568fad292c00a1038a4a37f842a27389aa0c780aa1078b7e2e18dd614b8c85375cdd611c94d60cd9511375d50e0cd94c5147cdd637f83e2103800a2ae8abe1d6842a27289ce198851e15f960e11c846e58d94965b88de1375c9ca2738dd619a440f1038dd610395e2147ceae1474fcf2e184193ebcaba2ac8f9b4d39342330cdaa4d246cb2ae8abe4d3841746f873a4b9440f577800a10a84ba165840e32295d63eb95fa3f395f211e948a02a84161b2959a804851657d8f9a2c48f9e3f1833654285fa18495d257f9ff23304fcf0028c8a103842a2df841a1b2a012575800a32289ca26a8336542861257f8d5a34f93491b2c6ca1b395e219195d13ebc40e002842a6e78b86566841a1e5864680f4e8f1de94ad103d5d6002958211395f2112948a2ad8ab210395fa8138c7e1e8854257b932a4d082362459065103cfae53a958202795d60028c8a12e8b6e10396da8048e8e0cd95093a3d58257589ca27385fa574866618c92e5103ce8e39d840e18b86367bf95e13ebc00a2ad8abe06e81ea3e99582575844a3eb4fcb08c87a13e9c42a2ad8abe3e994ea07a9bb22df95f2575847a3ebd48a08c95293e9c42a3e98fae53e8b7e10780aa53b846e51e4faf11c94ed3e9c42a2ad8abe07a9bb22df8fa608c953e11c952d3e9cfa63a994a53e9c47611b96113abcaba2af871a1c791c13a9c47211d948d2d8c42a578960e10f846e11c8b625644ea355895de10b958d37fcc8a0024de32df8b09322dff637f8de232295d537fdff610a9552556843e11b95461de9481378c42a10b845611695861de948d322c432118842a7fd95821de94892d8c41a1058b7e02a94a52c3c0aa1054a4b58295de292843e5634a4b10a95de582846e11c9492589877b02a86d72df841d078d29e36a9299002d2421b5876600281e205d84ba16583d215185362928b0e1dea0063968e9a2d894ea156821a53d4b631dea0063968e9a1d98e121dea0063998dea3959bea0148176)) (q (ReplayFast.packedGroup 6 0x53699d5583d93e66084ca64a522327c82b609e9fda7c285ca4884fb36098fb258345df177995916cc5b265c45bb16e85a6174995d16ed96616e9a5581dc91e1ea9da57b1c7ee24481c27b160737ff8b3e21a4da72628da63895cdb2a29cd981bc38a608606b3478661756dc0e756806a0aa437b2bc8b7e33f8d5d095c7460e182ca53482560de60670aa831d818c0c21075c876f48d7278842ff0ae86920bf5b0330f8b09528ca926c094a169ccb3a35559631578e9e39d8e6d3a1ce865a6585b3458da13e9c9362978a623e947e32d087e1614c88220387ad608ca262b646d325192aa1b48cc51d7cc4622e45e720c9c85178d34a4d08db64bd45db1d783cd16fc02a008812516dc5162d845af634842e62745ab16b85b617685de16a985916bc5e616b998a16f995d16bc5ae1789961179d82260a85b260c45db16d985216e987116dc5e617685b669c5ec37b09195817c02a008811d816da3a65d842e66d5b1332785793a4cb321799b11072c1465b681ca3808e91815cb1e0f354bb18c94b9814c4320f3604f101800e128604329c837d7bec6867be5c872d08be11fdca0672140fb28b87f600d80fa20f603f29f892275a60370289f4180cc3a272a5dbf76f871d80bc5263a960270e6879d044c39a80982c60b3951a04460270e69b05808ca8e50f601f27e8a82805de065355cd70e69cd563cc49e12480aa109589363c989152edbea14394ba2ba85797f1cb1a20480ea7f187ad0f9d58215083e5704c3860b28d16704425770489b20c8831a028806a095601301ba0032d183f17fec1621295ff724e89320aa5fb336a938d728c2ca0cb8372091832a72855e318495e17d6c09600f81fa0385f277c9808256083f21508af67c1c16212d5cd3734827a3d28e3a0ce5ee700881e5266dfb27c14823262899a2085a5f0e49df525cca1a25c548327c8a8a7b99482254597365c996269c85c2697597365c998a1679a8d65cc59a16a9971711ca1a2a69f5a7115ff300a841d7f7c45e7f75fe304e818965bc0aa11f812964ed93a65b84466455893621988a11c98917ecdfe27ec84e613a97b57ecdfe25e484fe7ec5fe3140850613b97817c1dfe27c1972e1429fb17c1c4f67c15fe3653973e13c998163cdfe2117845663c5fe363684666334c0f30384a97f6c26e3f451db2a98a7e792498f24c893633f48d326388d23d549d707591da0e48a5229688f227583717f5c8121eb5fd31918a357e9c5165585827617986a1779825073c1ce0ca94a57aacd1678c5e8709c9f09541c39a5414617185861d566c2e6198546309c8fd13fac71a0d648ff0ac89d623f4bcb19c878d2edcbca2ed9c513cad3fa36c9461260cf266cc9ea9237ce4a2378f2a26088e1337ccde2858fe9476c392476471f27a871d206c22a2064c133049599209ca062094a3f2448a3d769c9ea7695c2327c9c2179ec9ea79e5def34b9e8575cc9f275c4c1777b8da1217c85e3055f9b17f9f8f32a8cfd70ac9ae70a5f6b2459eba80d5f572f48d557d3d3d636c94297cec69a19e939d7cdd40236c94717c4cc3e3255f0713e97317bfc93a24d85890c0c0ca0c05ef72859c456cac0d66ca43031a383017bbcbbe3555ebb6cc81c20d6553727e95352ebcbc22eb8b0972dcc6e72d46177ae86156aedaba68684ca6935ee31228c9554dca7a54d5cb721688f52adcab672d47d31f4896d7b0cdaa4664eff3bf8f857aac1c20d4899a2385e572169e557a8c0c67485e1729f9e157a4cd2e1d08da1780c8560709e01237ce4a6cc8f2a3db88dd71fc85a7aa54b721694b56b2c9c20b39c7d0d7daca0d75c4f7139c1d784c9b2784495309c895173ec2b61a89cf9710c6f26ea497b710897a2849b79348cd2236652eb24692e979acb4e1f95e670118b2a0f35e6302082a9790c0c62084967021896578dc5066375ceb126848e2f183f53bac49a73a848d3a0ceea3a04d6725b8d667105e2b1399321783c4422714da76cc8f3931ccc723695e0b1be9ba977ecc461515de72d38b4a70f5dd701d82a1771c74e3665d9f1d0879d75ec10e09253db31b93d973fcc1a51e84e213e99d173dc0a200d5c5b73d83456fec2b60b091416f9d31a4c2817e1ea8fb96f2d0b642487aa4285bbb78a88b56eaca8e06183456e7d32a07090656e5c0f254682416e1ccea1f389796c5ccda32d5ad305e83453d0c7aa3d099096a5df4e0695a2358d8c6e2948a5623b990f2748d95642c90278d57a30678249525c7ce52547231c892e55e5de663bb56df25b96de71056e3070885679a83453cbce3a3cb56b727b8cbe09e86f66f8569331b93293d0cf4227b8a8625256572d387d5594c2d26c2486f304886d593da9a22397ad592c9be365564728787f220f552f1fc8a1e7bb952d590cb4e2ce883958fcf3e252563b6429bc2643563731b96b62b2563334b8d953d0cf2a3d048d72158f263d6898e235562731b88f5587caf631084b614f561b0358301585c07a55656132bc9e61583da8e1769971) (ReplayFast.packedGroup 6 0x70e86764b2432f0e382ca79442870e382ca0cba08e0a193310cad3460e382ca0cb9b060ca82861d1a06e4c3873e4b6890e4b7931e60293264b152db1cf92da4c0980a4af93278248daa4c9432b0b2838e075837229b832a23c89ae529534781b93414cbcc46323530f4c3932e24393454c9d3062439325831d68e11099197b6c48e7b6849d6b3c2ca6b360c32f58c9568cc43268c60bb15c832578bcd1e28058d71d08d2e6358d9925dc29625d5c770a5a0a5280ca2278b47f70338a020ad9c7635187f5207ca8a281881e64260870e49d7d20eca227228bd27018a9235589d220e60773479e2d71cca0671c5da31d295691fdc1c20ad9da21fd58ab62a9d8a0c55fd70e898217e1ca8a7305ebf62987825184b570da81e920ec83a8218b567af5f7b2748d1276d40ef27a87aa24087ee03b5f1309e94e17a9d4d66e8835568bdaf253d4edb3438d6e7418eda360477b121877966bc2d25a98665666c2d25af832165acd1a2ea8d61647d91e68b99ae10b9969647d99a651843e647599b10c84566665e873468d1279fcc967a38c916dbc68e6db5e1f70b82f9786c73e1e55d9f0e3879d0a7c06a0a75d331cd9fd9727c39a1e84eb732f867e3ad5b637078c9166ccd162859d31664c67a7de46871a182ba70d9c2e6b1590f0129fd5639c39a78758e31d0956a3199ded637cbc27c458db2858d61635cd1628a8bb635858cb66c845e66458c73bd8f6e2628ac5630c39a767467715d867669658bb345985a7a98d9962dcd167219ffd62cc9de02e837d62ac0861f6439f0e79d7d629c9f27a158a327f94ed0c0c2ba0c048fb58988fa29a990d393ce4e77f58831bb865d602dd061bb8ee238d9cd95c7c0d25c757972489e815c7ca8681d571b0329d154abc26e4ab570b5e5878d5c0c38e53054632a294615b8ca8e5b852af09c92ad590d64232556f32619c9d58dccd27074e7f58d8c6e2959e21380ca7e2b141c70279b360718e0239f56833518ba159fcb42777565b2da844e6d840df025804a2c9880e614820a03754bb009858d4aac05e4aa50ab09494b93efdbea3ef4f870488f8300a81a13dfc1520684cf32da8f811edc9460158e161ed4a1301c9e7d0f6c8860859089022c18605e9001013e0be0f68a12331804e01b808a131967e0848b6706190a1022e0be0f68cc6284804e01b808a00ea0ba2d484ba5c5965a2d997261829f86312842a2c18cf233f8d362f5893e830971d2d9e0be0f68cc6284804e01b965a022971612ea0ba2d48dce5bc8cba2518b663df90b608797193dfccba01b965a2d48dce5bc808a25d8a1a5c385d60bc910d331ccc65c084be5bf4cc713a84c66204a1328484f213198ad284d7121309701013c4ba82e8b520fb842a558859682f9bc617b804e5c397265c28c9e2d99b7a786880624f8bda5c78b163508a122e84b675c985ee5c28b5212e8dce5bc970e5c5805e2518b2e3858dda4aa8c4a5c997165bc89462fd8bfa2d9904a25d89ae23b971a247890224690a92d9d0b62479719013e0ba12e95622d48dce6f183ee0f684c6631980a2d98bf6630804e24f89466374b6712e8b52312404f0f684c662a85ee629a0ba2d484ba373980a6318596327804e2d99b7a62c8b2e3858dda22198b52d9c42a2018bda62e8b162d98d422848b9d0f6e0be82e84ba628970613684d263498862d48dce603804e3128bf6638a0c663983da6de9b520229e1a2018bda10a956224f98da16585ee2c58b6663298ce2e78c9e3508a133e18f7e33143db12e84da63484d26218b52373980e0138c4a83198e62bf98d625183da05e90b50f6d8e66358b2e134988613698d212e8b52373980e251804e25d8a1228583da55885ee63298ce385818637643db2cb8b52373980e251806e5a0870a17b83da63298ce2f88e1663688124aa60c72c1860a7e19bc633c8cfe10a808a01b8d362f5893e6359682636a0c32c688121ec8eff3bf8ba182fc4ba06b60bb12e98be06ba0b96f1c60a6f158df78698b162fd8be13e84e262858bf62f84c663760bb5c1972213297016b3c10e6b360b709c985d7a2ca2a3479e8931dcb361ec8c763e84c17305871d82cd4c229c9b3d82bca8a09c871a1ba8fd10b5c2d627760ab34b8669642c2727404c173cd8f2664249532a289510b7c2de30560a73399ef5828c02a069433f2a282720cf4bdf2f7a085827ca22826c3962b660976cc8355824ca32073608f0e79821780c90a780608b33989715b8c17e24296e1821ca2a21255e32d695e17f5cb1a7f54017005800e18c857a2ba8409813cb6e2fca04d820dbea6d99b362b996993e0cf82101607f7218c817e3cd1e28c9d623568b3e7e3607b1a982720359dbd3c3d1ce37bd21632f920d31cdc5231c40df3c38dee03752ff2ae92fd6bac2ce6ba5ea37a898857bcc4e26495ea362884d25c15acb42f9ef242d551f5479401660c2d20b2874d657c2c66b2422305f9cba08882667a8595b3479e31609cd1e6e3560f3039f7e36554db5839f16)))) (q (q (q (ReplayFast.packedGroup 6 0x5219502102d832548400326f89c20fe866a16295ae18d843224c857a1438e56000884e10295be2b7a052018804656c86c77ef9485000c43224c8002026a05281594862cd95be7ef95b1162c5961679efe567457b56b863610c84021b195a656b863610c8aea162959e15e80120ff458b2da95be56b949e571863626f89c20fe866a10c893624e858a17c85f654095ca31f8e925708e663c283fe24c809e02694e65219fbe64795b252f888e37646c756b89be27083fa19a893624e85921b1959d647c06624e814e73d583324c893a5cfc30e0a84f3324c893a77549ab10d804617382f226aa05124ac7ae3cc8929422ca9a22f503b203888640e8bda422450b13097b5138d73e13897521379781138c50a13899d55cfd79267a84da691547b73f947a13199fd5cad72a13a84fa13199355cad72a5cf84be5dc572b13284ee5ca57cb33d98326ae84f213d97c960cdaca154951d60adb7a5789c3d537c91a47d4f4f2d2898d170cd363d385c236a93fd4e0c9ea7244fb31709401177c9d236488ed0f6c80e0f645c33d38db236b946516ecfb217094de60a85d261c45b316c85ba65c45b316c85dd172d3821ea936d170cfb253785c21729831271c88e62644a32fc813e2719b82128578b08580e1545c25a0a852235459789331ccc67a849972a29221234c99623459170129fc5626c06262642ff28282fd03bca8603b4edb2819dd91ccc7323b6579729f979531dc06231d59130b4a0a9642c9f264254a328394a1583cd2e58358532c9985162ecd1681c580b13a9fdd4aec93a4ae55fb1329809543c22a57e495327c89514aacb2e4aa52cf01b996d3abca82808486f14b8ead05bc16e21b4cdf2a68cdd235caa623540ff00780fd236c90a23652bb270950d48ac19e77e51b3345922a1d091b24ae52c76e894f548acd1681c98ba52351b3704948e46c922a1e883a20e69dfe4b3904e6cc8a823db8faa2f492bd48ad48e721879270491b20b0871281c948e18b8c4e3638bd67019e4e3f3922a4af98224b192ce2439ec6647904e0fa85264b0824963dc4865af58db3468b7e7ff4bbb2bc8b023468bba6368cfd639ca827ed46fb1be9ad1633c0667964d032c88d3e34058cb26685464a958c70bc80e5626cb367cb8fa1622c7520738761602c146103578713b84fa5bf47d32a687d110ed78610e993a10f844e65257875e198ca11584666675787645991211c992110ec42e10e9a315bcc6324d54a3b1bb85761cb82c219e9fda7c28a3a5bc57630f49b2525bdc3e184896d5cdc3a677d476b1ce8d0e1da81595a1cbd674956031c48355260c2727be48df2a0891607088de26098c557dc3a66ce55872a09cc1529c746534547768299e2139993151ac6ae0339d151d7c19e1d753471d29b3e0b8a0414cfca8271a817a1bc9f814cddaf271a53331d19d9d4c9c38e4c7c1ce1e7523b48e994264b84c65cd45df65c931e17785b94c7d97217285b94c3ca323479c0e66699ae71e53030e28a9672a52e338a9e09380c90638052df2889add25dcce625d52db1bf958525dca1a25d52c3122a01149eddf20d552472a0879e1e887121b89eea744523b48e84ea13499d948ed78612f976148ccbfe7fa522f1bc9ad1316c6fe4a94c573158ae63164fbb2a092793d3cf4e7cd94693d3d4765024efb061817a42946db3108ef919dcb5a7e6463f1e587a208c836a57d432b6af8535075c01e7b941cf075a06e073906607583966ce9f1e77d832a446863e4c193164cd864328187aa05f82723ee463f282933a09c9be50cae09e075d34207587460a18386446873e4b981ce1d1863e419934e2a086424b58ce60ca463f07390661d18a820ae89fe4d386424b5933a09c832a32e9be26fd9d721bc924203192a62f591ad0cac2ba7748d564908bd219d41d7075832a4d041d74d087a2073873e1d181d64b0871218f8a821b886fe4a990664b9934e05e8d0e35b83463898e2a3f98f723608faa3139bfe4c246776db930918fd2e619d9119075c7464d387121cf82662a086e235b81d63dc863e0d08faa3898ed61b68f4e1839f564c24f4f4b589a315d92e518fc1ce41941d72a09ecd073c7464d381d64d08aaa073838e1cf89d66ce9df67c792e64ca933a4c2931a0ae8d0e24b89f22a187ee1ea8f4e2e99909073c1ce44641d7073911a075863e1d186774b586424d3463f07581ce0e3873e1d1832e1b886fe446828619d8cba3559dd22f4924237f863e4c246773f0933a33998f6774868e490463f1a3989a03598ce10b96862d898890cbc38e1e841d71cf92e5073c1ce075832b33087464d341d78239341073e09207382ca0e3873e1d1832e6b38a327059b060ca832270e81022c39ca2075863e19d922d18fc63e48a8677647a0025568d5518fc92e15d86766699602696923248d924618f863a27a87ee2689d050cbc73e4b9934a4b58eb60734287330934d073c2861d1832e4cf81ce28c8daa4cd41cf0cb873e4b8832a0b2838e639831a073923a) (ReplayFast.packedGroup 6 0x62405b0059486565801256984e656f83be56c805a14d92a5016c00255f80aa565845600e801256984e62c783c63988ece019823660c9502016880604882ee162405b565845600e801256984e62c783c63998f0a000957e24d9e2a4aa95c65728b867a3401756f9596115801256984e60ef8932031849e489808614d881238395b1004d522565845600e800255f8932004801602a87da0198236540805a01d84ba13b81ae570887238395ba56c8b360f38e663c287ae201880a049848656f40771f69502016800255f845600e89320f08e6a3d9807603895be1219fbe48995b214c989a570888256e40e3115968101dc7da540805a00e84560f08e623b3800255f80aa0198236201812604884860bb8965005c012565845600e83be521807600595be1278086025c81656e4087011803a11583c23998dea000957e4c8801a571a00a5394077011893212e84ee5708e0e56c95ba2cd880e0f38e663c28dea1eb801a21c94e608b81ad005d486011845600e800255f893a0f08e6637a801600694e602d814e00d807654082f2173401b025820603840175218932201801a54080761f88015006d486011803a11583c23998dea0bc8602005c27e56c40135658456005803a000957e24c94be01484ea0f08e56399850e37e8dea00681725218212004880609f95b22d087e21f5808621c950206282f200380d9004c2127d680ea03894e60bc8012540860e17c95ca5679b1218b921d05ccb7e56594be13a83be24d848648980e71b6853d006d4be014803a565845613a83c23988ece56f858a56f959611580160ef893224e89ba26f89a60bb801a521849e0bc950218382a25728d5e0218d4256c88462049281006d4be000957e2998a5e24c893a02a80e610895b201c803605c823200690b5108d4be11584ea31d826b20295b9039c7da09c9501006c21a56e401700e800255f893226f89a6039950200594860069596115842256f826a5728d5e35082724df426b0399502016801a5489596115803a0ef800255f8016521842256fa0563998f0a2c7826a0bb80aa24c893a3d395c213b857a019823600d95464ab8806065827255b87b256c457b3d38579108c9321218272494401b00594860399502016803a000957e24d8932565845626a84867ef842249495b218b8b3625183ce5728e622cf8ece0068cf926ac0e65658456540805a00e95be8158e623b39596259d5be162cd461e286c109ac0e6540805a565845600e95be8158e56000957e005948602a83be297893224e925220f8f4e57084ee489853e5468066647902a00d81265398136765826a162924d20fd5be26f89a65728d5e3509255162c1be36e4017039950200e800255f893624c89c226980c611882f20c790ee44d80165728e922518e6656c8dea1628b7e2d095961808b0a20f94be08484ea03a91062018c3a57b483f56583be57084ee14f9105180c93201f87e220185cf56e821e03a458b57289be26995be3578d4244e401700e80e654082f2118805a000957e3d395c27998e663c28dea16294be17394e6025801603645cf570893a02d814e00d807e56c985256e458b3d395c20ef8176141857b14f92a5039c03a24c82a60bb893a0aa806a521846202195b22cd83fa52f80520f38e6637a9596084827e03a403b16585ce174859e54095ca567803a56f84660fe94be24e8f0618095b203994850fec0767fd40e73d395c200e95be2048506271403b2cf898d000c3fa00085964ae8589000c43224c803a3998dea0008b362ca8b322c795b257095ca56f8e0e7ef94be5218052026857a03880da20182f22599501000c00218c959e24d862e24e8591005c206565400300094be00e80e656c80623998dea3959bea10c83fa0ef8016521809a52195b226a9596123948656c89ba26995ba20f880e087903526ac1f6038827f20395b9005c3fe027991e539400310c800200e8e566fa850e39980e656c806209f89aa00543370cd9501180c93224e806a18082a926ac93224e8336540806a1afc2a2094c30e54840175698016548401b34d86bd005cf0a1e487da540801626a884e57240170fe89be27086665678016094801a027967253949ab24d893a17d858d213cdda22195b91f6c93224e806a5cf427f00e80e656c80623998dea398827e10c83fa24c9486026857a26a80da54082ee1f682a618385f2572959e3278c291f6c1760ef95a613f85363a3457b0849595039c0e652f805210c95ba15e80720219486540809a08589a915ed5ba52f8e6a3d98e6637a8a5e24c8a4e15e95be2da8b9e2019bba1f6457b24c9fbe1f89486201809a5e240e739a8f663998dea10c893201f857a56f9fbe1f89486201804602680e663182ee18dcf32540457b24c807e2da8b9e2e688063509e3a572403b00e843224c8635000c4320fe893226f89c219a858a0008e72396857a18dcb362ca95b25708e0e52fa00613a959515ec00239c8e5a26f89c20fe866a162803b814803a011805a)) (q (ReplayFast.packedGroup 6 0x57295a2540959e2cb87b500fc002552803601d95ca00f95b201094be01595be2c695a2021805a18185ee540959e2518e162134087000954a00d807657295be5688d42565847226989be357804252f803e56c8a5e2938b5257088c213e888e4a383d64ad405b000954a00d803a01d95ca56f95a235089a626f8d5e01094be00f95b201b8a5e29383f614a95c2230805a223959e169937101dc93624c89be2698b5a1828d6233e40430108002552803a01b80361499bc6572803e56c95be24c89be26983fa54095a235789461758d424df4043000954a00e806e00d85266f195ca56f803e56c8b1a165860617b95a2540959e350805e327826a1b4403f56f8002552803a01b8036565893226f89c22699b762d795ba01085266479e960fb9bc653985ee11f81165728d5e083803d010c932000954a6dd803a56e8b5e57c95be01b80365658a5e26f89c229389a652f88be086852a74d83ee6f185ee11f81165728d5e00fd5a2567866655f8d4218c907500ed5a25218036000954a27089a601095020c782f200e95be01d803e52f807a14980e20259bc644a85d6572403f00e800255289a624c89ba00f9596521821201d803a56f8002552803601095020bc89a6270831e11b89ba56c88466458812223912a57085d63d395c901dc03a56f9486000954a00d804254082f226989c20c7893226e89be18295ca3578d42461894656c803f2129b7500ed486000954a00d804254082f226989c20c7959611b8a5e24d89322938b4600e94be00f84822df90fe2c2807618295ca25195b257c9b5230e88bd01dd4be00d80025528a5e2939c6e6f7852a56c88c2570888e43e404324c893a02086060aa403f55f809a00f9596084846e0bc80da3778042016959e16890a9016c93624e858d010d59611b8036000954a16585ee42a959d00ec0025528b46521959611b803626f89c2269807a149a02e0fd8dce120859617b95020c7957e199959e01082f242a809a18c8dde3b1910a03685521ad4037565800255295a600d859600e807618485fa572959e5688c9e1df80ea14b83d20f895c20168086521817211b95be2df8fa63f3862e340408700e8002552807601e840901dc08600e80365699596000954a04d95c213d95a21df92b20f4959624e927210f846e55f948602a991e54694e601d908505cd4865658b9611d8096038928504dc03a000954a21b808600d95a656589be27095a21df813617f959e05c847e55f866618c939d05cd50202195a656595a21df89c226994860c782f245641375699596568877e00e893238395b2000954a21b852e021950227089a657281362518b2e454831e10a803a00d8596000954a6478b6211f94e656f957e35080163ef8ccd021d502000954a00d808617f95ca1d995a204d817256c894624c933905cc002552803617f95ca00e8596569959624d893224e95f2383887257084f62c88c2e3e78eca164862e1ad847211b86c656f413757295a200e959624c89be26982f252195226478236539813656c9fbe56f8d5e56e8d4208390bd04dd5ca565803a0bc948664794e6548823624c894601d90b5021c086000954a00d83d203ad5a61bc92a5021d5025688036565893624c89be27089a61858d62016877a521831e11ba039016d59e568959626f89c255f866610fa01900ec002552803a01b893224e86be021403b56595a652f84f200d8002552803a0f492a500ed4be5219596084803a1d995a613c8036000954a24c893a26f89a603a85420f795a211b808618495ca01695be3578d4254890420e682a1016d59611b959631f805a571957e3819e0d016c93601640eb565922611b95a100ed59656994be13c8036000954a00e83de4ac877e568403b24c893a00e82a2021d5a60cd94bd00ed5a652f803a0cd405b2df86d900ed4be0948002552803656595a613c95a21df92b20f4948611b927100dc93624e858e00d803a01694bd00ed59e569800255289be270807a02195a2199859a03a8482800403724d893a163959e569803624d893a163959e01694be56880865218002552807a565846e04da00200e4137021800255280ea12096f255f40eb52195be025936e038c9ba2698849021d59656980025529f0257084f601e92c256f8036568877e11c808611f957e2da86326f5408756595be11c8002552955a20f405b5698002552833624c893a798403b56f80c6000954a26e89a66f795b22118812492403716695a1005cb6a6cd40131708fb1000d5a2000957e00e801256995961df84e6115801600d8e623968ece3a6855a565807653980b6569877e016407708395b9016cb7e1078426121862e52186b608482ee0bc863652f4037565845600495a6139803a0f083c600d8b2a5704017565801256984e60ef801614e92a5005c036005952100dc932018805256c8e0e52f4017000957e005948602a9596115803a00495a613995be2c783c63998dfa24c893a016807279a8e0e00d95ba21c94be04d821a) (ReplayFast.packedGroup 6 0x27e8a7229a8ac636889da274837623b838e460891640243830b290e61d1985a4658eb64628f8a4648a821bb8d722958e2a0d082665b789b2368437f04c915a0ac9e910b2cd6a7a491420aac72e0aa9c810acc2ca0ac91190b2cd7229c8a562ae82ca21a948e62e8b723f78cfd0b2d2d61498d8e0b2879e4d0839a3638a725348c4e0e083b60df827a48388de0ef437f0ed8c4e0df83c21bb94d50f0ce2e3cf83be54d8c6e51443bf31b94490edd0b627985490e0cd863638d7235a8a560cd82660f083b640890be0e090790edcc4e35a837e31b838b51493ae48283831bb9c990dfca8224588de48586ee27ea0150b2c5260ac8d863638c4e4b5813235c8a722988a562ae93fe45686ee2a0838a47b82ca759837e0e081ba42183b650089fa19793fa286833615e89de09993f21fa83422458f2e23843b73618d7235d8a622958aba28c89de2e080ba23a8b0a2ed87c64fc8d524fe891632e9f110e2d2d604c86ee0ac915a14993fe1c08d8e35c834e162838a0ed83bd0e2cd7236386ee1628a5650089fa19793fa0e28335149c2b23618d8e4b5813235c8a56149870245686ee2b49caa47b858a0ed83c20cd93fa09e8559162c5864e785761cb9a61149ca560aca03244642b30ac85264d0457b29c8a6255598b1149dd4a149453328e9079149d2d61bb826e0bb8d8e04c82a614c85260e98589149ca5614c82ee0a992d61bb826e36381326b98526156453314c92d63618d8e35c8a5615e458b40f855915ec2ee0a9826e2b289e22878a221528cf6618987e1a8867a16985d250993ba615982e03382da4b38dbd156ccf615645731a89f5d14dc9f2620453331b932a4b586ee0ac826e0bb81322958532281891224085367619d4a0a98cf61529d5e156c7025479871152c6ee42f865e42d453735c8a6a295943e7078c3e3258b4222c453331982b236392d604c8d7235d854a14d942214c9c1e2eb890a42e8c961b68b4e2d492a61c29f7e2109f0e08d879914dc54a2958f8a7229d8675285365099cfa507453335c8a6a295943e14c9421152ca564f59c8a4ff4537295921247b9c8a75791f624490210accd8e4b5813235c8a7229a8d6a2958a8214d8c6e15282b226482b60df920a7079cbe3ee8e26476890e48087be47d454b4b58c6631b8d723b986a21a79c1e15294524a59dd22ef9e7d152d2d63b986a23ee8d86243930a701934914dcc6e3ee853635c8a6a295854a42c9c1e243890642487be428454b35c999215293ae243890670793a263793a9152c1ba35c9c1e15293f224389064f598de4f9454b2a09cbe3898aa229c8d6a5c0854a26482b63d6920a215890e48098de47d454b2a09cbe3899b323b98ef61a8920a485890e63591f514dcc6e35c8a6a2958fba2498916248941a50d85331ef9c1d14ac9d236845270e9879d143c39a0b49b05114ca823ea413304c92d510ec09e33c442312d8401104cd1628894c62cf8d61102cb5a71443f77069f450f9c71255a43c728396dd0edcd7234b83c20b48a622ae8a3240f82da0c783b66d1810e5af43c30b495ce19843bf35c9c0e0e2d5ce6ed433728696dd0c9d6e24eb413304c83361b987661c091be1c683be36398fa0e283264d243bf46f871a0ef9a7619c956a4b943bf46f871a35c8d76362838a4d298b62f3911a358869a09b89e27c2438b5ad8db64ce9d4a4d043273618bd63589ffe28883b104cc3361b987661c091be1d98d6a2988aba1c692421a59a76362874e0e2878e3bb8ef26cc8ed638a81323ce8326736911a0ac85724ce86662869b4681892fd0e2d2421a5871a69d8d8e6a28a6a0e281ba589932a2339a7d0e2d24215292a60fd86961c69a7636398ee1d98d7235d835a5fe8e427c1822e7c98e2a32484027369bd26f7933a41285e10cdc7661c08d7235d8a720cd83be34b82e21d2837e0e28ac27c183c20ee822e10083c60f98026163866e80295690f1cd2e35c8d760f1440314d9f0e4a943fb2d49f490f1c66a19884125738b0a0f185424a997a6138877251e43c335d83be1d28a720b8837e7c18d2e0cd86e61d9870235c8a560e083fa19a86621049ada573803200996522c283c60f096e601083cd0f0c3c22869c4635943c333d85ba0f583c24a943fb34b8d722988aba19a866202d841e6b695ce2bc9b4600983f228c961216e43f7419855649043cf14e94da4a943c72d48b4a16e438b1d987021b983360e283bd0f0c4ba0689f0e2d497ca138438b1d282e235c93420e2911a1a6826e6eb95ce61743bf1b992e619c8d7216187661c082510cdcd7229c94c216186e61d9870226898e90aace4e3b8427f5aa8452690426b28c9c79094c576695417312e8dc903ac93603a4137557845658140eb2ff9ce1038c44600540db12e9f7d021c086588409700a9ad5021c1fe53e407724d9e9d016c49210e9225010c47e5af403f0da83b100ec43e18c8b6e10040372989649000c932000954a00d803a00f8b624b09fbe149852a182860617b95b252f95c2))) (q (ReplayFast.packedGroup 4 0x94c2b24b581320b282520b78a820dd91ee1bb99927f683e64e743770b782520b282b24b583767a482fd0ddc37661682b63b986a24d243772a0826e1c487420bf86ee3f442ff66491d50b7c2524b582ca09b82b20bf82de4848a3a7a493b50b7d2d61bb83760ac82524b582ca0b783533458a227218d610b7c3a67a4826e35a838228286a20ed8da20ef82b67378e1a6cc8ef606e82de0e2835214c43bf1a88a0a09b8d764759022723857653b8eb6387920e38a8eb253d85ea4808cba52543b71c49f0a46f438309b921628e93b90ddc2b27a482520b292d62959ae66ce8ace0a98cf626c89e236887120dd86a219e93b90ddc26e7c28dee61a42ff09492d60b282b204c93fe47b8a560bf9d8650042ff09b8a3a4e78a0a1a883e67c242530b282b24b581320bf87021bb9da235c85864e79f3a09442ff0b28f8a04c92d60ac83761d1985a519853651686ee09b8d7629a8a567a48da27d193b626c9de60bf8e1e38a9cbe0ce8eae05d87ce23043772a0837638a9cbd0ddce1e3dc98a271a8376768939d0ddca7229a87467a48da227689d20dd88ee0e3837f4eb891641e42cb0ac92d604c915a0b290e63e291922a0837e45083823dc8f8a46487466169196) (ReplayFast.packedGroup 3 0x4cca7209482b252981324bd42b30ac813209492f6295a0324d042b30ac91bd0b2cb422cf9c3d0acc2520ac92d60b29e920b7985a2a08a6a35a83363898e2a6cc8f720dd8ac636889d223b838a2438e0235a82aa35d93a24ea98de7d1437726289fa0d5872e4ee43376168d7235a8a560cd42df35c8d6a29587121d082de62d83371bb94d673682660cd945e72693b10b7ce266cc9d6e4b942cb2a08aa209482b24b5813235c8a6a35a8a561bb82ca1c498b650089fa19793fa0cd8266535a01e7a98e262649b323d6835a23281ba23d93f10b2c13235a92d60aa939e0ac9569))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,58550957),(4,34156429504),(5,20217629527567),(6,4758337853920645636),(13,66968787),(14,10351840919839271),(15,7894519165300879),(16,30913940105),(19,14041632284717),(22,15966047651884),(29,16868411298515),(33,1097538544346889325387277),(34,7188076605747213),(37,62740103),(43,15833180768905),(44,1163753641890538370178698),(46,32130567823),(54,62740013),(55,3840672102620681),(56,20217631886863),(57,8530446789462156),(58,16317849118379),(59,4088545417140809),(61,11633225438345),(62,7085548380951684),(63,8174409967804551),(68,13838564274833),(70,7508108479124121),(75,13766483845257),(76,66975412),(77,7436843799831081),(82,22181617672),(84,8811378329066123),(86,38419590687),(91,27702433451),(92,62215725),(106,7189452900343437),(107,27425579149),(109,4511425704497862283),(113,1838878706941042186),(114,2002345645007969798),(115,50691743),(116,27835048587),(117,27686674053),(120,17488091893800),(122,27690344591),(123,5174290599591316502),(136,1343664735888346307371534),(137,9579994502144524),(142,17480558346303),(149,34276195993),(152,12252775786643),(154,33484271257),(159,4185964470067024423),(161,66711649),(166,14661581083782),(167,7049264363806857),(169,28501422229),(170,16389007903),(171,9855477985060881),(178,16042431721685),(181,2272956331817458013316),(182,8672011196655782),(189,19248976242696),(191,6414426430520345),(192,9857678891561489),(193,11839114384521),(197,21515020424),(201,3717374948140400145),(202,1884960701038890131594),(203,25953386129),(207,38140129804),(212,34290916577),(213,38402539030),(214,38402539022),(215,26327889226766),(220,11016497343630),(222,2301059709731463063719),(223,7260506947887670),(231,33479275153),(241,4476100939863124116),(243,16243074091068),(246,3681984076846471689),(253,17556008716478),(254,16317296233608),(256,25277581452),(258,17557219560613),(259,20493045356042),(260,34290911969),(261,24469110335),(264,16105633552522),(270,4229353627995663),(276,47270105617),(296,2001149307240847881),(300,62215821),(312,8316453928329261),(322,2180107440857894114828),(323,13838566896273),(326,15415744692776),(327,2994939627847193),(330,34288012990),(348,9859946361662484),(362,8597929985124405),(363,6626090876424741),(364,16792832002101),(365,16317833628297),(367,13766481745545),(370,7472854957591092),(374,1025597568283200200196),(375,17556672713919),(376,65126592),(377,8741766837915785),(389,4476100042206569620),(399,13288129500297),(400,5851509436945),(406,25549431974),(413,32939009701),(417,11425574425),(434,3908838338076685),(437,31316856454),(438,32542936237),(446,19528696486417),(453,17479216169535),(455,23376050819604),(456,24444698143),(460,17074515509),(471,27566103185),(474,8743776972319),(475,31988207241),(478,61165193),(500,14872049166469),(504,16040144767620),(509,2182562408059122193),(511,16383056878724),(518,13766481484425),(519,1534043649007956488),(520,11547631627283976),(521,1551520861901215186039304),(522,2310156276534588028047),(526,33479301321),(535,8812479994763946),(536,16247378221195),(537,66952905),(538,34290919577),(539,31853726349),(549,11689678545656332),(550,4511953607518947994),(551,1182781566487173585507460),(552,201485),(558,31729223820),(561,16448427742887),(564,14680281859530311),(565,7444246649322380877),(566,2784866198105105),(569,8670639898856598),(571,31998186694),(572,27836124302),(573,31998186638),(574,34288017038),(575,10079113488969247),(586,923799119578130554884),(592,22348485924908),(594,11970670340647492),(595,3243020972491289),(596,45664479769),(602,32805067465),(603,7755433906367141),(604,16797136153241),(605,17139789556377),(606,8600133716494996),(608,9857682924400153),(611,32943220404),(613,5849490931225),(614,16243072505901),(629,30253334161),(640,33484817065),(644,16313948932745),(653,32125832847),(654,3786692899348),(655,2649236575264828042257),(657,15208045159162954),(658,15691170269833),(683,15147331832453),(685,8811239547181722),(689,24202299093072),(690,59095256),(693,30256742033),(694,59093152),(699,27022083017828),(707,24471752329),(725,14181890072719),(728,31317904009),(729,14038112411661),(733,8213862748890262),(744,24755145314344),(745,213845),(747,32542151369),(750,17144093698217),(754,5766898775895075376),(759,17138179461768),(768,17281132122852),(771,65886379),(772,104107),(773,3876132708717076),(778,13096641922888244),(789,49156775502),(790,25953659436),(794,60661450),(796,4602343636495081150),(802,58542121),(813,17212950832818),(816,65076833),(817,11704364767277),(818,187205),(823,33480354509),(827,33350342356),(828,4229353627995654),(829,33350330548),(832,1081192009244358502440),(834,10915478740167190),(840,34291173566),(842,32928516757),(853,65399016),(864,13449173917031486),(869,34291182830),(870,34291182782),(871,34291178686),(872,34290130110),(873,38275416607),(879,24060665864),(880,27009172900868),(881,20280848437264),(882,62216363),(884,4403548216751642792),(885,8777842682063509),(888,16661581514919),(889,203529),(892,19526681909780),(895,31320527015),(896,24202298039885),(898,217873),(899,31865277069),(900,5478632319866641933),(904,37735376913),(906,213789),(909,219933),(910,221981),(911,6676542930457),(916,221983),(919,203557),(923,20218434833935),(925,203559),(927,34290909903),(928,188199),(929,1913118077396995599),(930,20555726346256),(936,7859056560601129),(937,16034767653517),(938,203625),(942,159513),(943,7471476821518872),(944,16254790175),(947,204601),(948,1071499419523797518348),(949,211771),(950,2784586084132881),(953,6673319342614),(954,2272252536000769239688),(958,8950868644223501),(959,22349963628584),(960,11442425605167148),(963,8740317007768094),(964,8317006083553328),(965,215881),(967,213837),(968,217933),(969,211791),(970,17483251630676),(975,215893),(976,2183831177381321289),(977,17488091881488),(980,7588219999861902358),(981,14680279577830474),(982,14539542089475146),(983,15102492042896458),(984,199535),(986,201581),(990,14661582138504),(991,2309849960698871880324),(992,11839114382980),(993,3608941878620525188),(994,34284602015),(996,39487557129),(998,66711776),(1000,20075359784997),(1002,24202299085329),(1003,32123213455),(1005,6677620598801),(1006,13040118297),(1008,15591569433),(1009,203637),(1010,13288130027145),(1011,32125833383),(1012,3241230900933140),(1013,7983292774453),(1014,34290887321),(1016,24601498756),(1017,211839),(1018,38403325454),(1019,5849894367752),(1038,1102195555332212230461961),(1047,5849894119967),(1058,16246438728844),(1092,12531143864889),(1111,14595412521561),(1112,15420046226005),(1127,33484804777),(1131,15967257449096),(1132,8989151983645236),(1133,17549418652825),(1136,16930540702879),(1142,14539542489505357),(1160,4402419562538360844),(1162,14112771098769),(1163,38141975057),(1164,31854777999),(1166,6696735056362541),(1169,6801591956681228),(1179,3418736001826326),(1181,8174409970164365),(1182,2713461424924689),(1183,38141979156),(1200,31320001161),(1201,38540703761),(1206,8316799010820748),(1207,65389261),(1208,55989010989),(1210,7050081597692480),(1215,8986886527348377),(1216,30252809881),(1219,8776738735734937),(1220,6677218752524),(1223,50675871),(1225,50675345),(1227,62495405),(1228,34276195985),(1229,38277521433),(1231,6676538470929),(1233,34273574542),(1248,11970670339856969),(1270,4602094729410680896),(1284,7895482424924689),(1304,5849492766233),(1306,1117687914056288315409),(1309,6626366296447530),(1311,16249252829860),(1312,8743636188697),(1314,33464601736),(1315,34290913433),(1316,25951558304),(1318,4258307123239483448),(1320,7931148401453193),(1322,4475607460997318804),(1323,6677218756628),(1324,20493313791498),(1325,34279889609),(1326,32527967877),(1329,34290919649),(1331,27425327757),(1334,8316453934626861),(1335,7047745135483422),(1336,7984500744212),(1338,25953921709),(1341,38138050577),(1342,3697732239499279),(1343,6627193233942674),(1345,7613111836422801),(1346,4402422312391178288),(1347,21243959945),(1348,33193800340),(1349,14592593963652),(1350,11908103346822),(1353,4258024414541537325),(1354,34291438249),(1355,4187377981426866377),(1356,21244223109),(1358,17075377105061),(1359,7048441742037636),(1360,27835835019),(1361,4186388964260782212),(1363,34276210871),(1364,10080212026932761),(1365,16933634019990),(1366,16860475116164),(1368,16310720350852),(1369,14665084392072),(1370,34288008375),(1372,34291155639),(1373,5921439236297348),(1374,29175148210),(1376,16310719302276),(1377,19529372825625),(1380,6626901549670421),(1382,16930540708999),(1389,8600477313896613),(1395,32527967893),(1396,10877042236038),(1397,8601642183781028),(1400,32927468181),(1401,12531135705625),(1402,15489719176334),(1404,28507736741),(1405,30254924433),(1406,20493046666767),(1407,12529670626952),(1408,38436355606),(1411,34273581227),(1413,16860475116173),(1414,5047132831447527958),(1415,15760022902922),(1417,34279888014),(1420,34291178679),(1421,8989158978472149),(1422,3826243861313790020),(1423,14820604479842884),(1424,15973711188678),(1425,15489718126728),(1427,3537446405188655676),(1429,16315023724741),(1430,4229353632452111),(1438,923491852253352173572),(1439,16039071025805),(1441,65360501),(1444,66969166),(1446,20492642702863),(1449,64317077),(1451,11842739051140),(1453,16262660661),(1455,30914203273),(1462,20493313791503),(1464,5439189171729),(1465,17131724417160),(1474,1173121464883232270),(1478,1659439578997860369),(1479,2093335253306593809),(1482,8315216172442157),(1485,30251778705),(1486,8175715634696237),(1496,2291601092023177007764),(1505,5781250957926957),(1509,3418182885061137),(1512,14110754415240),(1521,6625946055496231),(1538,10281065629633037),(1544,59064473),(1545,33476144821),(1546,2033040466503014632085),(1555,8175713487212592),(1556,11407237869474308),(1568,16263457333),(1570,66682550),(1572,31181586473),(1574,2678969353654309),(1577,5849491717657),(1578,7473132551356569),(1583,16240655489549),(1584,17549418640017),(1586,31724750988),(1587,11839114910345),(1590,33480855193),(1591,60136137),(1592,34285388471),(1593,3418942160256534),(1596,15973836477092),(1597,31333109385),(1602,23376992438297),(1603,22279223282185),(1604,17549015993497),(1605,1894190602793263113),(1622,33468273305),(1623,4511425696834067076),(1624,2001853407536631311),(1626,65392344),(1632,25819951767),(1636,13033564697),(1644,66974421),(1660,4402139599398264877),(1664,28494080647),(1671,28494080651),(1672,66962127),(1675,47399073809),(1687,30251761297),(1692,33484298981),(1701,3970782161124006538),(1710,4403829690235648045),(1712,38403337759),(1713,19252876685846),(1717,62740106),(1719,59093197),(1720,30253355662),(1722,4439367835569164935),(1723,5984022775561750540),(1724,181021),(1725,4439367835577029255),(1726,60922541),(1727,174877),(1728,16661984431309),(1730,13835337804948),(1731,8425243860378778),(1733,8813030684322482),(1734,33484826825),(1735,17486887361703),(1736,62215823),(1738,1750639125022396953),(1739,17075369240229),(1740,211743),(1741,20217226874383),(1742,59091616),(1743,34291150495),(1744,32123213450),(1745,8142874722520726),(1746,16317171194027),(1747,32123213453),(1749,28642218644),(1750,203589),(1751,166669),(1752,34289078500),(1753,199467),(1754,15971963998916),(1756,31854777994),(1757,28506688165),(1758,27432946341),(1759,156459),(1761,8072368135432852),(1762,33484826837),(1763,33484810933),(1764,34290903733),(1765,3122130975388408969),(1766,16860746438821),(1767,27686616591),(1768,147229),(1769,38544635924),(1770,38138050605),(1772,30914203279),(1774,3970640873626081412),(1775,20280848439336),(1776,16040145817797),(1778,7473132537416208),(1779,14868010840724),(1780,34290918633),(1782,45792393236),(1783,26488164517),(1784,7983292774420),(1787,31719771813),(1788,174873),(1790,24467488279),(1791,65395913),(1792,65394889),(1793,65400009),(1794,65376951),(1795,17135753573012),(1799,34289082084),(1800,2995972839846422),(1801,17144094510261),(1802,65392839),(1803,146201),(1804,37739329556),(1805,38140150297),(1807,16797136956100),(1808,74488365),(1810,12391577135651401),(1811,17556278462642),(1812,34291436772),(1813,3417152224506388),(1814,43108038668),(1815,33485083876),(1816,215833),(1817,3418736000250390),(1818,47270109209),(1820,9856644067895313),(1821,17139791915673),(1822,33484288183),(1823,34279889606),(1825,34290916585),(1826,59095241),(1827,34290390244),(1829,213819),(1831,25953383057),(1833,59095200),(1835,14661852410516),(1836,55321851916),(1837,34279889550),(1838,38138030097),(1839,38141979161),(1841,2180108357854895044646),(1842,33484295896),(1843,65398935),(1844,8326480947724),(1845,13838559029393),(1846,38140147765),(1849,34290919640),(1850,6345029452370052),(1851,33484826777),(1852,5912387943879447048),(1854,8326479101465),(1856,11969020535539732),(1857,42177687093),(1858,33481142455),(1859,5850970477081),(1860,38402539033),(1861,3241092923533320),(1862,33484812405),(1863,34290905269),(1864,14868009003144),(1866,34290913496),(1867,17556951126741),(1868,4474745514114585),(1870,59091657),(1871,5921439235773062),(1872,17144231342281),(1873,16247378778764),(1874,115413),(1875,17142617590965),(1876,34290891957),(1877,59087561),(1878,4493056915609301650),(1879,30256759441),(1880,33481125529),(1882,24202299088921),(1885,27029230216),(1886,11635106587276),(1887,65389216),(1888,38394409486),(1889,65389276),(1890,14595962014345),(1891,11757088458445326),(1892,9859949053882897),(1894,31729195077),(1895,25953910417),(1896,34288004767),(1897,1071787896534284404744),(1898,17075374246100),(1899,12389946037892),(1900,7047339814490758),(1901,16661043322566),(1902,17212682104501),(1903,1533938094001367048),(1904,11839786261130),(1905,8989227819822238),(1906,19664381686289),(1907,7047339143139972),(1908,65398953),(1909,14588969297037),(1911,15695473642125),(1912,38419578393),(1914,19257716141593),(1915,17554396512951),(1917,59085472),(1919,75001375),(1920,11771244671417873),(1921,19598094151760),(1923,20218437193225),(1924,33193800328),(1925,24202298038801),(1926,25953398431),(1927,10033596720490504),(1928,34291184366),(1929,11635106588817),(1931,33479290537),(1932,33484788377),(1933,8314513383508493),(1935,16247378228876),(1936,5913550128744010310),(1937,14595962014349),(1938,7444245549811277389),(1939,34291182799),(1941,31998188233),(1942,11839114910340),(1943,16864779538629),(1947,2356472129889051885070),(1948,1163827537165161588665478),(1949,59087513),(1950,5851509451276),(1951,32946901222),(1952,1750639122602799633),(1953,33485089512),(1954,33472999081),(1956,34288009911),(1958,17556546637028),(1961,3417152761375764),(1962,34290881177),(1963,47270111824),(1964,66974409),(1965,50690111),(1966,28391763361297),(1967,5849895943705),(1968,17488072983064),(1970,11841933744778),(1972,33484292791),(1973,7047339142091398),(1974,12529670623366),(1975,9859944751048721),(1976,31719770761),(1979,65399013),(1980,3068225480511735821),(1981,17143954774676),(1984,31856872077),(1987,12942121703469),(1989,8316453904472613),(1990,150285),(1991,59087520),(1992,34291167934),(1994,19735531264532),(1996,62493353),(1999,34279889577),(2000,14175577119366),(2003,17481641017928),(2004,16383068421774),(2007,9859946764315668),(2008,14041762306692),(2009,27417975433),(2010,3418735867608593),(2011,34288027838),(2012,16310720352421),(2013,16262658101),(2014,17144361896143),(2015,62740651),(2017,38140147737),(2018,15592368693),(2019,8775501788309145),(2020,6626360531646506),(2021,6624298947344396),(2023,16309645560457),(2024,4401293109648187437),(2025,16310720088708),(2026,31326309001),(2027,16249252828836),(2028,17478938051124),(2030,3419217040538655),(2031,31328406153),(2032,8319278156978890),(2034,5857215541300956164),(2035,25028546304044),(2036,16449637535375),(2037,59081369),(2038,3241230906703385),(2040,4830535838628321796),(2041,27836108423),(2042,31452124815),(2043,8775843361131652),(2044,30914203275),(2046,45176463),(2047,33484820633),(2048,16035841395332),(2050,32122162831),(2051,978832084474884268047),(2057,25953907345),(2058,17144228720821),(2061,14175577119369),(2063,24202295128593),(2065,62740111),(2066,5957588370137741),(2067,5378642594998538279),(2070,3537448199273871401),(2071,11565311006345),(2072,30922330279),(2073,1996073756165868687492),(2074,17136699139222),(2075,59063961),(2077,33476931241),(2078,2995972842213913),(2079,34290916588),(2080,13689750181400079),(2081,33479278225),(2082,17140733536921),(2083,59060881),(2085,55448190486),(2086,30255710879),(2088,14038137638532),(2089,17139791915668),(2091,11425562137),(2092,34273575071),(2093,6624843859521561),(2094,21601972681781),(2095,27418237485),(2096,65394857),(2097,1736990112672209195556)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25667,get4 s25667 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25667 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7749299224c8921d9919a51b93be1ba8d1e3f09c0632e9f4e7749d0e4a8489318b88922cccdb239348931a19199170c93e170477f1df8389154ce8e19943231bd92a62cc855238a8ef21c98bc90b3c2ce03c8321208cf1620848272e58825172ca8a24f817e17288913a3c9de6d1a0612ccc6ea2cc92a539fd1aa1a091d5399dbda1c741ef3438aaa05682c207b498327c8981395d8da5af4bcf1d985e1263dac26e886f9230c92205f931101dc0764d2482b2d686b51d3c39282c470f2a29ac66fc990919cc0a207945c309e85c113dcd2e1d291c10dbccba58f8e2d0d4d6ba6a19a7a69f80de5fe407701d83510d9c36e20a40773f68d161d981327888c663178c6e1979eaa2ae99827ff8c7e2ef9c0673b8a3201d83661c089de0fa809620042c700b82c679c44131d398ed0fac53a58585410d9c70e0fa83664a99b4e266436714e84f50d4c6720d4897a2f38e1619787124b78e7e28894c674a8cba2e5838a230913203b912d0d4c97a2f3876604c9e223198c5e313865e4b78e7e2888d162ae883a28094c61049d2a0d49d7e2638e5682183661c089de200801e00a83f206984b651f84e1395d0ce43590de39990d92f3d4c632e878b2548f4a38e9c350d4cc7e0d4474f1e298d119cc74e19c893e0a9865e1c487660d383b27af8e16443827a2f346731d3865e19c874a1d983b2439893e0a98272604878a60346731d386712abcf7238a927d19cce562ab8e561d987023a3913e19c91413a3c93e0a9985e09e913d2abc2723459c064588e9232e9be11d3caae1ba874e3ad8cba3f091191d3c7660d3874d2abcaae3a38eb632e8eb31ba8eb13adcd562ea8bbe6f49c5276e4eb33f090e53a3c7661d3c74e7544aaf3a3874a2ab4eaf1b68c853a3cd167018e923388cd63a38bd66d84e933459c067748e8f44686864989d0e4e84e4f393919139ac90e47d4e1b38690e5399c27a3054e637eb83cd0e2dcda0e28fd5396d06a4179079395c7661bd8a65369ca8a0d08da66f84e4f1a193b520aca9e20a4e231bd9385386c6864754e171bd913d381cc422f18c9537ec17e1624def1ba834537ac42e65e4ddf0e69821376cbd60f498f118dc3d24b69f6214e428f0a38635373c39a5244a872888a8536ecc422f08c95362c01e8284d871bb9d31235c90a2354d7704c9571359ce2e7189edd357cd6e1cd835d070c1c21fb891279b4d2357a95326ee9e5a31186b5342c26e71c48bf06e9d811adcc9622c86b622f43b70ed8d212d0cb4200b841d33fcc461d79fbe3254cfb7588bd628c996a4c34cb70eb87a131dc74a0ed9b3d30ec3ae5244bcf1c098152edc50a14f4b9f2f58a2a1564b837218c912d7c1327884b5b30c9b012d0ca3265a9e3210796be007a0652cfc7467544b3305e83392b4c9164cf4acf05e854e5e04aaf754865d2a1cbd615647f724487f529ccd0a3ae857125eca22747496f25e9b7a25b497b2ab982a5568979299c6ea4da4a5f01ea00128ed1264d793664d6936209c86bd146d27214692a123ac91a3ee48e323888ea13984ea5ef48eb7e89a4d238d98a65584f25d044cf51d88ea13388e123ac8ea65e49e30e69e25005cdc600549db007802a06c49c708d87a1270cb1634e843926fd6aa61282f268a49bb5be96620bc977d26ad6a268589a7783998d268d6665ee9e0e5d349678208e9523ad4761309945238da0a12f9a3d237d88e62b850312f98d113dd2a6137d4da14084de13084f664d44df65384de64945035369f161409525138c4e24a948cb0ad89523cd87966cc9601230d13a2f49129213ca864e0484b3238b72325484732e9f89210c91a639483f2468e3d171d9f216897be1319a19168c4f21309775166c5a21669845168d592166c59a17185a2689459b612859a610450b08fa04632344e3138883e21084c6142484320f9a1213c977120fc4f613e84ca5d747db00c802606c47c733192a51efc26e28e47b7195864632d8de11ecd1b2443478f1e3978662584ea5c8478f6219e365c145c34b2827244344d75ca84d5141c73651844d717084d61419ef1135d72e13597511dfca3232e9c791dccb762f846e700c802606846d36ea9af238046c70b4a0691afc7aa24694ad1adc07e1f8469b2bc9da91a5c742644451f44692e646f851e4ce431b0c682c653f465b1968b86106841e34b959919bc0825738afa0fc465f345813236646370e681020c546034b1815917ad48e74b8869175cc461d7819e48a85426dd8c12422435f23b88f231381ba0d78d81174c2723889ac5173c2c263945c35ca994e67a84d25e445bb38d94f5162dc5a1e345870a99516186457b28a8d16750457726f9b0e717455b7749e86358454b1bd827a73685376bf871d14ccb2601587ad079c162079452728589dd0fdca9a75143e7132820657e9b7e15843c329a8a567f043bf44492d10edcd7235d83f50e2ce26262a0950e0c72e518437709b869e5c6433709e826e45442df0089dad0acd53a56d42531a8827632f9869) (ReplayFast.packedGroup 6 0x2b68a5626c8d963138076162827222586ea1a1838a4e8458b460916a45d8f421ea890234e9639070c1c241943ab070877e431921a466839209c9c3638b8f3e6979f1e50a871e51143277138c91088cc4633f819e2ed41c31ab877e82b934e07087864469a22289932a6b796e24c641c301d871a2a2832634ba0ae0d381f627b89821d99a2207a9b9e0d68e423928e2a2e98e0a1be92a6162842a5f483aa28982226b797ea4dd94363518d3e0f497f225297da54a81c2626458b07d9a226e7871a0d68e4238a911a2899ade1ba807616294f61aa92910c9c34e07d876668881ea6e797d20ea8a266b783261e097e90c9c7220d38076162868a0c9458b07d858a5c2817e06e9b9e72d93191abc77e1ab91be81b86ea1d243e331083e251f474b01d8a8a68888f64b9874a55a9b3e3138c662958d6a29a8d72722911a09c9c36242946a38987a650688d622c940d23dc68644648b32d688b11abd21a1ba86ae81b91991abc0761df8a8a09c86ae3fb890a51a80c603287a650a9d764a8485321488f5260dd4a26093390a7c29e528486306488612a9c22e796490b2a2890919bc5fa19b45332238531290c22a6334a3f2a29909273c04a614498f2c79809260d6b601d42932868291155cd36155437b2c0837918fc16218f49773469f79253c9ce65741c705181c5242c9f2253454734d8f0d14eca92283854614e81566a5485734c8855224c1526a5487b6d5860e25a48572748d2676d432747583264ea47d3099927d01dc076155945e75287d120ec852291472b21587291f5c9224cf47d32f3855701d85561dfdd4a4ce475736c90c51cac90276346f733986f50a4c2921f446f773386f51c9dc26774471703280ce4a29e2e4e946f73399c760a589765b99faa355455724285551a0cf2a5164557155934d172c91a6ca455766c80764ce450362b988e14092a5152ccde04c9e222859636739438b2a28e6501dc0764d2436f31192a50abcaa679240770ab88921c9807615592de0e786821ca836e1bd838a7368cba389826a6cc835a06e86f67368e263c99b324178e5a4ea9e0215293ae6b893a10dbc68224f85ca0db9355172c72a0e792de3439ac20b0937641a883a3908f1e3918aaa24b936e27a891e28f8f52172937a1fa8a420d7c8520d746831a091cd0dbde2e7e3836d1a0c6f609e839e4b79202408817e14d883a47d45571c982ae22480763b18db21ca8e22155877e4e1455739393850dbca3265a82d23478b4219940771c98aaa22482ae01d89824b7839e20e836e1ca86820b49e2e09a9d6232e8b961c586ea35b8da609996e60318556428887a424455709a8d1e0b48766155875a19885f668d47172a290464a4928605f93826bf8ded1a0c0760ab88921c989821d9836e4b7883a0e78a8a24f87561c586ea3bb87d63558cba797868237e47d71ca893e2ef87d61a0907a4e885561ea9a511a0c72a1a086026f29a911c5c0760ab88921c989820db839e4b7871641192624a486ea180471728c996a4b7883a0e78a8a2f58a027748d1232e8ce21ba8d6e1c5898e37ed07a4e894f66bf9381263c98e1da92a63138ead1c5d3aa263876a2c292a63138c36321436f4b7883a0e7836e78b826a7588cba2e591aa48090225c791f50dbd2de2a287160db842a480902239f86ea1558df90dbd2de20e8a8a46a920240891f61ba9dd253d89ea1ea836d3acde2e3ac86653bbd2de4c6498f6b0898e39092e2428487b2a2892e1ea93827698f363d28f5a38e887a0d14ebb0439d213acce8e2939d853a4dc5e80a4b333468d121b648932a28eb23a4872a82b86ea2cc8d1e2248a224b7883a2b2996a3588d5a2948b9632e838a44f916a45d9c264e080ee3cd91826cc8c6223d8fe92ccc2ae3ac8e9282b807624f87661d58b324b7883a2a18eba3b2de5e7bb87d53aec72a450916a45d91021ea86826a44e933ac80763a44eb301d82ae4868eb23b192de20e8eb93b1cdb24844eb30ab96863ac48f706e88f53aed0e647d91aa81e92013a4e0ae4664e4f41793b5385c17e14d42af0aba06e2604c1b4d08db24d349831c9890b36c93411e2c176766472701d934d1a9d44636c943d0c8c75e4a942af224a0864b780760ab911e20ea0860c89e2e4b78a223478d5a3588cba2e5900a45d916a5c791010c8d2de20e92de0c891761ba8a8a4029142440817e1c9868215585890c8c6a60c842af28882ae3479d1a1e242af2f2878a32e92de0ab48971a193a90abddd21ba82ad0c8d2de45d8e1624f8bd6260900a450913e05f8d0e1c9827a0c8833a3898e323258c9236e8fe63c88c1a313952e36091822428895260d2de45d8e16402916a44f817e09e853714d83391a9d2de2888bd67748cba3388d6265a9176402916a05f89ea1ea891e3b49f7a46042af09c89824ea8e4e05f833a38b9c623cf871e49786a60ab4e4f41ca07a40b4bcb4b78839260c2722a29c32260489301d889236c807622486ea2cc9192347827227c9be232e9b1a5089d0e)) (q (ReplayFast.packedGroup 6 0x4ce9fbe6179a8e2519a790f2d5da5778e2201b87a268a844e69092c22f4812e3bc86f60c38d4a4ce9fbe542405f03e8456388805e0f2844610f9a82138806e0298b462d892c212e800a01d87961e8979a6a1960618f97fa07f81ce15983ae3a783126d68772201883214c9a790f2d7824109a462d18b6212e884a68f85e62f8888a68e88062c9894214c405f03e8e2211583ca111843e6a0806e0298ea62d18a5e12e851200287961e89a8658199fa2fb81ce0eb83120c38b761dc985e179880669e9a7e2c988820178cca30843cb4109a463a985126758bee12e8b4601b87a22129a3e1798be268e88062c988823088f963e79b666d6969a1eb97ee01795760c3984903ec45601d80fa38883ca1d4844610f9a8201b8bd204980a25e697fa07f90851d4c4e2388904257695de01b8b462f48ef23478d167178c0a1d487750f2c0fa1158e220f2844610f9a822978bd204b90ff28c9d1e30643cb41095da577806e2f48ef23458c1903ece2203e828301d884a32585e62e488ba4f940fb1158e222128c8e32585e62dc8ea620184ba14480fa10f9a7e67e9a8669e8bee2c9888263b8c220ee830e3e7985e6d683c903ecc963a9851212e8806297806e6919a3e68e99d62c988822fb8c223e58f9e6d99b5a5a687ae5fb805e0539576612828203e4ec75aa9a3e5e082163994e2338884423b14e235aa844a68a44573889996646845666a4e2310c8e2264f443310c842e68a4437386843664f50fb5d3979a112966543bca1628a9b75437ca5a78f50db2ae806e7ac8ef1435d9ba69f844e6aa4fbf2e18fbd0b5cd6228a812d02cc2d602c41e702d81e52f7dc2a2f750ab39990aa249891251350ab42a93c624593cd42ad42636d9421427cd46596508f5b697dd205d0aa5b444671199a9e20596c111ecdb650c446b6a799b61139a79119c80a20396c9118c46265f968e11e9965118c46a11884665b2446b6a0846a5ae4b934239aae42797b5102cd167888d5670a8b921024c0f3038d95433d96a10950ab5a896da59b4c1b30692f5149c932149509f2219aa1426c0121a98bbe2f487de423d64e22288825ea508b3d1940e249943d082d9ba5a5820a5f85077504940e249891250b496f283896d41cd08642f8dae431505f203940d0fdc3f622e504b7d3942110ed7ee10e999533cd7c633c4f873e19e8a3ce443710d96a91c6c71a5e05043690903f1139a29304da2a6658632689416b3198c5e71498e212d8c127df803205a83d21608a767138a9a33d503708297ed40bda3e2f68c6e6939a2a34f9452509890e519430b0c4830a277502b3e384b61428ef700a802204a43f76de83f66dd41b73349b8905bc16e06d42eb3198c6e2ae8c0a4cc87961e8954e3648d8e0e684b63049f7e00a803205a83d20f582ea20085827079c4e24d8cf63bd8a753c1cf4e3c14fef3238e630f38c0a398445f117842e111997d117d91a11799bd3fac20e3f8d7e210b97dd3f7cbba3554fbf3029ff212d4fb36a797fe53e99b51d5d0861d590b93e9dc2658542d72af82d50fadc260fa4f8f1449b4d3e1c9ee7588f393d9d5e27134e673999085231d60e2314f53640844662744cb58b84ca56a4f4f08782125eb4f4b58a84ca0004b732dc8b462f84f4336996c6083966d3cec4922e198f127bc9ee12746c33e38ece10a859617f86c21ae9a260bc86325aa847e6654f333f886653cbc88a68f46a71a993e5396ce5a49c4f234858daa486411f7149631029c0a6047830a1e84f1f426909e36a90a53c3d9ca66d894660d4f0b75295f13c1d6660868149081c20659981fe59b4ef725589dd138c542138420708182125bb4ef3049812e28c9ae93bbd6a213296cd11dc47611099bd3b1c43e5ae4eaf11b99a9396ce5a4a74e835a896d25a5855e3a78e9639d9b66813403b5b496ba5a5803a5ac4e7f6ef9e0d399d0be36d90b9396cdb64a64e4f5a896ce57e966d392d6ba5fe9a860f999f9388c43e6594e1b831845a10b969537ec2366344def39b97fd369c21e081980135ac22e6274d3308b87a113bd91a66584ee670477768a9a4a68d8d7e1dd92f9332ccca1eb4c532dc98f50f2c05e1eb400752c80060f24bcf0129fca2734b4f2d39ddd06dc1b612d4bb747d87aa4834b6742787aa4234b5b05e8b652d0c0762a393e51b9c6e677544eb13a988d290c0663e149ef0199545260c4ba1c2494b3228e8d242dba676048f70678241224c93222448d71a491c5225c89640c80d641f489703380ca499479b09982727bd93391e1c27238547830e587991d3cfe2555474b5af823d1c8dc1e32343df5aa9a3e2039a39023c3de023471b5aa81fa5fb46fb2fc86eb02686af2db84063a08c511aadf965ec4557290814e7b2848d01dc0761558bcd1a2c85a31e46872a28a8e50e458b1e98a3d070c2720e2407701d8dae07043ab6e58245070c3aa82381c10eac77e0ea871a7af91190eac3aa070858a1d391bd162c1c20ea877e38683927c79a5e275877e7528ad6) (ReplayFast.packedGroup 6 0x7079dba3e985e106ccf4211196a9065c152421416b5aa8e8a39340df75882d502edd62636842502cc01e3e0405f3999c861d5400f325800e2f5805d003c00e670999601d805e10a80ba02c84e2632974e13e80de66f8b1205a99aa18f8d465f88e123a78e9a3aa8f6a2e88b9a20181967f3416b003805e02c849a037d9c2665974e13e98ca01d842a1229696084856e3a68f6a05a9cc666e40b3037800e5a580ba6709996017842a12387a202c822e32397e20f98f8e66340b302e805e1e587a201e800e670999610a80b266383e65f8814e069800e665805e66e821e3d19f3e2d540bb01780ba06c9ee263241b332580ba019800e670999601d805e10a848a2f18bda64684ee2ca92a606c81f6067967a1f7806266d41b3003805e02e848a0f381562f6806606980127cf90aa66e40bb017849a0039696670999601d805e10a80ba632974e08484fa2f6856e3a68f6a05a819721c888e6de99b502ec05e0039696665848e02e99ba0878d6a39940bb00399c2665805e10a97e20f9998e0558512129400f00398ca0179ee202e416b3098ae230b40bb0038312017800e6329ee2017948a02e8c95054c2061c640bb113800e632805e1e587a22f680ba2d583f600380ba11398ca01787a21e58b562f6848a6de81523c18c8e31b8b923c741532f698ca6de848a5aa978268e83da68f40bb017844e00398ca12280ba054820641941536328b4612284e210a95de5769a465aa97825fb809a07e8f4635e816a6928bea1ab40bb0178bda00398ca122842a6de80ba003805e632848a0818bda6de8b9241640bb5aa97825fb809a07e80b9003c05e0549ee2017800e064cbd61244153017948a003c00e037cc96017848a3fb400f017849a054844e017844201e87a200381f6067819208b8c8e6d09cea4a98bda2f1807610a845602680de02e87e23e69c1e336902d037d2a6115809a165856a3928e9e39d8fc610183fe2b78aea18b863206c9b9a30a9ab902eda4668f9a3a0f78bcd003c44200380b305585127b2400f113805e11087961e8807a0548bc62ec8bda21c807610a80de12e819600385561f88c8e0ef89325779a4668a99d617997ee02e836a2d583ae3188a1a2c280b23268cae3289a2669386321698d01179cbee8208e863e59fcd155c4ba11387961e88c8e10383bf0ef8b5631b8f99103da4668f9a3a6758b262738bee3c040df01787a21e5807a2f18bda4a99cea155845607383ae0bb840e03787e222989723de8cda300894d103cbc63e6952a10340df03783bf3d09065037da4668f9a3a03797ed054cc961138076017842a2f18bda59f844253387a21e5871217e81f60e6822e0e38c8e1798e4a15a8e9e3a58e763f19b66393809a10183fe2b78aea18b863a05483d20ef867a19f917245990e246384cb27d88410efc62e0ef41b35fd9a6a0f999f5054d4ce01e92a673a81b23d284ca1658c2a6ae81527079889054cca63368a9e05445fb0178442533807a2f6967e113807610a81ae069863612e814e17e800d1d4d52a36545fb1e8879607383ae0bb85e636983523d1954e418904e19f9051179cf120f7940d14ccdc65999e0e5ee44733b18f06399444f1138c95115ceee5aa440f365885e723400f5aa96ce5a8855e3a78e963a68e766d98f6a393840e053800e069840621c9fcd113c05e2f585e1111d03668f4443123805d10cc8123bf990d038dbbe03843cb01b95590c3c30e1e8405f01792410c4c50a138428366f847266a427f111843e6a0413b10c993d025c27e11184425b2405f3258312017809611392c22d1806e67081f601d8456138974e32399ba302888a04e8bd20f282821e8839a40a43cb22e90ee3a442834f093de426890e4f6413b5d399c266e888a21284e22d884ba2d182821798be218f99b620197e2015853204e83c9115c236627444f632991a08d85ad0c4c09603ed9963ab9695025ce22017807610c80fa111843e6a099666a18b624b0806e11384e21158bd20c48dce04a809632343132f4806e4b08b622d1960a01d831217e90ee1f89b7a3568a9a437857632345fb22e949a4f943133358ce67ef8cfe5268311115d79a6a1884a69f85e622288ba4c6444f12e81f6144822a67e97fa3a295f903ec43207d9a4664f9a2a1139a422d18b624b084ba03e87a2373823208d97ee13897822128c8e68f813a302888a1158bd240a44571798be268e880601585320f2db5e06240fb4b08b46691807603e8dfa13897820f288ba43b8c8e3028e910f2cf2e4f943136f486a503ecdfa0a0405f115805e03e969601b958e562999667099aa11c99be2d18b624b084ba165831234d8bd204b8ef21bd8d4a7179fbe6728be62c88c1e3e78fc630a8cce3278f0e17e99a10c4c45601780fa5a599aa665847266f85e21e5958a5638b4601b80a61e8830e323883620b89de3648f990c3c12e0c4877103ec05e3ab9995017c45603e805e38883ca111843e01b87a2581960a6a092c22f4812e3bc86f60c38d4a))) (q (q (ReplayFast.packedGroup 6 0xe805e12c8b8207f4153054904507fce5a399854e0f381fb5fb820268f41035e0820e5eb40eb03a88e103cc02a7b540eb5d389c25bb405f0178c91026c0165bb408307ea05d017c03a017800216d85162ff84b201880820c38f45020c5162ce8bd60fb80226dc405f0178766020803a000809a12e85223119faa03c842a2f58bda18f80ea04081f601485663a78e5e39d81fe3e8991a6618e6e5f741ff66d8dee6a9405364f820a5fb9a3a0148fa27c69fe1040cf46040813b08681fe6004103082908a68f40f301780f2727803a0008bfe2ce8082017809a12e85223119faa03c813a2ea8b0a71781f61d9803a18f87a21e581b603a838e1c4933a04083ea440413b07d803a07883ce040c3528168886015876618f813a1598e9a2289fe23f840f302080020268c467ea803a14884ba017876618f80ea03c904605f929103cc352816888604e821a42840eb5e097ba5d383ce65896ed026c0023728039017c012020800200e8bfe2ea80ea0268ea20d4805e03c85223119faa1a9a05a22183cd03cc0023a88bfe2ce9c5e2ea80ea2f48bd612c83e604080f26dc803205887fe09088020c243e73bd9b71017cbd24128b3a7178bd63bc80660178c461a9891e24690b9017d2a62b3805d0f3d7825d3842e5cc43370cd8a39020c2120208bd6490430f7fa823d026cbd614640831238081018c0620269a3e3d396c5026c21608696a9020c21207840635e08f4e599403b018803a02680810a8dffe048d19e04840830208c9103ec42a6909a2a61286c22e840830188002020830e03e8039069d7825d3843e5e640fb4b087961e88b62002848a01b8b522f48baa30d86da7098b323a4893606d9cee7fb8ef200b838e0a8876215f861d020c002018830e00e948a21b87660f381f672783e612e8082069809666599d669296aa1289781020c0620c3803a52280020f39c9e21b81f60f98b32092838e0fd95820208baa1b684ba1d980fa06d91024ce827260d986e59d8e7e61243f752287961c480fa6e391024ce83eb51891a90f9d48a21b87662d492a60fb808203e91020fa89bd0f3c002018803a522886e0f680fa411430f018803a306809b7218409025c0960269995082da3a2219a3d06ac49a21b41a702683f6069409b025809904fc4c65a840a701e852e796403b324806200e806e3e680022d480a607d85e21d9848a2d892c221b84ba30d8dce7238d9635c8bae04a8092028820649085663a59b6606a820a04f94b2671843e6a2420b663843e67e41ab5ee975e5b696ed00ec03a324409b11d969500ec0a607d85e23e69e9235e876600080622d481aa10a83e605183ce14b8d322c18c321f6859215a8e9e3a58e763d8803a08299c66a29a6e02686320ff420b7838c565f888ce66e41ab03e9241029c00201885e23e681aa324806e00d8aba2d4848a2d880a630d9c8e3658d722eb830d06ac1aa01883da41941ab000806221b81aa1228c9106ac0020188f9a178886e1e5874610a852e35e8b5212681460828c3206a43f715b8e823a78e760fd99c63e49ab50fdc6ca26943eb15a8e9e39d89a213189a903ece2203e428307f84c65f9427f0fa827e0a043eb665903e61343db3c183d90f9c42a35e8b5212281460f38be630d92a60f984c66639a161ba96a10f9d7ba5d3975e1be96650f3c3ce66543db5aa97820859a3d069d78214c974d064c8ee17787fa7a64063069819206985e2100806281287a1093cc9200083da140409f4f389024fa40630278002069806230c8c3e0518c91018c1a612483e6027824e069840210a8bda7ea87961d19066543806223e90750f9c09e00081a610084960fe81ae0f6cc36051420b419820a3d083cf6759a4a1be96a9093c1a617881932f58c91051dc8e1d4409f06981923e6406366e997a6829ab26009a9a69f8b6e2fc8e6e02781460188b3639c85da2bb8dc2165859e326824e1639a65069c1a649043bf2d29a71069c40208481a608d85ae62341a7100821201983be053881a80d9e5606943bf0d490663fa813b04e99950d4da3e37a99b90c4c45e66597c6690421310d8e1a665400f08b800d001c55e3a78e963979b66001420769299d65fb9a3e23381c9065d2761e8418f46789ed05adffe0eb400f02d836a57440030038c8e2e1820600098ca0109bee802823d000cc8e00380026fb8e61000c00e0658c8e0818e6280281f62e180761e8879632582360e6838e3f3865619486462d18ea629786d65538f8e12e818e067800a00b80c205a833200082123788c7a7f98a6a1ed9b1657883ea4ce95f2078831211ba0b60d443133c4840d084cb066c382126098a9d000d62a58194f2576800211b83e5084cb722399a0218542073258fee003848232381961e887963f3877a1d0873e19586520eb8f9a5b995e273b4137252813657641970658c9507edc5e7ff41970038c8e065848239841973238076003a00a07e8c5208f819507ec00e3238b863068c5e1b58dfe3ef801e0f3a0022d19c52) (ReplayFast.packedGroup 6 0x33488f207489b61278a6e00d80f5014c00231f842a07d876601e84b27df851608f84ba3118116284805215b8e9e397813a069898e65e99762028886503407b005800231f8b862fd807a060807101ec196100407311f9f0208f40670ec88dd00dc2a60984017019803631b8072005820a0008c7e06a807a058401700d800231f807a0c4806601c84b20058c6e021902648f92362459a3e6009aaa65e84ce66e81be2c780e236d8cf1021c1a201ec06600d800201c80163198aba2fd8b5201e852e7079c52312893622b8f7d01cc016019803631b808601c840219c809501cc0860058066000803631b8c7e2fd8b527079c8e0ed893602581ea2d5874602690da01c409b00080360198c6e0058b520ed80960218bf67238c7e05a81ea1d185e1025c03a0059065021c00200d8c7e025806200581c6409401700d800231f809a005886e05840730288e59005c00200d801601c8c7e0c480e901cc106026806600080363198c7e2fd8b5201b83f275385e1005c1063f2810607d806600080362fd815210084aa1008c7e0c487663198c6e2ae8bf612e8c4231180860059dee7149c8e05b807202b8a121f9895e239895a18a81fa71341530008036026806631f8b52490827e19b8f65041c0360008c7e02580eb490809b00d800231f809a03a84b206a822a0458236041850207d84ba311821201d81dd041c00200d806603a809a3198bf604a9f0103ac03603a81068118401041c0ea026806600080363198bf6071810605485e200d800231f8b52311806670789360ed8c667148bf67238aba74a9dd204089b619d86660d99dc5077d2ee4ba92f1071c00200d81ab31f849903ac00200d8c7e124806600d8c66000823e0458106043809a2fd80ea054c12a55840eb00d806631980022d49c522fd9c8e2c2809a10a81f631f84ba31185160f485e274a9dd204089b619d8666771834e01d81c5026c42a00d800231f809a03a849608d822a000803631f80ea12c8766054850103ac9c606a409b000803631f81de000803631f8492000803608f8106045842a1d981f631f809a2fd806631981fe0ba820e4a980ea558420f12e8c46284821208399966909a2a5fb9a3a2c6909d083cfb215888863a5940e202820d084da3e6009aaa53e99b907fc42a07d9c9e5229d2a774849255381de0418a1643b9c2619d933a5589fa60a984ba31181fe170856260f97ce2599835021d58a53c95da02194c9083d9be683a082601420b08aa035080c3b20904053014978107fc1261668c124d4415312e815107ec25e16041c70a983365f3984a60f98368038ae6071416b1248d627ff806e28a9dcd005c01602640836aa96c62049a99019c0360008c7e30680660208f9a1e884921e58d560f48bba05a838e2cc86da1568caa26d86661d8416b0008c7e00087961e88b320738169077c7a208c8499069d97e3e89a9d04ed7323e897a9005c05215b8fb23a78e5e3e8991a65f80165f7403b00e813a07e415364097d663480e262740a33d498d1020c002019808200d8f9a2cc852e3118c7e35890ee490931a43581a62218469020c0360008c7e05840673068766000803631f8bf64a981520198b5201b95620fb842a1e8808202881f608c84aa03a40fb6909a3e03e880a68e40eb026859603a99965fb9a4268a8b6a6cd8d4639e843a3b38b161ae9a4e17f8c1103ac156131998e00597e5026d7825d3809a5ec40a300080362fd80662d48c1a054806e0fb95621e587a203a80a20da81de2d5816631a81831c98f9903ac00200d8bf612a80824a9906600e828207e408300080362fd80662d48c1a054879627187a231f81ce3e69c5e05a4067000803631f849200080364a980667c38fae31f83120548c1a2fd81e20209c9e03a8c3e71784ae7018ef503ac3124a98c4a4a48b4a06180e9020c0360008c7e0c481e24a980667c38fae0548bf6411818230f80826dc41830c492a631292922d2818203a406701981a3000803631f8491019c00200d8bf631f81520c481fe30f92a6078806608d84b22374067019808206841ff31284922d28d560784153000803631f849a054415768384c65ec415300080362fd81522d48c7e30681aa0f680967dc83ee07890461e5828e717823e092836a0fd4153000803631f8496025924104ac7261784127082978103ac31203a9739040ca163348d51017c4be681403b04096ed00dc03a0009b22000803a2ff805e12a8516055800200e8bfe017803612a8c4212d802200a9c8e3658d7214584b20588bae049823e090839a04a41270498212054403700e800200d85162d4805e2ff9c8e303403700d800200e805e2ff81571248b3a0514037000803a0178bfe00d85223108c466c89c8e3658a6a35c96260559c86058c3124904157396831208483ce2eb9faa0d4a05a221940e4f9943e243847900dc00200e805e2ff9b72055816207f80362e08e5900dc0362ae83120848b3a72382423658d727148bae2de830a3bd41ff4a98002)) (q (ReplayFast.packedGroup 6 0x7528051027ccf644f8ebe444827a61a405302b80f64ce80620149d56457913e3af9f89014c0ae4ce8a8a01886e21bf80f246691824a990e6014817a7ae9cb1018dd4a7c780ae027806103ddf1e027c79202740bf47395e6006409f2a59d566b789b202f4063752809e01890ae755941603380ae1b8933a02e80f248140bb0ad8099018dd4a02780ae02e806203cc3967c740634ce86e201840bb02b933a0279f1e0e586e27e18e266cc9dca46e409f02e90b202e80ae7529d567c7933a1b8839603080ce027817a4a986fe33d82a60949379027c09e0ad920902edd4a02b80ba7c780eb4ce86e20e590c6141902102ec0ba02b40e334f8019030c39603040bb75586e27c79ade0e58a0e4ce827203080ba03389121e980e238b833a05d817a0db88b9038c2722828f167188f3e73c82f63508951030d33a0308cf60a980df094936d030c2721b886fe4a9817a0ce8e266cc955247d40bf3668da229a8d72319882902ec7ee033891220740af01d92f502acc76768934613d8e0680240a70ae809d028cd6e1b7409f27c82727878339026c9f27e18272787409701d91e5024c076477408701d907d020c2a6094407b465850648540731419405019c14a36f8621018d0c2141901d014c736439404b456801a47b4047550874d00fc2ee05e970e1b99811006c2b62a2827270c9ac5005c57e198400f17c8661000c016006800280280b61b58c91001ca7e1724003005801a0008052001847e01c9b22100820a0049f3e7d94007014801600680b6000803e011804a6c884025749f420048c6e2199f3e7688b4e1098af22bf9f6e312800e12e842a01d988e62b98d264198fe2cd8005012c04600f801600680b6018804a574406300f801a01e8001011c03e014801a00580020189b22100814e08b80120118c922ce824d011c0b60118a35018db2234c8401012de1a57f403f01480160068002120803e14b814e7b2814e02d822e32487a228d8012011e0b231b81f100fc05200f847200f8016006848201487a21e58b563248c6e0188f4500fc0161208c92014808200480160008b520ed8aba07d801a019848210a80b62fd8a367f48c6e7078d8e713824a31d81f224d81660578a7602192a6312804a21c889a011803e05582ee64597aa1319a05021c3d233d89562588eba00f4083005801a12080521e58c9228d87423e640476909a2a3518045014c01600680b62f5805211f80ba0208a2a021822a27b40870008016006805211f807b6c88401014cbd632480522f5849e00680020298079014cbd61279dd200080160149f023248cd62e19e7d020e076433407b0148bd6127801a0058a360188bde81d909243b846602040532f5805232440671459231014cbd6127801600680b602e9dd20148a36092a076285867600f9579012c04a5aa40475aa9a420119a39014c01a1e880161e5800e7748cba2f5849e02d80ba00083be1d98d3610a80664ce8c922f79b764588bf66c880520f4861203e92a6312815621c8079014cfd6014407b01e84c659984325ea407b5a8843268140731e5863e1e8800e10040673558a163399d0a3f78425011c12610c401b01c85e2005804601996be2e280aa1b58b0e00680dd01cc01601180665af8b862c3801a7a48f9a5af8b8a02a86d602e82d5019c0460058486324806617880660058046121847e3ce954e3e640670008016011848611f8bf60068f3a7589e8a3e180f2108405f2bc8071011c01a06c906500dde32063401b0118c92011801a00580022df8b3a37f811e3e68c1a006801637f8d1e2f480022df96be1b580be030809200b804600d84b221b81f61d99c9e4908796322813601986461498d4e4a98e0e4ce9dd616c861a54284ce01792be2038085019c4ba14882061598e966d988161168065011c00200d801a0058b865af8c7e21b8462490403700d801a005804632440732bf8c49012c13e59940472df874900dc01a0058b861d2401b00d80161db8036324807200d801600084822ce8bd62f6801a0129b4a011404b2f58b3a30c814600440474a980021338b3a0058b7e0048c4a0ed9c523658bfa17780764f9809e24689064f1401b0008016120807a01c92a600d842a07d876612c84ce026887222a805e0069a4a64f97ee5aa83de0118b362338929006c56a0218e9e012880e6d68de61eb801a025409b0058bd62df89da1099e923e640972cd97dd021d6a212f968d017d9760179a3901ec036005876e08f407300d80161db800230d8c4200d823e14b849e0518bd63e64067661908e64a40533f0913d00dc002005803601485e20008c7e01c849e043811600d8f3a4d180160148b862fd87267749e7e334807a4a988c6019407b0008c4608082360a984120cd981501cc00200580360148b862fd812a01c40532ae8c7e2e193321e5954e36398f21098b5211f8072007802a00b9c1e08f83d20cc893622740370008c7e0058b862fd9b1e01480121c99dd20ef9c5e70a8d627ff807279f8caa) (ReplayFast.packedGroup 6 0x6cf9da24d18b8602d81e66ec8d727d083d2039404b025807201e80521b883a602e804a43183a2511817e054812e1df404b02e880601e87920e983a201c809201280521b886fe75281ae4a9933a3b28efa04e87aa14d97c209c900e43a872e019413b02e807a0e983a201c805245e813a42940bb01e83a60e88072024804a1b89d4a4ce8bca47e916e425946202e872e1c540730129d7e01e83a601c906504dca8e42c92a62d68d6e053412f79e913d01cc04a75f814a04d8072012807a1b883a20578602055877e019d4f638b8f3e247817e07d8a223859e7a213826632e9c7a774912204b90f20348065057c07a0e88092439815705281361b881531e1877d052c04a75f807a0e8813605f8072024804a28886e2752933a45a89f209c833a38b9c623cf895232e9c7a7748506474830246941370129d7e04d877e01e83a2014917604ec09201486e203380ba480413701c805250340ef752933a0a98276020409775f8049024c04a288a09a01e408748b9ba2056407b01d940a1c0804a01e808681b80521b8839e03a811601d9086180939d021c07a012808601d80521b89d4a2f2915a01d809202593ca4e682b60568a062a18e4649a9c621a39619024c07609c813604e82ba03b8092708868e2a191a104ec0760e2939104dc0764e591e203bc73a51840a749c868e4e7408701e805201d804a288a086752807202191464548ffa45287aa27a817e24780a62f59dd232e8ce23588ed225d914d029d1464528ffa24791521ea812e43d80d259a9e465b54087752a08601d93fa0218cba1b88fc1021c0521b89dd201d889609c80ea0218e1676f90321a3906d021c076021939205f80a503ac0764f9407b0128a223478d6235685f6183807a0b49d221998486395407b012807a0148d1e2888d5a17d8cba3588b9660980762ac8aca7029e2e2938a5203a90d2454914a451a02a21380ee3cd914e6cc8c6223f855103ad8262888d1e1b88d5a32e8076037cfc24fe407b0128d1e2888d5a17d8d1e0b88a222ac8eb101ccbca012c07201e804a377919601c807a37795f603a82a60e98ada26b9d5e29480de4ce80525cd804a09c9426020871e3cd9b3251489d623c88be48540eb01c807a37780de57d933a5cd804a1b886fe4a9919604d9425037c052012944101ec04a01e90bd01cc04a01d807275293f501cc076012807a42080524f8a08e45586e207093d2012807601e90821b89a5e01c91e9020c9021ea893e30598763139bc25958c81012c0ea82380de014804a03a95f64ce9736511942a466813a33d80824e3413b1b886fe04d92a5037c0ea823804a03a95f64ce83a65cd80521b880fa04e8cf60a980de44f8ebe052916a09e81761ea824a7629879037c04a03a80fa57d933a09c973604e80de1c78f363c99b320a983a67578ada2948a5a26b89b6054815605788f206e9d8246f415f4de9cfa4824157240981d054d5f633d83a6275837206e82521ca9379037d5f60a98cf6037933904ed5f64ce80521a197361b886fe4a9813a446414f24082ae3c69aed04ec13609c892e35b948237c91f638989d60ab941903ec0524c640eb01e80ea75290b503ac07a012893e03a80fa33d982241a893e020900903ec05277d909242886e21bf92a604d982240240eb012807a0e880ea402404b01d940a01d807a41ca08e752933a0148b424f986e2456827201280fa1c7813a3cd413f0a98cf6094413b24b807635b94820ab91ee27593f1012da5e01241371ea827228f9afe37c40c3465921651c94424e28a8e74c407b75281367f580c24ce813601486e24659472510807a0e5864277d9425030c1367f5813a05f933a1b880c20a9813e052d33a734913d04fc17e1b882720ce9cd23858e2e4db9c623cf9ede254925a34e8d3e2f69865030d11a04d86fe4a9805207d81ae04e817e4ce86e209c833a38b8f3e2548d3e00f86e24ce813a05f82720ce8e2e3cf895234f801a34e9c627b78e1604d839603091aa2f6979d04ec052511805250e86e204e850645d413b01481361b89176480839677d940e033813904dc12601d940a7528d062aa807604d80521b886864f993fa81b8d6e24b91ee08e96e216e94f64fc8ff23898d826cc8f5a31388520d6413701d81365018d6e45580524f886e253d8e2638b8e3238e8f3e382813e4f486421df413f2aa915604f814774e933904fc17e2a3892e28f8a460ab87a621d93ee6b88226591413701d8136456413b4ce868609c8fc234f9d1504dc07601486e25028b424f98d6e53d8e2638b9c623cf877e24b827228f86420ab9ede1e980fa04792722878bda6da405379d805104ac07645640e30388fc1049c07650040530149f1e0e99d4a7558105047c0764fc411701d91ed041c7061d79b76088404b01d804a34f8fc103ed3d650a8dae50940534b7805103dd82632e80633f09339014ca9602b805272983966b789ae57a9d4a2a59ca62169d561ad95323118aa66ee4053018919601480624024053)))) (q (q (q (ReplayFast.packedGroup 6 0x1c183864c98065003cdb2003404b36a93b9003c00e4bd80964468daa4d284161b8804a7748d562f48a824b992424c291be1728fd21e69319025c03e025809b0068f99025d11a1bf92a61b88a820128d562f4932602583460d0879a2d6409738a8f7271a90662499309003ccc200392a61bf915a34786e202593e60269b8e4fe409b09c8fc21af8cba6c693d5025cd1e00f809660993f9025c6e224f8fc25618cba38a9b1a3dc9f4e71a8106249908500ac272439400f609933a00386e246f8506446400f12e8d1e0b88706702873e81a9826003866a17d85ee15f9d9e4ce9dd2355892e2ea8bbe1b58de26ec801e00a80b21f884a648e84d635f8c3231f9f52025809a1539241026dbca42481364284097488995213499ed01ecc4606790dd01ccf3e162875d018c06233e406712e806601c8bd62f48b6216f830612e8cc66dc878d005cd2600540737ff8d561839511019ca327848dd60c540631e4805309a85f61b1404b32e8ce6018403f01d804a00f8051012c09600fcfda02d807200f804a3ad874217d8079012c07200f8b3e02d801a0199192019803e3459c066e4933a00686e24a6804a4844067446803e3459c066e4933a1b8806602a804b0ad804a035809902ac38249840671b891d646a82ba1a3806501cc0ba02d80721b8870602a940203d8eb502ac01a45590f63ad9d1e02a860a35383b262440bf24c8a163a340bb00693fe456809602d86e2029939e0ae9b9201993f902dc0b600f8bd67748cd63389b6102dc0964569b927748cba1b880dd025d40201cc07601c4083811853d01ccd3601492f5019dac670b9585016c29601640531bf92a600f80520198256485406701480664ee801a5198a8200f86e277f82c21cb8e426cc9ea638a8f6e0999baa48b944242f839a735942627d8ac624394521e78c6e216819230f8c8d019c0520069466019803d014c03e014806601c933280991be1c4839a2a086fe1b880824b99dfe0b08e427a98e2a09983460c581760909ffa3319f9e62f40830e689e2043860657f824501cc25627e8a8201c902248b8e2a3dc8faa2b191f6248891648094b648240732a092e677f8e4238a922e41940671bf86e246d98c201995727a4960e17d85ee15f8a5629a8c6670789724ce807220a81ad01cc4d630f90662309319019ca2e2ae91b634b86960b4957217c8a626c28e8d00fc6fe4a9911a00f805201980721e7874646f40731bf924605d824a0909ffa62f8cc618285ee2d48b620c9406700f80521b887920e380960ed80b64808066020807247d933a4829f86243933502dc9fe2a09c421b48e2a4828f7221994de75a40971b880521e480964ce80b602083b502dc0b63908e2a6ea931902dc9fe027931a7a486d25a4409f77f92e5025c0e24d240832a68c3e1f38cea0f09f2270f403f1bf92a60209196020803e2a3801a464900a27e89227819c41020c03e006808242f87d6519408300f8a8e00686e2282808242e9c421b48e2a42c8f7275a891a024c86642440831f5805100fc6fe4a9803e402803e45d91960208a8227e922e38a8f722b18452245916a52d9181020c01a464403f00f9065016ca9a6e1403f014805a020803e024933e2499305024ca8205e86e221e94b64ce82720ce8e2a3dc9d6a245945100fc03e024930900fc17a1bf86e221e933a09c833a38b8f3e2548d3e00f40831e4806601c8082024c9264cf40832b4941901ccc6e14a9c7d019d8de0ed405b014933e2459436249886650340530069341012d16a0e093a1006c01a7f58065006c092012801a04c806655c80720148ab20168096024804a006813201995723e29a2201486e24ce82a6027973602d813a45c913a45f916609e808102dd73647f91ca48190e203b91f1027c01a019933a0258092012813255c8f8a68886e202791ba04e90065b8917d024c0660068092012409f4ce8052025804a1b880ba4454097012801a04c806655c80720148ab21b88d36025805b6ce8a0e2a495f6016409704c95723e2933a34d82a6025809e73e80bd025cd3633d82a615190ca34d827203e88d661a405b74e88920a787920ed8af22be82ca0f182b212782de106961e01640671c0801b01c8c5a02d812601d80724ac804a1b8806600682ee04b8095006c076752933a4568076518801a1c486b20ed8e0649c4067019a06e04540671df8076456809604582720129a220198ad60e48ada6978a5626c8d9631380760478c164f5406701d80724ac806601d939e039908504ec01a4ee867a4b440fb0bb893e04f407304e9d4a4ce80fa06184ba01280521b88072052814e44683a282381ae0129a223e281ea6e796e9053d33a0528f8a06184ba43983a282398aa06b8bb65c5414b070930901cc07277d413b12e870504bda2201d811e45696e28239085039c2ba1a485d102ecfc232e94c64c540b725e8049025c07601493e5024c65e1e49d7d01ec65a7a440737228a560128a1e1e48d9a0ed89d22f09641019c04a68884f6) (ReplayFast.packedGroup 6 0x25827a1bb9f8a736800232e8e2638b80de3559b323cf8bd277f9d0241e93a21e9813e1d793a9025c012025906900cd33a279826a00c8cba7e2906901ec02a002933a01e865e1c4813255c8b5e31b8d1603f827a1bb9bfa7a940ff1c4913e4de8e3e24380fd01ec02a002933a01e906a40286ee14190c501ed33a002802a2b0807a00086ee1bc913e015938d01ec9e62a086e203784ba01e827a7e29cda32e8e2638b8e2a7749c623cf8f727409eae1e9875e058919a4a882b61a79ac5058c92e2a08aa235b80563d6887645d407b44f85064e3402b002933a00a8fda0048ac201e81024a9876253a407b28c996a0039c9e2798a822b09c0a34782d209a9d6232e8cd62e581024a9a02a1b694ea424871201e9eae7ee94e23dd82663c59e425b9407b2438c8e31890b100ac00e002933a27980122b0802a2ae8d167019d521c4874204092a61e89bfa0eb8356639807a3908e462e99c62041827228f9f2a41782f9041d16a1329175033d3a213293a900ac02a02ac0121d8810500ac0122b0802a01cc3ae033402b702800e002933a2b081061c481024a985d600a919a50a883e511402b0159119002d33a004800a01c8a3265a81622ae8d162d7886a5239eaa7018c6e31f80aa4058a32727839a0b380de00a951a02083a9058c07200489e6058892e2a08aa2486902247391d635b9c9e09e86ee74187320378ede3b88c4e3cf8e363d7932e740834a21f9201058ccfa09a839a32e9f8a406407302e9c0a0048ac247391f640890e61bb9cda04f800238b920201c80dd00ad5e20f28315002d33a0048ac20028aba3459c0604092a647d90223f6807a00a8161002c00e0048ac204092a653a9022727802a1d8800a70291f601e81631af9201050d14272f935502ec01247382fe4394087003828e0e68dce27883ee02e40571cd8d6e279892e2a08aa209c9de20ad8e3e3908e467ca8e2a2e98f56718833e28f81420be8056203818a37d9b5a2548b2e1eb403328c839a0b395067568d1e7038032009825a3cc8086107413f09e86bd029d96a37640132b0813e00480a5057da2e78540130048d362b0813e178401304f8ac200490fe049413f00483864c740cf003949205740bf2c0869a04f40132b080be00480a502fc01202f874604c911a033957236792d631b8fba664837d054d2a6040c11e014404b01293bd031cdaa51440bf44680ce040906603180be052ca823ee99921bb89260dd93a22e79261031c26e2a08ac20528daa1a88fba1bb9d167dd89262458376031933a50a945655981e1052c26e27f8a822b08fba1bb8fb624980020dd944250980de0788bda6be40bf02f9c0a4ce812b27f8a823ee86ee7e289260dd8cba7749285040c0124b540ff701936d02fc2e21cf8abe2858d1e81d80be19a40eb2b086ee000827a2798a8240280de3ed927e45d8e2a3118f72700845245a40cf4c980122b080a703580021bb8a6500ddfb24e24013054803603f8ac20ee801282c80a617840cb3118149029c0120299b9205a40a704a801205980ea31180a63388cd6707a07d029c12a09c80762a0857a05880a642140132b080122b080760ee915a421810203386a680f817e3dc8ba605b89523ca8ce677497261468d8a74f80ca5a2416f2b08cba774939e5e58519033cac201d915a42181022a080ce3ca8ce6774896a146904a2499e824e740cf31181022b08a8201d82720299c0241240a724980ce3ea94e23dd8cba7189dd202982f5040ca822b098267028682412827224980ce3ea94e23dd8cba3c59c622098d5503fc0fe2b0815217840ff03f80360548abe0408d1601e80ea0599b8e05ac0764fe416734582721af9c06058c0764f5407b0038c46067875e01e8c961509fbe142410303f80360548abe2b080760588f2a3398a166099cca774851a01e86a6026904a001939d026cbd204086da325407b285893201e932e3378a9a0269b0e80a41630038ac224f827205886a61af904a28a8bd236e8c9630d8e91058cc460678cfe1428541053c75e1ee85d503fc076054915900dc076054814e4ac40230f4800e0cb8bd637691ae03f8afe34682a200d8022108415f01492a5056c00e2bd83e1055cc4251f41530738105053c00e2b08051052cba638a833e1e28a3d04fc00e575413b00394fd04dc00e374412f2a4896d047c00e2604117003954d043c01a1e841070038795040cd1204040fb34481b503dc00e18940ef0038629039c00e18640df0038709035c00e1c040bb6f3831902dc21640e40b3003976102ac93a0b1409b2728575021cd1a0de406700394a9018c00e78640531bc8001003c01a003934100fc076502400f00f934e36c80660038aa200f801a01891ee08e875a2a08d6e00486f601493fa4e7892e2798d0e0b0815a07b876a39087ea2348f560d7811d018c03e02680aa1bf92a600380621bd933a29e91be4b9808641940ab003803e02680970e68cfa1d8a025019c06600f8099019c0664a986fe4bd406700384ba)) (q (ReplayFast.packedGroup 6 0x1d8930a219932901cc02a4c640430048ac201c808236a89fa003800600a800a2b08116511919a0ad81021e592a61c484ca639815a01e89060108095020c0064d240432158041011c00600a94424ee938a1cb9dfe0b086ee1328e425098e2a71094f64a9811242f4043555954201182e60a6810a1f2819a02340170a58a1a74882d224c8aba34b87421a59af60059b46107804204680ee33a8085001c00a0019b9204c957202085ea02e4083002800617a8006345800a6e48132793865e1c4957200a8a826fe80820d58e4238a814201689064de87be4604083001800a6e4865e1c48e3e446405b4dd87be45d40070028a1600a8ac2016800602086f6054996a02794464ef872e0b084ca0269429027c00a285996a12e80fa1cd8d6e02786ee0aa809a4ea8d6e1cd8a8203393a2262899226782be2468ac63db8f726cc8ed63f991da38a835a0288d8253d81c9027d3764d586da0b0876a1328c4e4db8bd23214083001805a00a8082027938e46687be4ef409f6fe8a821cd8d6e03a83561328e4238a9c960509d061da936e3139bfd020c05a02a4007016800a285802a0048ac2480921a47580061bd80fa65a815247386da1cc8c4e323400700491d600290e602e8ce67748d5646a8bd200191f5016c00a285802a2b0982603e8152032805a020938e1bb8002702809d020c02a2b0800a6098152032805a2858d1e3588b9603e873635b9c0a81d8cfa0e6810604a80d21bb808200040d32488a824db925a1328faa03480fd04ac39a00298262a08ac2424906a27d891a1bb8ac60008f6e1e48ed682e86c5041ca82428929250389f62498faa03498e603fc8223dd405b12e800a6099c0a01680fe511938e46688ea50a40ff2a0873603a80fe0ad8d86132936d03fca8203a8d6e1cd913e041916a1bb898a264899e0af891a2b18f6e6cc8ed63f991da0d680a20728d8103ad3763619175032c00a03e9826285802a0048ac248091ce70286ee47d80022468fba439809f33e839a020c79204a94ba1b140570ad8d0900ac05600a8082027813255c92d64d28ec24b9409f0a1808300a800a1528ac200a81523119c020028a16015808207d805a0a480fa4b586ee000812a4b98a8277f82aa6cc8d6e3db8faa50a405b01686ee2b0801207d83ae2a0879e1c49fda446405b44f938e4db89fe0ad8736032402b01580822b0801200281f603a8a9a04092a6311934a27e8daa00a805a25c829653a8cda6d58712027872201e93be24985cd027c02a00280822b0801207d80ea4d28daa027934d03aca9a03fa08a30e40872ae874234b92fe1a59d226bd8b8e31c8801020c00a00480ea0218082408906a04d813255c85ea41e8ec242f413702080ea0028ac2021906a1bb800200490220a48a1a24c8f464318d6e03e82aa41e82d27588d1e81d8cfa411a0021e4894a0b6412b0b48d1e71ea07633e87921b182da5a9953e0c740832b0808605480ea0e6819e311875e4cb88f675e9bde020408700280ea2868a9a2b09c7601689720a580863368f4670781024cb92a503aca8203a802a04a900a41a8d861ef90c635d907904acac20548c460028a9a067875e4cb88622128c9675187ce1ee812a2f881361d787ba1f3819e3118c962a688624cb85d66b5853e12283b61e497a104dc07a00d9ec2025890e3ee412b8309bde6b5853d00ac0122b0802a01c40ff3379826339a0a6774813603e828a16440eb0028a9a0048ac2439902200a91ce1bb8fba00080de0678c461d79d461ee8e6a482402b002800e0538029031c39a6309cae1f4938d027c69628689324bf8b8e0169ded00cc922173400b4ce803200289e67e28cbe4d2400b4ce803209e85962a080c6002813255c809d002c0c64ce803209e8a82002809f49f8e266cc809d002c00a00c933a279884609a400b00c85960a98ac2004800a07d83ae4ce827a03a87626068416052919903ac03200281f64ce9c0a04a80e9031d33a00c827a00289e60048a822b0927e1bb8fb638a80024808f720378c463ea9c0247d403300c92d5025c0c6515403302580320158ac204092a653a87124ce800a7da89e64b9932a21982c24c280cb24998e5025c0aa00ccac200c874253a815100cc0320a1407b5098daa50a40330158032002933a2a08ac228c9d622e5a07670281024a994ea1c492424c280d23ea89263dd882249b405700491bd00cd2d6002800e2b0801207d8cb500acac2054400b00a800a4ce89e64d298824b5402b00a800e727906500ac02a002933a00c933a2b0811604092a601581166fe800e4ce87961c483563919c6244682722328d3e7d7405746593ba09c9dfe3909f2a032944100ccac20409ec2015947209c800e2328d3e7ad9c5500ac00e002933a004802a00c9c9e408403300490220048ac204581024a9921643991d677a86920ae870e3879c661e98e2a1d7833e221920100ac00a0048f21002d33a279802a01e82ee002886a32e9f8a1ec400b01e802a002933a2798a822b08032) (ReplayFast.packedGroup 6 0xe9800a001a0be0068402004808275295f21df83960e88046012805a130975a5d9976a34f846e08785a2005806a2f68056009405b006840234d97525df8d3e1719b2e1b38059012c4f2136808a67799e267480371ac80b5004c01200d84f2136804a35199d1004c0121aa84c67e49a0d00dc0365df84c25d6403700d8d46130978d00fc3a600ec00a001a0be00684e200180da3234037351976d009d0b640087aa3ff400b00292de02390be023802601d80b200290861df80f25209021009c00a02e8a964319d5e00f400b7c7800a02f93020099d5600686f207d803a02981b1009c026002dade02e8a0e002402707d803601e801a01f80260249f0d01fc1f602f803601e930200686f20f69d56773403702f836200d81f6075403775280be076885a31a80f207d8a9600680c20268096027807e22c89362ad8cb232980f616a8035026c85a2a5801a75188b602687c26dd9f0d030c85a2a5807a7559bb902fdd5602f81f62168a967528aca26b8d2102fd2de7558a962b28a264d291be4ca930a1fd911902ec0767528a967229a224ce80b209c80ba4bd8f8a4c2932a3b691bd02ec08e02e800642140bb02c9d4a4ce808e42182722a29a223e290226e786f224240b36b78a26446408f752801a2a59c8a02386f22a59ade2899d5e2b59d4a01d933a02c915a03891ed02cd2de2a59d5e049408f0c89b76023402b02c802a13c84e902cc02a63484fe62140ab00b80d5009c4ba009400b00292a5001c0064a9405f12e805d029c4ba29040a312e8a49027c4ba770409b12e9b71025c4ba7b2409312e9231023d22a4a9408712e9561020c4ba2d8407b12e9e5901cc4ba7dc406b12e8d29019c4ba0fb406312e8c49016c05a5de84c25d5405b13c84da6734057015804701184f2130965d015c05a13c84da015405b26e84c25d682f25bd405767482f260e404b5e384da679404759884da5a7404300187c500dc0764da402f00180dd00ad7065c484e65bf402726696ae137400700c8006008c3a6043401740488ca3fd401368a8d466904007001802a0059e2e005802a001804a004401700a80120018016008810e0e594ea1d883d26e4802604e9a0200b4023005802a00180220044017005802b004800600c803601594ea1d09d4a003802a0f48042002806633b804500dc0320049d4a00d4057004805600c404b6568049008d49200883ad015c3a2524404b52480620eb4017004800628c80a5004c00600c801a004810e0e587960059e2e1d8401700c8016004c0320128056004806a44f938a4738d76016938d01ac032015801201c806a485407300c801a419807209b82b61e587122659d1249e933a3918a0e7189ade15c944101cc032012919601ac6ee7dd877d015c04a00c805644f93564e2806a4738396043406b1a4872e629877d015c05600687961e887120e590e6475921609b82ba29c40570069bfa01c87961c483563919c6201e826e015927a15c806901ed1423b0919501cd00a1ef907901ad4427559425012dfd600c404768784b60ca404303b80e6161864e192864601a8ee900bcd167b6919e76c4027009802e34581227b6403700183d202f94920e898f202c9a027b68bda76c40170018d16280400700d8046012904600183a20e5910246a80424a8805a4a792de2f280164a492861909339016d4821df404b01180364119262001801a0e883961e5910246a87120ae83563919c62012929e4b780164a4933a09c9279012dd9277a81464a140070118005005cbca4b7801a0128015011c03600c801a0e8839601687960108712752933a002911a01c9022480817e190804647d8bca485407309c801a74488ca6298e4232e8d3e38a9ed242f9cba510405b00c801a1e5871200d83960e89d4a147404b288996a03e86d9011c272359833d010c11635d4007001929900dc10e00cc0064d0402b2bd83d6055401704b8539004c01a1cf8781002dd563118a961ad8c8e2128c061a2400700491be00d801600180464b98ec24b54007005802a35d803227e8daa4e394461bb800605790c5001c02a0058d762a0803236a944627e8036001800a031850e38a807a3dc9c4900cc01635d800600a8ac2510938a51c86ee1cd80323d194f63898e2a6cc8f720d5898a785403300180164e2802a51080360028a82143839a5099cae27d891a0998aae2b1401700d800600a8ac200380160409c9e4a994ea1c4804227e8daa00c931a4b982c213298e6241892202490b100cc04a5118032431404300d8ac204092a653a87120039c9e005800600a8a822a894424ee90be77f82c22488e5213298e67ee942625f8986236945221987f251c8d5e35b8839005c03600280062b080163e64037001802a2a0804200d8d7601c808227e8ac601692e6380891a3b0937a219936d016c05a4ea4083465938a66493b901cca823db8f726cc8e2a77f814100dc01200d9ec21bb82b63b986a2030404301c80426fe808227e800e00487961c484ca6398906))) (q (q (ReplayFast.packedGroup 3 0x198072003805e028802a0068006005801e1078042011974a130974d011c006005924243e844a01140435979746112924100fcb5200dc02a00680aa100402b05c8005009c00604780262ff80060188b520068029009c7a2009801a0104027003801a001808601b824a013401b02a800682f80220148005004c01204340175d6977e1309799004c03e00181721df9d4a0e9800a001a0be0e583a2006840257c80120208026005808a0129a3e68a9a3a00d96a9012c4c667e9a0668296a211b80b5005c402001801202083da5e697825ea97ae5998d3e11b880e0058bda4154027) (ReplayFast.packedGroup 1 0x14003001803e0008bf6018400300b80061bc801a009800e00d80020e980120018c927cc877e2f580823c283da2d997a9003c03e0018036)) (ReplayFast.packedGroup 0 0x2b8032008803200e80020028031000c02600080060e98031001cb5a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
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
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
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
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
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
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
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
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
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
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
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
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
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
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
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
  have Z2333:=zu 45 0 [44,47,13] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  intro h16 h23 h62 h64 h78 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u17 := (R (R (R (R (zp true [22,61] [16] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126)
  have u81 := (R (R (R (R (zp true [22,61] [16] 1 0 (by decide)) u23 23) u62 62) u87 87) u126 126)
  have u33 := (R (R (R (R (zp true [22,61] [32] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126)
  have u97 := (R (R (R (R (zp true [22,61] [32] 0 1 (by decide)) u23 23) u62 62) u87 87) u126 126)
  have u14 := (R (R (R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u23 23) u62 62) u78 78) u87 87) u126 126)
  have u29 := (R (R (R (R (R (zp true [22,28,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u93 93) u126 126)
  have u13 := (R u45 (R u29 (R u14 (zu 12 0 [13,28,44] (by decide)) 14) 29) 45)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25667 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [7,11,37] [] 0 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R (R Z958 u17 17) u23 23),(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R Z1833 u97 97),(R (zp false [6,29,39] [] 0 0 (by decide)) u104 104),(R Z1833 u97 97),(R Z1833 u97 97)⟩,bk113.2.2.2.1.1⟩,⟨⟨Z178,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z178,Z178⟩,⟨Z1113,(zp false [9,20] [40] 1 0 (by decide)),Z1113,Z1113⟩,⟨Z2050,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z2050,Z2050⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨Z357,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z357,Z357⟩,⟨Z1343,(R (zp false [24,39] [46] 0 0 (by decide)) u104 104),Z1343,Z1343⟩,⟨bk43.2.1.1.2.2.2,(zp false [20,29,30] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 6 4 (by decide))⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [22,35,41] [] 0 0 (by decide)) u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,bk113.1.1.2.2.1,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [7,19,59] [] 0 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z995,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z995,Z995⟩,⟨(R Z1886 u104 104),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u120 (zu 53 1 [55,49,21] (by decide)) 120)⟩,⟨⟨bk1.2.2.1.2.1.1,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨(R Z1145 u88 88),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2174,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z2174,Z2174⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1383,(zp false [33,53] [46] 0 1 (by decide)),Z1383,Z1383⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 14 1 (by decide))⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1605,(zp false [5,17,57] [] 0 0 (by decide)),Z1605,Z1605⟩,bk113.1.2.1.2.2.2,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [7,31,59] [] 0 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1019,(zp false [3,17] [46] 0 1 (by decide)),Z1019,Z1019⟩,⟨Z1955,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z1955,Z1955⟩,(R (R u120 (R (zl 55 1 [54,53,51,63,39] (by decide)) u104 104) 120) u128 128)⟩,⟨⟨Z263,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z263,Z263⟩,⟨(R (R Z1301 u81 81) u93 93),(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,29,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z488,(zp true [19,35,59] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1418,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z1418,Z1418⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(zb 18 5 (by decide))⟩,⟨⟨Z808,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z808,Z808⟩,⟨(R u64 Z1638 64),(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),(R u64 Z1638 64),(R u64 Z1638 64)⟩,bk113.2.1.1.2.1,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [7,59,62] [] 0 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1097,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1097,Z1097⟩,⟨Z1994,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z1994,Z1994⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u62 62)⟩,⟨⟨Z309,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u23 23) u87 87),Z309,Z309⟩,⟨Z1318,(zp false [20,53] [40] 1 0 (by decide)),Z1318,Z1318⟩,⟨bk107.1.2.2.1.1,(zp false [18,29,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 0 1 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u23 23) u87 87),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1439,(zp false [3,29,33] [] 0 0 (by decide)),Z1439,Z1439⟩,(m.sepC 47 (by decide)),(zb 26 4 (by decide))⟩,⟨⟨(R Z904 u17 17),(zp true [31,35,37] [] 0 0 (by decide)),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1770,(zp false [5,30,33] [] 0 0 (by decide)),Z1770,Z1770⟩,(R u120 (zu 51 1 [49,55,35] (by decide)) 120),(zb 57 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [7,14,19] [] 0 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z971,(zp true [35,38,47] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1853,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1853,Z1853⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z185,(R (R (zp true [11,22,26] [] 0 0 (by decide)) u23 23) u87 87),Z185,Z185⟩,⟨Z1127,(zp false [9,51] [46] 0 1 (by decide)),Z1127,Z1127⟩,⟨Z2056,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2056,Z2056⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z365,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z365,Z365⟩,⟨Z1353,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z1353,Z1353⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 9 2 (by decide))⟩,⟨⟨Z609,(R (R (zp true [22,37,38] [] 0 0 (by decide)) u23 23) u87 87),Z609,Z609⟩,⟨Z1572,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z1572,Z1572⟩,bk49.1.2.1.2.2.2,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u23 23) u87 87),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z999,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z999,Z999⟩,⟨Z1890,(zp false [9,24,29] [] 0 0 (by decide)),Z1890,Z1890⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23) u56 56)⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [11,31,41] [] 0 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1215,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1215,Z1215⟩,⟨Z2178,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z2178,Z2178⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [19,25,41] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1403,(zp false [51,54] [46] 0 1 (by decide)),Z1403,Z1403⟩,⟨bk109.1.2.2.2.1,(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 14 5 (by decide))⟩,⟨⟨(R (R Z746 u13 13) u16 16),(zp true [25,26,37] [] 0 0 (by decide)),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,bk113.1.2.2.1.2.2,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨Z88,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z88,Z88⟩,⟨(R (R Z1037 u88 88) u92 92),(zp false [3,29] [46] 0 1 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1965,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z1965,Z1965⟩,(R (R u120 (R (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z277,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z277,Z277⟩,⟨(R (R Z1306 u81 81) u93 93),(zp false [18,30] [46] 0 1 (by decide)),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨bk43.1.2.2.1.1,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨Z500,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨Z1423,(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),Z1423,Z1423⟩,⟨bk109.2.2.1.1.1,(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 20 4 (by decide))⟩,⟨⟨Z812,(zp true [26,31,35] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1654,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z1654,Z1654⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 51 5 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [11,14,31] [] 0 0 (by decide)),Z160,Z160⟩,⟨Z1101,(zp false [5,33] [46] 0 1 (by decide)),Z1101,Z1101⟩,⟨Z2008,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),Z2008,Z2008⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z330,(zp true [14,26,35] [] 0 0 (by decide)),Z330,Z330⟩,⟨Z1322,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z1322,Z1322⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 0 4 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u29 Z1475 29),(zp false [3,29,54] [] 0 0 (by decide)),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (zl 47 1 [46,45,43,63,15] (by decide)) u128 128),(zb 27 5 (by decide))⟩,⟨⟨Z920,(zp true [31,35,59] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1775,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z1775,Z1775⟩,(R u120 (zu 51 1 [55,59,35] (by decide)) 120),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z986 u81 81),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1862,(zp false [9,17,24] [] 0 0 (by decide)),Z1862,Z1862⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨Z189,(zp true [11,25,26] [] 0 0 (by decide)),Z189,Z189⟩,⟨Z1131,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1131,Z1131⟩,⟨Z2064,(zp false [17,18,51] [] 0 0 (by decide)),Z2064,Z2064⟩,bk107.2.2.2.1.1⟩,⟨⟨(R Z374 u16 16),(zp true [19,21,59] [] 0 0 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1357 u92 92),(zp false [29,51] [40] 1 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 11 2 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (R (zp true [22,38,47] [] 0 0 (by decide)) u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1578,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1578,Z1578⟩,bk49.1.2.2.2.1,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u23 23) u87 87),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1003,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1003,Z1003⟩,⟨bk109.1.1.2.1.2,(R (R (zp false [9,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120)⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [11,35,47] [] 0 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R (R Z1224 u23 23) u56 56),(zp false [17,29] [46] 0 1 (by decide)),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2200,(zp false [17,24,57] [] 0 0 (by decide)),Z2200,Z2200⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z455,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z455,Z455⟩,⟨(R Z1409 u92 92),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.2.1.1,(zp false [24,29,30] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 17 3 (by decide))⟩,⟨⟨Z752,(zp true [25,31,41] [] 0 0 (by decide)),Z752,Z752⟩,⟨(R (R Z1624 u87 87) u93 93),(zp false [5,20,30] [] 0 0 (by decide)),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,(m.sepC 50 (by decide)),(zb 44 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R (R Z1065 u17 17) u23 23),(R (zp false [3,39] [46] 0 0 (by decide)) u104 104),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1986,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z1986,Z1986⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R Z294 u78 78),(zp true [14,19,31] [] 0 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1310,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1310,Z1310⟩,⟨(R u43 Z2225 43),(zp false [18,24,29] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1429,(zp false [3,20,29] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [29,33,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 23 3 (by decide))⟩,⟨⟨Z822,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z822,Z822⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,(R (zl 51 0 [50,55,59,35,19] (by decide)) u56 56),(zb 53 3 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [11,14,59] [] 0 0 (by decide)),Z164,Z164⟩,⟨Z1105,(zp false [6,17] [46] 0 1 (by decide)),Z1105,Z1105⟩,⟨Z2021,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),Z2021,Z2021⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨Z348,(zp true [14,31,37] [] 0 0 (by decide)),Z348,Z348⟩,⟨Z1326,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z1326,Z1326⟩,⟨Z2242,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z2242,Z2242⟩,(zb 3 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [22,26,41] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1519,(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),Z1519,Z1519⟩,bk49.1.1.1.2.1,(zb 28 4 (by decide))⟩,⟨⟨Z927,(zp true [31,37,59] [] 0 0 (by decide)),Z927,Z927⟩,⟨(R Z1781 u97 97),(zp false [6,18,29] [] 0 0 (by decide)),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(zl 51 1 [50,49,59,35,19] (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [7,19,31] [] 0 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z991,(zp true [37,38,59] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1879,(zp false [9,17,57] [] 0 0 (by decide)),Z1879,Z1879⟩,(R u120 (zu 53 1 [52,55,37] (by decide)) 120)⟩,⟨⟨Z193,(zp true [11,25,38] [] 0 0 (by decide)),Z193,Z193⟩,⟨Z1141,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),Z1141,Z1141⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z384,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u23 23) u87 87),Z384,Z384⟩,⟨Z1362,(R (zp false [30,39] [46] 0 1 (by decide)) u104 104),Z1362,Z1362⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 13 3 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (zp true [22,41,47] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u29 Z1585 29),(zp false [5,17,29] [] 0 0 (by decide)),(R u29 Z1585 29),(R u29 Z1585 29)⟩,bk49.1.2.2.2.2.1,(zb 39 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [7,26,35] [] 0 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1007,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1007,Z1007⟩,⟨Z1943,(zp false [9,29,57] [] 0 0 (by decide)),Z1943,Z1943⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z244,(zp true [11,37,59] [] 0 0 (by decide)),Z244,Z244⟩,⟨Z1254,(zp false [17,53] [46] 0 1 (by decide)),Z1254,Z1254⟩,⟨Z2204,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2204,Z2204⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u14 Z472 14),(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1414,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),Z1414,Z1414⟩,⟨bk109.2.1.2.1.1,(zp false [24,29,57] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 18 1 (by decide))⟩,⟨⟨Z772,(zp true [25,37,59] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1630,(zp false [5,20,53] [] 0 0 (by decide)),Z1630,Z1630⟩,bk113.2.1.2.1.2.2,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R (R Z1093 u81 81) u93 93),(zp false [5,9] [46] 0 1 (by decide)),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R Z1990 u104 104),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R Z298 u78 78),(R (R (zp true [14,22,25] [] 0 0 (by decide)) u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1314,(zp false [20,33] [40] 1 0 (by decide)),Z1314,Z1314⟩,⟨bk107.2.1.1.1.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨Z512,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z512,Z512⟩,⟨Z1433,(zp false [3,24,29] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [29,39,54] [] 0 0 (by decide)) u104 104),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 25 1 (by decide))⟩,⟨⟨(R Z826 u78 78),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1755 u33 33),(zp false [5,29,51] [] 0 0 (by decide)),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u120 (zu 51 1 [50,55,19] (by decide)) 120),(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [11,19,26] [] 0 0 (by decide)),Z172,Z172⟩,⟨Z1109,(zp false [6,29] [40] 1 0 (by decide)),Z1109,Z1109⟩,⟨(R Z2044 u104 104),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨(R Z352 u87 87),(zp true [14,35,59] [] 0 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1339,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z1339,Z1339⟩,⟨bk43.2.1.2.1.1,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 5 1 (by decide))⟩,⟨⟨Z579,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u23 23) u87 87),Z579,Z579⟩,⟨(R u29 (R u14 Z1527 14) 29),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u29 (R u14 Z1527 14) 29),(R u29 (R u14 Z1527 14) 29)⟩,bk113.1.1.1.2.1,(zb 31 1 (by decide))⟩,⟨⟨(R Z933 u81 81),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk49.2.2.1.2.1,(zb 62 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zp true [7,11,59] [] 0 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R (R Z959 u17 17) u23 23),(zp true [31,59,62] [] 0 0 (by decide)),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1837,(zp false [6,29,51] [] 0 0 (by decide)),Z1837,Z1837⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z179,(zp true [11,21,25] [] 0 0 (by decide)),Z179,Z179⟩,⟨Z1114,(zp false [9,20] [46] 0 1 (by decide)),Z1114,Z1114⟩,⟨Z2051,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z2051,Z2051⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z359,(zp true [14,38,59] [] 0 0 (by decide)),Z359,Z359⟩,⟨Z1350,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1350,Z1350⟩,⟨bk43.2.1.1.2.2.1,(zp false [20,29,33] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 7 0 (by decide))⟩,⟨⟨(R Z591 u16 16),(R (R (zp true [22,35,59] [] 0 0 (by decide)) u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,bk113.1.2.1.1.1,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z996,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z996,Z996⟩,⟨Z1887,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1887,Z1887⟩,(R u120 (zu 53 1 [55,37,21] (by decide)) 120)⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,31,35] [] 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1147 u88 88),(zp false [17,18] [46] 0 1 (by decide)),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2175,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z2175,Z2175⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (zp true [19,22,62] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1397,(R (zp false [39,51] [46] 0 1 (by decide)) u104 104),Z1397,Z1397⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(zb 14 2 (by decide))⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u23 23) u87 87),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1608,(zp false [5,18,20] [] 0 0 (by decide)),Z1608,Z1608⟩,bk113.1.2.1.2.2.1,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1025,(zp false [3,20] [40] 1 0 (by decide)),Z1025,Z1025⟩,⟨Z1956,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z1956,Z1956⟩,(R (R u120 (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨(R u14 Z267 14),(zp true [11,41,59] [] 0 0 (by decide)),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨bk43.2.1.1.1.1,(zp false [17,29,54] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zu 62 1 [60,58,54] (by decide))⟩,⟨⟨Z489,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z489,Z489⟩,⟨Z1419,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1419,Z1419⟩,⟨bk45.2.1.2.2.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨Z809,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z809,Z809⟩,⟨(R u64 Z1640 64),(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),(R u64 Z1640 64),(R u64 Z1640 64)⟩,bk113.2.1.1.1.2.2,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z141,Z141⟩,⟨Z1098,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1098,Z1098⟩,⟨(R Z1995 u104 104),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨(R Z321 u23 23),(zp true [14,25,26] [] 0 0 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1319,(zp false [20,54] [40] 1 0 (by decide)),Z1319,Z1319⟩,⟨bk107.2.1.1.1.2.2,(zp false [18,29,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(m.conC 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u29 Z1467 29),(R (zp false [3,29,39] [] 0 0 (by decide)) u104 104),(R u29 Z1467 29),(R u29 Z1467 29)⟩,(R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16),(zb 27 0 (by decide))⟩,⟨⟨(R Z905 u17 17),(zp true [31,35,38] [] 0 0 (by decide)),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1771,(zp false [5,30,53] [] 0 0 (by decide)),Z1771,Z1771⟩,(R u120 (zu 51 1 [49,55,19] (by decide)) 120),(zb 57 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u23 23) u87 87),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R (R Z983 u81 81) u87 87),(zp true [35,38,59] [] 0 0 (by decide)),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1856,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z1856,Z1856⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z186,(R (R (zp true [11,22,37] [] 0 0 (by decide)) u23 23) u87 87),Z186,Z186⟩,⟨Z1128,(zp false [9,53] [46] 0 1 (by decide)),Z1128,Z1128⟩,⟨Z2058,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2058,Z2058⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z366,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z366,Z366⟩,⟨(R Z1354 u92 92),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.2.2.1.1,(zp false [20,29,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 9 3 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [22,37,59] [] 0 0 (by decide)) u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u29 Z1573 29),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u29 Z1573 29),(R u29 Z1573 29)⟩,bk49.1.2.2.1.1,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (zp true [7,22,35] [] 0 0 (by decide)) u23 23) u87 87),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1000,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1000,Z1000⟩,⟨bk45.1.1.2.2.1,(R (zp false [9,24,39] [] 0 0 (by decide)) u104 104),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R (R (zl 54 0 [55,52,62,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [11,31,59] [] 0 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1218,(zp false [17,24] [46] 0 1 (by decide)),Z1218,Z1218⟩,⟨Z2193,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z2193,Z2193⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [19,25,59] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1404,(zp false [53,57] [46] 0 1 (by decide)),Z1404,Z1404⟩,⟨bk109.2.1.1.1.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 17 0 (by decide))⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1621 u93 93),(zp false [5,20,24] [] 0 0 (by decide)),(R Z1621 u93 93),(R Z1621 u93 93)⟩,bk113.2.1.1.1.1,(zb 42 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,35,62] [] 0 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1038 u88 88),(zp false [3,30] [46] 0 1 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1967,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z1967,Z1967⟩,(R (R u120 (R (R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z283,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z283,Z283⟩,⟨Z1307,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1307,Z1307⟩,⟨bk43.2.1.1.1.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨Z501,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z501,Z501⟩,⟨Z1424,(zp false [3,18,29] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk109.2.1.2.2.2.2,(zp false [29,30,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 23 0 (by decide))⟩,⟨⟨Z813,(zp true [26,31,37] [] 0 0 (by decide)),Z813,Z813⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,(m.sepC 51 (by decide)),(zb 53 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [11,14,35] [] 0 0 (by decide)),Z161,Z161⟩,⟨Z1102,(zp false [5,51] [46] 0 1 (by decide)),Z1102,Z1102⟩,⟨Z2017,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),Z2017,Z2017⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z335,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z335,Z335⟩,⟨Z1323,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z1323,Z1323⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u29 Z1477 29),(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R (zl 47 1 [46,45,39,63,15] (by decide)) u104 104) u128 128),(zb 28 0 (by decide))⟩,⟨⟨Z922,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z922,Z922⟩,⟨(R Z1778 u97 97),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u120 (zu 51 1 [55,59,19] (by decide)) 120),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u23 23) u87 87),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R (R Z988 u81 81) u87 87),(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1863,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z1863,Z1863⟩,(R (R (zl 53 0 [52,55,61,37,21] (by decide)) u56 56) u62 62)⟩,⟨⟨Z190,(zp true [11,25,31] [] 0 0 (by decide)),Z190,Z190⟩,⟨Z1138,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1138,Z1138⟩,⟨Z2067,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z2067,Z2067⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1358,(zp false [29,51] [46] 0 1 (by decide)),Z1358,Z1358⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 13 0 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [22,38,59] [] 0 0 (by decide)) u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1579,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z1579,Z1579⟩,bk49.1.2.2.1.2.2,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1004,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1004,Z1004⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120)⟩,⟨⟨bk65.2.2.2.1.1,(zp true [11,35,59] [] 0 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R (R Z1225 u23 23) u56 56),(zp false [17,30] [46] 0 1 (by decide)),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2201,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2201,Z2201⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z459,(zp true [19,31,35] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R Z1410 u92 92),(zp false [3,5,29] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [24,29,39] [] 0 0 (by decide)) u104 104),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 17 4 (by decide))⟩,⟨⟨Z756,(zp true [25,31,47] [] 0 0 (by decide)),Z756,Z756⟩,⟨Z1625,(zp false [5,20,33] [] 0 0 (by decide)),Z1625,Z1625⟩,bk49.2.1.2.1.2.1,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [7,37,62] [] 0 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(zp false [3,51] [46] 0 1 (by decide)),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨Z1987,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z1987,Z1987⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R Z295 u78 78),(zp true [14,19,35] [] 0 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1311,(zp false [20,29] [40] 1 0 (by decide)),Z1311,Z1311⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [18,24,39] [] 0 0 (by decide)) u104 104),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1430,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),Z1430,Z1430⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [29,33,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 23 4 (by decide))⟩,⟨⟨Z823,(zp true [26,35,62] [] 0 0 (by decide)),Z823,Z823⟩,⟨Z1731,(zp false [5,29,30] [] 0 0 (by decide)),Z1731,Z1731⟩,(R (zl 51 0 [49,55,59,35,19] (by decide)) u56 56),(zb 53 5 (by decide))⟩⟩,⟨⟨⟨Z165,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z165,Z165⟩,⟨Z1106,(zp false [6,20] [40] 1 0 (by decide)),Z1106,Z1106⟩,⟨Z2038,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),Z2038,Z2038⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨(R Z349 u87 87),(zp true [14,31,41] [] 0 0 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1327,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z1327,Z1327⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 3 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u29 Z1520 29),(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),(R u29 Z1520 29),(R u29 Z1520 29)⟩,bk49.1.1.2.1.2.1,(zb 28 5 (by decide))⟩,⟨⟨(R Z930 u81 81),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1782 u97 97),(zp false [6,20,29] [] 0 0 (by decide)),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(m.sepC 52 (by decide)),(zb 62 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(zp true [7,19,35] [] 0 0 (by decide)),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z992,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z992,Z992⟩,⟨Z1883,(zp false [9,18,29] [] 0 0 (by decide)),Z1883,Z1883⟩,(R u120 (zu 53 1 [52,55,21] (by decide)) 120)⟩,⟨⟨Z194,(zp true [11,25,41] [] 0 0 (by decide)),Z194,Z194⟩,⟨(R Z1142 u88 88),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,20,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z390,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u23 23) u87 87),Z390,Z390⟩,⟨Z1365,(zp false [30,51] [46] 0 1 (by decide)),Z1365,Z1365⟩,⟨bk45.1.2.2.2.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 13 4 (by decide))⟩,⟨⟨(R u14 Z688 14),(R (R (zp true [22,41,59] [] 0 0 (by decide)) u23 23) u87 87),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 Z1588 29),(zp false [5,17,30] [] 0 0 (by decide)),(R u29 Z1588 29),(R u29 Z1588 29)⟩,bk49.1.2.1.1.2.2,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [7,26,59] [] 0 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1008,(zp false [3,5] [46] 0 1 (by decide)),Z1008,Z1008⟩,⟨Z1944,(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),Z1944,Z1944⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z247,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z247,Z247⟩,⟨(R u29 Z1255 29),(zp false [17,54] [46] 0 1 (by decide)),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,(zp false [17,29,33] [] 0 0 (by decide)),Z2205,Z2205⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z475,(zp true [19,35,37] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1415,(zp false [3,9,29] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨(R u109 Z2328 109),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 18 2 (by decide))⟩,⟨⟨Z773,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z773,Z773⟩,⟨(R u64 Z1632 64),(zp false [5,20,57] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,bk113.2.1.2.2.1,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨(R Z1991 u104 104),(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z299 u78 78),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1315,(zp false [20,33] [46] 0 1 (by decide)),Z1315,Z1315⟩,⟨bk107.1.2.2.2.1.1,(zp false [18,29,33] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨bk43.1.1.1.1.1,(zp true [21,37,59] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1434,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),Z1434,Z1434⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [29,51,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 25 4 (by decide))⟩,⟨⟨(R Z827 u78 78),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1756 u33 33),(zp false [5,29,53] [] 0 0 (by decide)),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(zu 51 1 [50,59,35] (by decide)),(zb 54 5 (by decide))⟩⟩,⟨⟨⟨Z173,(zp true [11,19,31] [] 0 0 (by decide)),Z173,Z173⟩,⟨Z1110,(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),Z1110,Z1110⟩,⟨(R Z2046 u104 104),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨Z353,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z353,Z353⟩,⟨Z1340,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),Z1340,Z1340⟩,⟨bk43.2.1.2.2.2.1,(zp false [20,24,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨(R Z586 u16 16),(R (R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u14 Z1531 14),(zp false [5,9,20] [] 0 0 (by decide)),(R u14 Z1531 14),(R u14 Z1531 14)⟩,bk113.1.1.1.2.2.1,(m.conC 11 (by decide))⟩,⟨⟨(R Z934 u81 81),(zp true [31,41,59] [] 0 0 (by decide)),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨bk107.1.1.2.2.1.1,(zp false [6,24,29] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,bk113.2.2.1.2.1,(zp true [7,11,19] [] 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R Z960 u17 17),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1849,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z1849,Z1849⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z180,(zp true [11,21,26] [] 0 0 (by decide)),Z180,Z180⟩,⟨Z1115,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z1115,Z1115⟩,⟨Z2053,(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),Z2053,Z2053⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z360,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z360,Z360⟩,⟨Z1351,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z1351,Z1351⟩,⟨bk43.2.2.1.1.1,(R (zp false [20,29,39] [] 0 0 (by decide)) u104 104),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 7 3 (by decide))⟩,⟨⟨Z596,(R (R (R (R (zp true [22,35,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),Z596,Z596⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,(R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113),(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [7,19,62] [] 0 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z997,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z997,Z997⟩,⟨(R Z1888 u104 104),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨bk1.2.2.1.1.1,(zp true [11,31,37] [] 0 0 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1212,(zp false [17,20] [40] 1 0 (by decide)),Z1212,Z1212⟩,⟨Z2176,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2176,Z2176⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R (R Z405 u88 88) u104 104),(zp true [19,25,35] [] 0 0 (by decide)),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1398,(R (zp false [39,54] [46] 0 1 (by decide)) u104 104),Z1398,Z1398⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 14 3 (by decide))⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1617,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z1617,Z1617⟩,bk113.1.2.2.2.2.1,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [7,35,37] [] 0 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1031,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1031,Z1031⟩,⟨Z1959,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z1959,Z1959⟩,(R u120 (R (R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88) u104 104) 120)⟩,⟨⟨Z270,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z270,Z270⟩,⟨(R Z1304 u81 81),(zp false [18,29] [40] 1 0 (by decide)),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,29,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨Z495,(zp true [19,35,62] [] 0 0 (by decide)),Z495,Z495⟩,⟨Z1420,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z1420,Z1420⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(zb 20 1 (by decide))⟩,⟨⟨Z810,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z810,Z810⟩,⟨(R u64 Z1643 64),(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),(R u64 Z1643 64),(R u64 Z1643 64)⟩,bk113.2.1.1.2.2.2,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨Z158,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u23 23) u87 87),Z158,Z158⟩,⟨Z1099,(zp false [5,29] [40] 1 0 (by decide)),Z1099,Z1099⟩,⟨Z2000,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),Z2000,Z2000⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨(R Z323 u23 23),(zp true [14,25,59] [] 0 0 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1320,(zp false [20,57] [40] 1 0 (by decide)),Z1320,Z1320⟩,⟨bk107.2.1.1.2.1.1,(zp false [18,29,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(m.conC 2 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u29 Z1468 29),(zp false [3,29,51] [] 0 0 (by decide)),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (zl 47 1 [46,45,43,39,63] (by decide)) u104 104) u128 128),(zb 27 2 (by decide))⟩,⟨⟨(R Z906 u17 17),(zp true [31,35,41] [] 0 0 (by decide)),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1772,(zp false [5,53,57] [] 0 0 (by decide)),Z1772,Z1772⟩,(zu 51 1 [49,59,35] (by decide)),(zb 57 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(zp true [7,14,25] [] 0 0 (by decide)),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z984 u81 81) u87 87),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1858,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z1858,Z1858⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z187,(R (R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),Z187,Z187⟩,⟨Z1129,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1129,Z1129⟩,⟨Z2060,(zp false [17,18,29] [] 0 0 (by decide)),Z2060,Z2060⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z369,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z369,Z369⟩,⟨(R Z1355 u92 92),(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.2.1.1,(zp false [20,29,57] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u29 Z1575 29),(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R u29 Z1575 29),(R u29 Z1575 29)⟩,bk49.1.2.1.2.2.1,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u23 23) u87 87),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1001,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1001,Z1001⟩,⟨bk109.1.1.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R (R (zl 54 0 [55,50,62,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1222 u23 23),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2198,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2198,Z2198⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1407 u92 92),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [24,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 17 1 (by decide))⟩,⟨⟨(R (R Z748 u13 13) u16 16),(zp true [25,31,35] [] 0 0 (by decide)),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,bk113.1.2.2.2.2.2,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [7,37,47] [] 0 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp false [3,39] [40] 0 0 (by decide)) u104 104),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1975,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z1975,Z1975⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z285,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z285,Z285⟩,⟨Z1308,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z1308,Z1308⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp false [18,23,39] [] 0 0 (by decide)) u88 88) u104 104),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨Z505,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z505,Z505⟩,⟨Z1425,(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),Z1425,Z1425⟩,⟨bk109.2.1.2.2.1,(R (zp false [29,33,39] [] 0 0 (by decide)) u104 104),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z820,(zp true [26,31,41] [] 0 0 (by decide)),Z820,Z820⟩,⟨(R (R Z1675 u88 88) u128 128),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u56 56),(zb 53 1 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [11,14,37] [] 0 0 (by decide)),Z162,Z162⟩,⟨Z1103,(zp false [5,57] [46] 0 1 (by decide)),Z1103,Z1103⟩,⟨Z2018,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),Z2018,Z2018⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z341,(zp true [14,26,62] [] 0 0 (by decide)),Z341,Z341⟩,⟨Z1324,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z1324,Z1324⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(m.conC 6 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [22,26,35] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u29 (R Z1489 u13 13) 29),(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),(R u29 (R Z1489 u13 13) 29),(R u29 (R Z1489 u13 13) 29)⟩,(R (R (zl 47 1 [46,43,39,63,15] (by decide)) u104 104) u128 128),(zb 28 1 (by decide))⟩,⟨⟨Z923,(zp true [31,37,38] [] 0 0 (by decide)),Z923,Z923⟩,⟨(R Z1779 u97 97),(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u120 (zu 51 1 [55,35,19] (by decide)) 120),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [7,19,25] [] 0 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z989,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z989,Z989⟩,⟨Z1867,(zp false [9,17,29] [] 0 0 (by decide)),Z1867,Z1867⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u62 62)⟩,⟨⟨Z191,(zp true [11,25,35] [] 0 0 (by decide)),Z191,Z191⟩,⟨Z1139,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),Z1139,Z1139⟩,⟨(R Z2072 u56 56),(zp false [17,20,29] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z380,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u23 23) u87 87),Z380,Z380⟩,⟨(R Z1359 u92 92),(zp false [29,53] [40] 1 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 13 1 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (R (zp true [22,38,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1582,(zp false [5,17,20] [] 0 0 (by decide)),Z1582,Z1582⟩,bk49.1.2.2.1.2.1,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1005,(zp true [47,59,62] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u120 (zu 54 1 [55,50,38] (by decide)) 120)⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R Z1226 u23 23) u56 56),(R (zp false [17,39] [46] 0 1 (by decide)) u104 104),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2202,(R (R (zp false [17,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z2202,Z2202⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u14 Z466 14),(zp true [19,31,41] [] 0 0 (by decide)),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1411 u92 92),(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.1.2.1,(zp false [24,29,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 17 5 (by decide))⟩,⟨⟨Z758,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z758,Z758⟩,⟨Z1626,(R (zp false [5,20,39] [] 0 0 (by decide)) u104 104),Z1626,Z1626⟩,bk49.2.1.1.2.2.2,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [7,38,47] [] 0 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(zp false [3,53] [46] 0 1 (by decide)),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z1988,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z1988,Z1988⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z296,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z296,Z296⟩,⟨Z1312,(zp false [20,29] [46] 0 1 (by decide)),Z1312,Z1312⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨(R Z510 u78 78),(zp true [21,25,37] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1431,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z1431,Z1431⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [29,39,51] [] 0 0 (by decide)) u104 104),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 24 0 (by decide))⟩,⟨⟨(R Z824 u78 78),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1742,(zp false [5,29,33] [] 0 0 (by decide)),Z1742,Z1742⟩,(R u120 (zu 51 1 [50,55,59] (by decide)) 120),(zb 54 0 (by decide))⟩⟩,⟨⟨⟨Z166,(zp true [11,14,62] [] 0 0 (by decide)),Z166,Z166⟩,⟨Z1107,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z1107,Z1107⟩,⟨Z2041,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z2041,Z2041⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R Z350 u87 87),(zp true [14,31,59] [] 0 0 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1330,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z1330,Z1330⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨Z559,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u23 23) u87 87),Z559,Z559⟩,⟨(R u29 (R u14 Z1522 14) 29),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u29 (R u14 Z1522 14) 29),(R u29 (R u14 Z1522 14) 29)⟩,bk49.1.1.2.1.2.2,(m.conC 5 (by decide))⟩,⟨⟨(R Z931 u81 81),(zp true [31,38,47] [] 0 0 (by decide)),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1784,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1784,Z1784⟩,bk49.2.2.1.1.2.2,(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zp true [7,19,37] [] 0 0 (by decide)),Z35,Z35⟩,⟨Z993,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z993,Z993⟩,⟨(R Z1884 u104 104),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,25,59] [] 0 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1143 u88 88),(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨(R Z400 u88 88),(R (R (zp true [19,22,41] [] 0 0 (by decide)) u23 23) u87 87),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1368,(zp false [30,53] [46] 0 1 (by decide)),Z1368,Z1368⟩,⟨bk45.2.1.1.1.1,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 13 5 (by decide))⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1591,(zp false [5,17,51] [] 0 0 (by decide)),Z1591,Z1591⟩,bk113.1.2.2.1.1,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1009,(zp false [3,6] [46] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1947,(zp false [9,33,57] [] 0 0 (by decide)),Z1947,Z1947⟩,(R (zl 54 1 [52,50,62,38,22] (by decide)) u87 87)⟩,⟨⟨(R u14 Z261 14),(zp true [11,37,62] [] 0 0 (by decide)),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1278 u17 17),(zp false [17,57] [46] 0 1 (by decide)),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2206,(R (zp false [17,29,39] [] 0 0 (by decide)) u104 104),Z2206,Z2206⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u14 Z478 14),(zp true [19,35,38] [] 0 0 (by decide)),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1416,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),Z1416,Z1416⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 18 3 (by decide))⟩,⟨⟨Z775,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z775,Z775⟩,⟨(R u64 Z1634 64),(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),(R u64 Z1634 64),(R u64 Z1634 64)⟩,bk113.2.1.2.1.2.1,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1095,(zp false [5,17] [46] 0 1 (by decide)),Z1095,Z1095⟩,⟨(R Z1992 u104 104),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z300,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z300,Z300⟩,⟨Z1316,(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),Z1316,Z1316⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u104 104),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 0 0 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u23 23) u87 87),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1435,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z1435,Z1435⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [29,53,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 26 0 (by decide))⟩,⟨⟨(R Z829 u78 78),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1768,(zp false [5,29,54] [] 0 0 (by decide)),Z1768,Z1768⟩,(zu 51 1 [50,59,19] (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [11,19,37] [] 0 0 (by decide)),Z176,Z176⟩,⟨Z1111,(zp false [6,51] [46] 0 1 (by decide)),Z1111,Z1111⟩,⟨(R Z2047 u104 104),(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨Z354,(zp true [14,35,62] [] 0 0 (by decide)),Z354,Z354⟩,⟨Z1341,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z1341,Z1341⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 5 4 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u14 Z1533 14),(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),(R u14 Z1533 14),(R u14 Z1533 14)⟩,bk113.1.1.1.2.2.2,(zb 33 0 (by decide))⟩,⟨⟨Z936,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z936,Z936⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,bk113.2.2.1.1.2.1,(zp true [7,11,31] [] 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [7,11,62] [] 0 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R (R Z962 u17 17) u23 23),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨Z1850,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z1850,Z1850⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z184,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u23 23) u87 87),Z184,Z184⟩,⟨Z1126,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z1126,Z1126⟩,⟨Z2054,(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u104 104),Z2054,Z2054⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z363,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z363,Z363⟩,⟨Z1352,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z1352,Z1352⟩,⟨bk107.2.1.2.1.2.2,(zp false [20,29,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 9 0 (by decide))⟩,⟨⟨Z602,(R (R (zp true [22,35,62] [] 0 0 (by decide)) u23 23) u87 87),Z602,Z602⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,(m.sepC 49 (by decide)),(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u23 23) u87 87),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z998,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z998,Z998⟩,⟨(R Z1889 u104 104),(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(m.sepC 54 (by decide))⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [11,31,38] [] 0 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1213,(zp false [17,20] [46] 0 1 (by decide)),Z1213,Z1213⟩,⟨Z2177,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z2177,Z2177⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨Z406,(zp true [19,25,38] [] 0 0 (by decide)),Z406,Z406⟩,⟨Z1399,(zp false [51,53] [46] 0 1 (by decide)),Z1399,Z1399⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 14 4 (by decide))⟩,⟨⟨Z724,(R (R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),Z724,Z724⟩,⟨(R (R Z1619 u87 87) u93 93),(zp false [5,18,29] [] 0 0 (by decide)),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,bk113.1.2.2.2.1,(zb 42 1 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [7,35,59] [] 0 0 (by decide)),Z87,Z87⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1962,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z1962,Z1962⟩,(R (R u120 (R (R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z276,(zp true [11,47,59] [] 0 0 (by decide)),Z276,Z276⟩,⟨(R (R Z1305 u81 81) u93 93),(zp false [18,29] [46] 0 1 (by decide)),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨bk43.1.2.2.1.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z499,(zp true [19,37,59] [] 0 0 (by decide)),Z499,Z499⟩,⟨Z1421,(zp false [3,17,29] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(zb 20 2 (by decide))⟩,⟨⟨Z811,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z811,Z811⟩,⟨(R Z1646 u16 16),(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),(R Z1646 u16 16),(R Z1646 u16 16)⟩,bk113.2.1.1.1.2.1,(zb 51 3 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [11,14,25] [] 0 0 (by decide)),Z159,Z159⟩,⟨Z1100,(zp false [5,29] [46] 0 1 (by decide)),Z1100,Z1100⟩,⟨Z2006,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),Z2006,Z2006⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨Z328,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z328,Z328⟩,⟨Z1321,(zp false [20,57] [46] 0 1 (by decide)),Z1321,Z1321⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u29 Z1471 29),(zp false [3,29,53] [] 0 0 (by decide)),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (zl 47 1 [46,45,43,39,15] (by decide)) u104 104),(zb 27 3 (by decide))⟩,⟨⟨(R Z907 u17 17),(zp true [31,35,47] [] 0 0 (by decide)),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1774,(zp false [6,9,29] [] 0 0 (by decide)),Z1774,Z1774⟩,(zu 51 1 [49,59,19] (by decide)),(zb 57 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [7,14,59] [] 0 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R Z985 u81 81) u87 87),(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1859,(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z1859,Z1859⟩,(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56) u62 62)⟩,⟨⟨Z188,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u23 23) u87 87),Z188,Z188⟩,⟨Z1130,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1130,Z1130⟩,⟨Z2062,(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),Z2062,Z2062⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z372,(zp true [19,21,41] [] 0 0 (by decide)),Z372,Z372⟩,⟨(R Z1356 u92 92),(zp false [29,30] [46] 0 1 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 11 1 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [22,38,41] [] 0 0 (by decide)) u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u29 Z1576 29),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u29 Z1576 29),(R u29 Z1576 29)⟩,bk49.1.2.1.2.1,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u23 23) u87 87),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1002,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1002,Z1002⟩,⟨bk109.1.1.2.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120)⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [11,35,41] [] 0 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R Z1223 u23 23) u56 56),(zp false [17,29] [40] 1 0 (by decide)),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2199,(zp false [17,24,29] [] 0 0 (by decide)),Z2199,Z2199⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [19,26,35] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1408 u92 92),(zp false [3,5,20] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 17 2 (by decide))⟩,⟨⟨(R Z749 u16 16),(zp true [25,31,37] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1623 u87 87),(zp false [5,20,29] [] 0 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,bk113.1.2.1.2.1,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [7,37,59] [] 0 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1979,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z1979,Z1979⟩,bk49.2.2.2.1.1⟩,⟨⟨Z289,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u23 23) u87 87),Z289,Z289⟩,⟨Z1309,(zp false [20,24] [40] 1 0 (by decide)),Z1309,Z1309⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1427,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z1427,Z1427⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [29,33,51] [] 0 0 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(zb 23 2 (by decide))⟩,⟨⟨Z821,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z821,Z821⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u56 56),(zb 53 2 (by decide))⟩⟩,⟨⟨⟨Z163,(zp true [11,14,38] [] 0 0 (by decide)),Z163,Z163⟩,⟨Z1104,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1104,Z1104⟩,⟨Z2020,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Z2020,Z2020⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R Z347 u87 87),(zp true [14,31,35] [] 0 0 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1325,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z1325,Z1325⟩,⟨(R u107 Z2241 107),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 3 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [22,26,38] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u29 (R Z1490 u13 13) 29),(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),(R u29 (R Z1490 u13 13) 29),(R u29 (R Z1490 u13 13) 29)⟩,bk49.1.1.1.1.2.2,(zb 28 2 (by decide))⟩,⟨⟨Z926,(zp true [31,37,47] [] 0 0 (by decide)),Z926,Z926⟩,⟨(R Z1780 u97 97),(zp false [6,17,29] [] 0 0 (by decide)),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(zu 51 1 [59,35,19] (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [7,19,26] [] 0 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z990,(zp true [37,38,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1873,(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),Z1873,Z1873⟩,(R (R (zl 53 0 [55,49,61,37,21] (by decide)) u56 56) u62 62)⟩,⟨⟨Z192,(zp true [11,25,37] [] 0 0 (by decide)),Z192,Z192⟩,⟨Z1140,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z1140,Z1140⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,20,30] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z381,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u23 23) u87 87),Z381,Z381⟩,⟨Z1360,(zp false [29,53] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.1.2.2.1,(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92) u104 104),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 13 2 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u23 23) u87 87),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u29 Z1584 29),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R u29 Z1584 29),(R u29 Z1584 29)⟩,bk49.1.2.2.2.2.2,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [7,26,31] [] 0 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1006,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1006,Z1006⟩,⟨(R Z1939 u97 97),(zp false [9,29,54] [] 0 0 (by decide)),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120)⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,35,62] [] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1227 u56 56),(zp false [17,51] [46] 0 1 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2203,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2203,Z2203⟩,(R u45 (R u29 (zu 60 0 [62,44,28] (by decide)) 29) 45)⟩,⟨⟨(R u14 Z471 14),(zp true [19,31,47] [] 0 0 (by decide)),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1412,(zp false [3,6,29] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk109.1.2.1.1.2,(zp false [24,29,54] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 18 0 (by decide))⟩,⟨⟨Z764,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z764,Z764⟩,⟨Z1627,(zp false [5,20,51] [] 0 0 (by decide)),Z1627,Z1627⟩,bk49.2.1.1.1.2.1,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [7,38,59] [] 0 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R Z1091 u81 81) u87 87),(zp false [3,54] [46] 0 1 (by decide)),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1989,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z1989,Z1989⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R Z297 u78 78),(zp true [14,19,62] [] 0 0 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1313,(zp false [20,30] [40] 1 0 (by decide)),Z1313,Z1313⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [18,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨(R Z511 u78 78),(zp true [21,25,41] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1432,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z1432,Z1432⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [29,39,53] [] 0 0 (by decide)) u104 104),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 24 2 (by decide))⟩,⟨⟨(R Z825 u78 78),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1754 u33 33),(R (zp false [5,29,39] [] 0 0 (by decide)) u104 104),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u120 (zu 51 1 [50,55,35] (by decide)) 120),(zb 54 2 (by decide))⟩⟩,⟨⟨⟨Z167,(zp true [11,19,25] [] 0 0 (by decide)),Z167,Z167⟩,⟨Z1108,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1108,Z1108⟩,⟨(R Z2043 u104 104),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1338,(R (R (zp false [23,39] [46] 0 1 (by decide)) u88 88) u104 104),Z1338,Z1338⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 3 5 (by decide))⟩,⟨⟨Z565,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u23 23) u87 87),Z565,Z565⟩,⟨(R u29 (R u14 Z1525 14) 29),(zp false [5,6,29] [] 0 0 (by decide)),(R u29 (R u14 Z1525 14) 29),(R u29 (R u14 Z1525 14) 29)⟩,(R u49 (R (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u17 17) u33 33) 49),(zb 31 0 (by decide))⟩,⟨⟨(R Z932 u81 81),(zp true [31,38,59] [] 0 0 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk49.2.1.2.2.2.2,(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [7,19,47] [] 0 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z994,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z994,Z994⟩,⟨(R Z1885 u104 104),(zp false [9,20,29] [] 0 0 (by decide)),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u120 (zu 53 1 [55,49,37] (by decide)) 120)⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1144 u88 88),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2155,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z2155,Z2155⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1369,(R (zp false [33,39] [46] 0 1 (by decide)) u104 104),Z1369,Z1369⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u104 104),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 14 0 (by decide))⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R (zp true [22,41,62] [] 0 0 (by decide)) u23 23) u87 87),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1604,(zp false [5,17,53] [] 0 0 (by decide)),Z1604,Z1604⟩,bk113.1.2.2.1.2.1,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [7,31,35] [] 0 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1018,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z1018,Z1018⟩,⟨Z1950,(R (zp false [9,39,57] [] 0 0 (by decide)) u104 104),Z1950,Z1950⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨(R u14 Z262 14),(zp true [11,38,59] [] 0 0 (by decide)),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1284,(zp false [18,20] [40] 1 0 (by decide)),Z1284,Z1284⟩,⟨bk43.1.2.2.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨Z483,(zp true [19,35,47] [] 0 0 (by decide)),Z483,Z483⟩,⟨Z1417,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1417,Z1417⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u104 104),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 18 4 (by decide))⟩,⟨⟨Z776,(zp true [25,41,59] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1636,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1636,Z1636⟩,bk113.2.1.2.1.1,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1096,(zp false [5,20] [40] 1 0 (by decide)),Z1096,Z1096⟩,⟨(R Z1993 u104 104),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z307,(R (R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),Z307,Z307⟩,⟨Z1317,(zp false [20,51] [40] 1 0 (by decide)),Z1317,Z1317⟩,⟨bk107.1.2.2.1.2.2,(zp false [18,29,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u23 23) u87 87),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1437,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z1437,Z1437⟩,(R u109 bk107.2.2.1.1.2.1 109),(zb 26 1 (by decide))⟩,⟨⟨Z883,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z883,Z883⟩,⟨Z1769,(zp false [5,29,57] [] 0 0 (by decide)),Z1769,Z1769⟩,(R u120 (zu 51 1 [49,55,59] (by decide)) 120),(zb 57 0 (by decide))⟩⟩,⟨⟨⟨Z177,(zp true [11,19,41] [] 0 0 (by decide)),Z177,Z177⟩,⟨Z1112,(zp false [9,17] [46] 0 1 (by decide)),Z1112,Z1112⟩,⟨Z2048,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z2048,Z2048⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨Z356,(zp true [14,37,59] [] 0 0 (by decide)),Z356,Z356⟩,⟨Z1342,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),Z1342,Z1342⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 6 0 (by decide))⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [22,35,38] [] 0 0 (by decide)) u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1556,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1556,Z1556⟩,bk113.1.1.2.1.2.2,(zb 33 1 (by decide))⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨bk107.1.1.2.2.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,bk113.2.2.1.1.1,(zp true [7,11,35] [] 0 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
