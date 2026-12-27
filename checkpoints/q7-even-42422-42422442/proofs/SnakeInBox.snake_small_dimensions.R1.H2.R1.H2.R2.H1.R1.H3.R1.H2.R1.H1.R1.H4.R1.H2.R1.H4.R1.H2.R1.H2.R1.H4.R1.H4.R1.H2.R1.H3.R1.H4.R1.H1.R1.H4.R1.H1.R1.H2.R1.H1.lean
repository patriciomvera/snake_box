import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s33274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 1098971775351849002) (lf 57349)) (node (lf 1044928033423917192) (lf 102264782405656) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 9371954891426951331886) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 7674692286165279014920) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261111943) (lf 3244369) (lf 9003074054247129382960) (lf 110512261111943)) (node (lf 62126769446959) (lf 113261912113206) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125297806) (lf 8855392024062220468288) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 7674584206371291693076) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3691192343) (lf 3539327) (lf 8707908141265799938108) (lf 3691192343)) (node (lf 135252212498582) (lf 756688308603781144) (lf 135252212498582) (lf 135252212498582)) (node (lf 1827015) (lf 1071972720797663268) (lf 1827015) (lf 1827015)) (node (lf 9445818464107209818288) (lf 7674593222366639472676) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1466531) (lf 954870333990141982) (lf 1466531) (lf 1466531)) (node (lf 69823216705567) (lf 7379562407478526738462) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 1153044112770859068) (lf 1827023) (lf 1827023)) (node (lf 69827243663423) (lf 9445669804630327558180) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 1335435) (lf 3244337) (lf 1153014971685650474) (lf 1335435)) (node (lf 4093992997) (lf 109961766567966) (lf 4093992997) (lf 4093992997)) (node (lf 128107668906121) (lf 1008918473160097844) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241449) (lf 8707908112678497615880) (lf 15638241449) (lf 15638241449))) (node (node (lf 1663115) (lf 3408225) (lf 1153019369732161586) (lf 1663115)) (node (lf 1466419) (lf 116561118134336) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 8855446073854818779212) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372026984762365821102) (lf 8781415872393642328084) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 84628054252196339615170568) (lf 12214362166) (lf 8707908152260916215888) (lf 84628054252196339615170568)) (node (lf 34638710399027) (lf 8265006119719660945432) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777877) (lf 950373881993625642) (lf 1777877) (lf 1777877)) (node (lf 16443662549) (lf 6567833613938326896676) (lf 16443662549) (lf 16443662549))) (node (node (lf 88859811120685952352403462) (lf 95668451377198) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 70922862583857) (lf 9371954882630858309662) (lf 70922862583857) (lf 70922862583857)) (node (lf 106994141370981130044981282) (lf 6272559592575707807752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70927023841377) (lf 792724797640802342) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1220741) (lf 3277113) (lf 801737494453698608) (lf 1220741)) (node (lf 61027123601455) (lf 116559507521576) (lf 61027123601455) (lf 61027123601455)) (node (lf 1679437) (lf 8265006136212335362102) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 6936723447322287325198) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911371) (lf 3211631) (lf 129749620342840) (lf 96217938911371)) (node (lf 64325255864371) (lf 13691224140) (lf 64325255864371) (lf 64325255864371)) (node (lf 680003) (lf 950373879711924232) (lf 680003) (lf 680003)) (node (lf 62129722695729) (lf 7674647256766074994708) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12550627475) (lf 15033720928) (lf 12550627475) (lf 12550627475)) (node (lf 1126003273486450842) (lf 8264898036627138740254) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1810643) (lf 116010288398384) (lf 1810643) (lf 1810643)) (node (lf 17249001705) (lf 9445534696641506197540) (lf 17249001705) (lf 17249001705))) (node (node (lf 22542605918217) (lf 1144014371850010678) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441906352) (lf 8855301938875533361192) (lf 140750441906352) (lf 140750441906352)) (node (lf 8929278100447367282850) (lf 6494001586253917896712) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 8560136018197622521894) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 7231970450385677025328) (lf 13355786375)) (node (lf 131403519221927) (lf 139649654702126) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 9371954898024021098554) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957302051020) (lf 7674692289463813898254) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 12013707411) (lf 3449251) (lf 1153055653616320568) (lf 12013707411)) (node (lf 64324987297813) (lf 17046683772) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 950352990869733412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363537) (lf 1062930883168157716) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 122056462254230) (lf 900827138058944536) (lf 122056462254230) (lf 122056462254230)) (node (lf 12886450362) (lf 837756396002246686) (lf 12886450362) (lf 12886450362)) (node (lf 6510321741) (lf 14965784632) (lf 6510321741) (lf 6510321741)) (node (lf 17114816747) (lf 9002857874867945439268) (lf 17114816747) (lf 17114816747))) (node (node (lf 57727649128457) (lf 112163273277516) (lf 57727649128457) (lf 57727649128457)) (node (lf 7822338331541218279556) (lf 6863008546213539004462) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 9002776794681489833992) (lf 15906676933) (lf 15906676933)) (node (lf 3162383) (lf 8707655929791062081578) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155655) (lf 3227943) (lf 7674692304856976687146) (lf 155655)) (node (lf 3959808043) (lf 113259898847256) (lf 3959808043) (lf 3959808043)) (node (lf 57729796874249) (lf 864791188308672564) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 9002857859474782650376) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 110512261243017) (lf 3391829) (lf 97860696080434) (lf 110512261243017)) (node (lf 62126769446953) (lf 12214829110) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523156041) (lf 1008911877969543232) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192058031) (lf 9002749779680795328532) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893319) (lf 13087473688) (lf 9003074060844199149628) (lf 10268893319)) (node (lf 35737953558569) (lf 864774695634239512) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630359) (lf 1153044111160246308) (lf 1630359) (lf 1630359)) (node (lf 7852679219) (lf 9445480653445977653284) (lf 7852679219) (lf 7852679219))) (node (node (lf 88255274414891845003001860) (lf 107212987924510) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216607263) (lf 8265006123018195828766) (lf 69823216607263) (lf 69823216607263)) (node (lf 8657838161) (lf 140752454680638) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711704186097745982) (lf 9445777891021384646692) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 8560226092389193351210) (lf 7158066364012550996100)) (node (lf 7315267621) (lf 123155906297886) (lf 7315267621) (lf 7315267621)) (node (lf 8560262138234951729288) (lf 1080987063388209204) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638012073) (lf 9445795890026731372552) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476885643) (lf 3162467) (lf 8781713126461723738162) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 139650862661696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178595529) (lf 9371954909019137376334) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946281) (lf 792714902036152340) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972861642219094152) (lf 13087752250) (lf 9003074085033454960744) (lf 972861642219094152)) (node (lf 94902964506261946789871642) (lf 918817895189413912) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101272217) (lf 1062972119015325738) (lf 15101272217) (lf 15101272217)) (node (lf 8523800631) (lf 7231916400593078714404) (lf 8523800631) (lf 8523800631))) (node (node (lf 100616656707719) (lf 107215269134388) (lf 100616656707719) (lf 100616656707719)) (node (lf 8657575997) (lf 6862972514117985091624) (lf 8657575997) (lf 8657575997)) (node (lf 1876163) (lf 6272631650169745866760) (lf 1876163) (lf 1876163)) (node (lf 70927023611969) (lf 9445525690541763067942) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221666949) (lf 3473723) (lf 8707664940288851722288) (lf 13221666949)) (node (lf 61026049810471) (lf 139649252048936) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124497688531386436) (lf 1008906380411404342) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 8560054940210190172174) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955783) (lf 3342703) (lf 1062957271447273528) (lf 113810124955783)) (node (lf 29140480991253) (lf 131955220676686) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 1004392886386851854) (lf 1990867) (lf 1990867)) (node (lf 70926084153393) (lf 846758097833099284) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1548443) (lf 16107044931) (lf 1548443) (lf 1548443)) (node (lf 1548349) (lf 783713200071098398) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 1062972119417978928) (lf 1827019) (lf 1827019)) (node (lf 1153056760913527000) (lf 936838887815708708) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 57727649128487) (lf 1144016570873266234) (lf 57727649128487) (lf 57727649128487)) (node (lf 1614019) (lf 8265060171711282511912) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 7674593206973476683784) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 1062940778772807718) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 8781496952580097933360) (lf 11208417415)) (node (lf 131403384971407) (lf 13422362676) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 8265042170506912530496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574799) (lf 9445579720543152078862) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 3391869) (lf 1062952873400713276) (lf 1220629)) (node (lf 34638441930803) (lf 7084261376612771282968) (lf 34638441930803) (lf 34638441930803)) (node (lf 974931) (lf 950357388916310052) (lf 974931) (lf 974931)) (node (lf 132507057856721) (lf 8707908119275567382548) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 4362330137) (lf 1008913529116033048) (lf 4362330137) (lf 4362330137)) (node (lf 69823350956091) (lf 6863008537417445982238) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369933) (lf 134154579509304) (lf 8389369933) (lf 8389369933)) (node (lf 1144052310303654074) (lf 1062939679261179940) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 92919941079177) (lf 1080987068958376032) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 7084387489496965791790) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8560081958509419560968) (lf 15369543845) (lf 15369543845)) (node (lf 3293455) (lf 801734195918815274) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 9002857878166480322602) (lf 1204357)) (node (lf 837765199679471754) (lf 10201563160) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912455614601) (lf 1008908577555300404) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960348811304) (lf 7674728314962298044424) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7379454317793297612932) (lf 3359063) (lf 1153019369732112434) (lf 7379454317793297612932)) (node (lf 132504104607919) (lf 116560715481146) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843434569) (lf 1144019866925105216) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773485263) (lf 6494019607249497178132) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671546503) (lf 11275624488) (lf 1062957271447273534) (lf 10671546503)) (node (lf 35737953542169) (lf 1008889885857579032) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288981) (lf 1044957720237375526) (lf 6510288981) (lf 6510288981)) (node (lf 16577880243) (lf 6936741473815424745508) (lf 16577880243) (lf 16577880243))) (node (node (lf 1026913085091496068) (lf 1008898686447255592) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1581121) (lf 7822320294045380313118) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 1153051261139943532) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 141304358953199) (lf 9445831934216913190948) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630585349) (lf 3506485) (lf 8707908131370195288106) (lf 4630585349)) (node (lf 1433647) (lf 95668786282536) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 1144046255204073524) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 6272631653468280750094) (lf 7315742763) (lf 7315742763))) (node (node (lf 13691338884) (lf 3178857) (lf 103358254252088) (lf 13691338884)) (node (lf 837769598262853778) (lf 123158724870216) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132506252353741) (lf 1144030862041382996) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084202601) (lf 8560081965106489327636) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 3959676955) (lf 13423370312) (lf 3959676955) (lf 3959676955)) (node (lf 103916399648939) (lf 1080947481775046680) (lf 103916399648939) (lf 103916399648939)) (node (lf 761931) (lf 1099000916034355242) (lf 761931) (lf 761931)) (node (lf 2023607) (lf 9002803831672416895012) (lf 2023607) (lf 2023607))) (node (node (lf 6715398561535624495238) (lf 10939760692) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8657575985) (lf 783718702461075496) (lf 8657575985) (lf 8657575985)) (node (lf 1892547) (lf 738665109840494600) (lf 1892547) (lf 1892547)) (node (lf 70926084087873) (lf 91263626313766) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 96761184452656) (lf 1543577607)) (node (lf 34637770711055) (lf 105564793733166) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980293) (lf 7600923351756606799930) (lf 13758980293) (lf 13758980293)) (node (lf 7584194637) (lf 8707655914397899292686) (lf 7584194637) (lf 7584194637))) (node (node (lf 927828394254614662) (lf 3457393) (lf 1098992666072973368) (lf 927828394254614662)) (node (lf 33538930286613) (lf 131955623329876) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632900) (lf 950352989795991572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225898279995991998988336) (lf 1098959680723943444) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1810621) (lf 1597564) (lf 1810621) (lf 1810621)) (node (lf 4094124085) (lf 7379481342685233922078) (lf 4094124085) (lf 4094124085)) (node (lf 2056403) (lf 122607492333618) (lf 2056403) (lf 2056403)) (node (lf 140753999036632) (lf 1098968476816965668) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 31339370061861) (lf 1080971125838446656) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412161093) (lf 1008898683830009896) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 765686707202113544) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 8707800042780114944038) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 3375437) (lf 1062946276330946608) (lf 40134926082057)) (node (lf 1071953480082833550) (lf 15033172020) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912858300559) (lf 8265060184905422045248) (lf 114912858300559) (lf 114912858300559)) (node (lf 61029808201775) (lf 9445795893325266255886) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10182981059645284720644) (lf 3506557) (lf 7674728343549600366652) (lf 10182981059645284720644)) (node (lf 34638307581975) (lf 756688303771942936) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777875) (lf 950362886474530852) (lf 1777875) (lf 1777875)) (node (lf 132507057660081) (lf 9445795896623801139220) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 158333969612824) (lf 107212585271320) (lf 158333969612824) (lf 158333969612824)) (node (lf 35738356146207) (lf 819742001921966110) (lf 35738356146207) (lf 35738356146207)) (node (lf 14832804045) (lf 1004417078730031164) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658419804) (lf 7674728330355460833316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 128104447402121) (lf 131952335093872) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512007) (lf 8855301942174068244526) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 846751500763332616) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 9002812842170206535722) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 1044928579018145834) (lf 1204359)) (node (lf 8633913991695749628042) (lf 10603626526) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107668906181) (lf 105561438289972) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 8707800026287440527368) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885804043) (lf 3359067) (lf 9002857882564526833714) (lf 2885804043)) (node (lf 131953275027624) (lf 139650460008506) (lf 131953275027624) (lf 131953275027624)) (node (lf 62128917192781) (lf 9371864833728054919240) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773255855) (lf 7231889370199221420052) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1677893641) (lf 1335348) (lf 1071984262045827134) (lf 1677893641)) (node (lf 11511025036863824265240) (lf 8264961083723387158552) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510288921) (lf 950362886877184042) (lf 6510288921) (lf 6510288921)) (node (lf 64329148440629) (lf 8707628904894762926116) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 88858040197222780681601030) (lf 95668450787374) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356228145) (lf 918821193724297246) (lf 35738356228145) (lf 35738356228145)) (node (lf 843877) (lf 6936615357632695353352) (lf 843877) (lf 843877)) (node (lf 1153061708850118878) (lf 7231889380094826070054) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1122437) (lf 3473719) (lf 9003074050948594499626) (lf 1122437)) (node (lf 61026184060971) (lf 105564391079976) (lf 61026184060971) (lf 61026184060971)) (node (lf 13758980235) (lf 837769594571014198) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 7674584203072756809742) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593105863866925062) (lf 3309929) (lf 1062952873400696888) (lf 9961593105863866925062)) (node (lf 8929061901273685835922) (lf 113263388508236) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080987069898670284) (lf 1144046255204171888) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 70926084202545) (lf 9445525680646158417940) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1532059) (lf 13825065027) (lf 1532059) (lf 1532059)) (node (lf 102816351084699) (lf 7084306415907579953182) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007691) (lf 846773492539424816) (lf 1007691) (lf 1007691)) (node (lf 17114783927) (lf 801730897786585124) (lf 17114783927) (lf 17114783927))) (node (node (lf 8486322024707295297670) (lf 864791194952532022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441906352) (lf 7084369471799921393704) (lf 140750441906352) (lf 140750441906352)) (node (lf 1925283) (lf 8707601867903835865096) (lf 1925283) (lf 1925283)) (node (lf 141304358904033) (lf 1153012772662345766) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 1071953475719856176) (lf 4765048839)) (node (lf 97318524510375) (lf 116559910174766) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906513101) (lf 8855355991966666555450) (lf 15906513101) (lf 15906513101)) (node (lf 132507057823949) (lf 936826793187803150) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7600842271574514024582) (lf 3178869) (lf 1153049056546455608) (lf 7600842271574514024582)) (node (lf 64325255864341) (lf 15033401440) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 1099000914557960212) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 7674692292762348781588) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 4228112407) (lf 878288798956634136) (lf 4228112407) (lf 4228112407)) (node (lf 68723839311925) (lf 8264925058224903012382) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056347) (lf 1153037515030003762) (lf 2056347) (lf 2056347)) (node (lf 8389615675) (lf 7674692301558441803812) (lf 8389615675) (lf 8389615675))) (node (node (lf 57728185999397) (lf 1144021520621748288) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 1144006672785571880) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 7674611221371986198536) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 6567833617236861780010) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205152083657170950) (lf 3359055) (lf 9002893910262034235440) (lf 9740205152083657170950)) (node (lf 4362477615) (lf 102266795671606) (lf 4362477615) (lf 4362477615)) (node (lf 131405532717199) (lf 8265069192104676802624) (lf 131405532717199) (lf 131405532717199)) (node (lf 110620845065368920025317422) (lf 738671706507608084) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295441557) (lf 3408255) (lf 8560226102284798001212) (lf 14295441557)) (node (lf 100617260679318) (lf 7527028270378879615000) (lf 100617260679318) (lf 100617260679318)) (node (lf 1777815) (lf 1004417077119418404) (lf 1777815) (lf 1777815)) (node (lf 141303419117745) (lf 747687701855387684) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 417827) (lf 819744752982736926) (lf 417827) (lf 417827)) (node (lf 34638576148511) (lf 8264979101420431556638) (lf 34638576148511) (lf 34638576148511)) (node (lf 778319) (lf 1062972120223285308) (lf 778319) (lf 778319)) (node (lf 114852565098911132447113276) (lf 8560226089090658467876) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 128104984289417) (lf 92369177608216) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 8265060175009817395246) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1062924286098341896) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 936842186350592042) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 1153014971685601322) (lf 90117)) (node (lf 1044931881915957384) (lf 105563317338136) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57730333745221) (lf 1080959576402952238) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 8560136001704948105224) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92919001325701) (lf 3293521) (lf 9445795912016963928112) (lf 92919001325701)) (node (lf 4362477609) (lf 116560447045686) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125265038) (lf 954868682440998976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192090799) (lf 8560027921910960783380) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3691241495) (lf 1335363) (lf 8781695117560772362300) (lf 3691241495)) (node (lf 35737953558581) (lf 8264925054926368129048) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023647) (lf 1098994318561935396) (lf 2023647) (lf 2023647)) (node (lf 9445818464106941382832) (lf 8560036937906308562980) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1351717) (lf 1008913529518686238) (lf 1351717) (lf 1351717)) (node (lf 34638307647519) (lf 7527136360068471586846) (lf 34638307647519) (lf 34638307647519)) (node (lf 2089183) (lf 129756532932670) (lf 2089183) (lf 2089183)) (node (lf 69826975227967) (lf 8707908128071660404772) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1597579) (lf 3309873) (lf 7674728333653995716650) (lf 1597579)) (node (lf 7315218469) (lf 112160789856286) (lf 7315218469) (lf 7315218469)) (node (lf 8560262142083443769540) (lf 112158508154932) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145161) (lf 9445777875628221857800) (lf 16175145161) (lf 16175145161))) (node (node (lf 10403045515) (lf 3473761) (lf 8560226096787239862322) (lf 10403045515)) (node (lf 32439284441139) (lf 123158187999296) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709085573325) (lf 1008918475039309900) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762097385646) (lf 9002776801278559600660) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84122707067016) (lf 13087719478) (lf 8781713142954398154832) (lf 84122707067016)) (node (lf 34638710399019) (lf 864774699660869656) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368537) (lf 1004417077522071594) (lf 14564368537) (lf 14564368537)) (node (lf 16443547861) (lf 792723698129174564) (lf 16443547861) (lf 16443547861))) (node (node (lf 100617059377319) (lf 107214061666350) (lf 100617059377319) (lf 100617059377319)) (node (lf 8657575999) (lf 1080950780309930014) (lf 8657575999) (lf 8657575999)) (node (lf 1892581) (lf 6936642379230459625480) (lf 1892581) (lf 1892581)) (node (lf 70927023841345) (lf 6936768496512700645414) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1351813) (lf 3309881) (lf 6936777509209513541680) (lf 1351813)) (node (lf 61026184060943) (lf 123156577386536) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 864791192335286326) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 8707610878401625505806) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 3244399) (lf 134148203724856) (lf 113810124955787)) (node (lf 33538661834789) (lf 139651667968076) (lf 33538661834789) (lf 33538661834789)) (node (lf 942163) (lf 1004417075240370184) (lf 942163) (lf 942163)) (node (lf 70926084186193) (lf 8707664924895688933396) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12550627467) (lf 15033172035) (lf 12550627467) (lf 12550627467)) (node (lf 1126003273486385306) (lf 8855193846986918133790) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1810635) (lf 1004410480854859824) (lf 1810635) (lf 1810635)) (node (lf 17248985321) (lf 846766893926121508) (lf 17248985321) (lf 17248985321))) (node (node (lf 57727112241189) (lf 864793393975787578) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 864783495753891880) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 747672308692598792) (lf 1876069) (lf 1876069)) (node (lf 17248821441) (lf 8707709970787567370278) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 7674692308155511570480) (lf 10134610055)) (node (lf 131403519221903) (lf 12214255668) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 1080966173472718906) (lf 1695823) (lf 1695823)) (node (lf 130307833233612) (lf 8560136005003482988558) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12013723795) (lf 3187075) (lf 882808885621538876) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 6420178589958019465240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 729159) (lf 1004396186398179364) (lf 729159) (lf 729159)) (node (lf 141303419363505) (lf 1071938082557116436) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 122056462254222) (lf 918841536568459288) (lf 122056462254222) (lf 122056462254222)) (node (lf 35738356244535) (lf 864777994169122846) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389402717) (lf 127558314950712) (lf 8389402717) (lf 8389402717)) (node (lf 17114816699) (lf 9445579732637779984420) (lf 17114816699) (lf 17114816699))) (node (node (lf 57728185999369) (lf 1008922877850550356) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412634141899923931268) (lf 7084369475098456277038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 792708304966385672) (lf 15906676901) (lf 15906676901)) (node (lf 3211535) (lf 8781442906086034505770) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 8560136020396645777450) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 116558433779736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485877768) (lf 1008906378532012084) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960349040680) (lf 9445579717244617195528) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 756688309476966532) (lf 3424597) (lf 936846584397103154) (lf 756688309476966532)) (node (lf 11216124835161333678120) (lf 139650191573046) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53331750412365) (lf 9371954901322555981888) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735759) (lf 9445471637450629873684) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282175639) (lf 10940039198) (lf 9445795918614033694780) (lf 12282175639)) (node (lf 35737953558553) (lf 900803493190074392) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023575) (lf 950352991003951142) (lf 2023575) (lf 2023575)) (node (lf 111830139851395719213236274) (lf 6494019616045590200356) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 92370051022980) (lf 1144003926154002462) (lf 92370051022980) (lf 92370051022980)) (node (lf 96111964126363120197550110) (lf 8855301933377975222302) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 106390194929471084095537232) (lf 1062965524495695952) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 115457138711701987074490430) (lf 8781713118765142343716) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1089541) (lf 3277107) (lf 8707800044979138199594) (lf 1089541)) (node (lf 7315365937) (lf 131951999451166) (lf 7315365937) (lf 7315365937)) (node (lf 8560262142083443769480) (lf 123153624596532) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 6051198666989325418510) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624500363) (lf 3195235) (lf 9003074055346641010738) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 112163608428616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132506252353743) (lf 1144027563506499662) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084202605) (lf 6936768486617095995412) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 118757524684936) (lf 12886237248) (lf 9445795942803289505896) (lf 118757524684936)) (node (lf 94905178124558541550665770) (lf 8265096191712208519192) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777865) (lf 1071972721200316458) (lf 1777865) (lf 1777865)) (node (lf 2023667) (lf 8560081973902582349860) (lf 2023667) (lf 2023667))) (node (node (lf 100617059360903) (lf 109962102112308) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362543153) (lf 7084333443002902364200) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 6493992579054663139336) (lf 1876131) (lf 1876131)) (node (lf 70926889525345) (lf 801731996895559718) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 8781451916583824146480) (lf 13221798021)) (node (lf 34637770743823) (lf 11677368366) (lf 34637770743823) (lf 34637770743823)) (node (lf 12249124504285802504266) (lf 9371954895824997842998) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315742797) (lf 8707628892800135020558) (lf 7315742797) (lf 7315742797))) (node (node (lf 113811198697607) (lf 3375473) (lf 1044949469739221048) (lf 113811198697607)) (node (lf 64324987412517) (lf 13825441870) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 950352989393338382) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 81368021663764) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1548437) (lf 16107724912) (lf 1548437) (lf 1548437)) (node (lf 35738222026805) (lf 6715398556030482104350) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056415) (lf 1071972721602969648) (lf 2056415) (lf 2056415)) (node (lf 140753999134952) (lf 1044925280483213348) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 31338833174537) (lf 1008911880586788928) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 927833890537193512) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 8560036922513145774088) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 1153012772662394918) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3375433) (lf 9002857881465015205936) (lf 13356032135)) (node (lf 131403384938639) (lf 13690830900) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 8855337980866691924032) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574767) (lf 1062927584633274382) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 3416479) (lf 1071960072789671996) (lf 46732801155093)) (node (lf 31339772796967) (lf 8264852997332330070040) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 1004400584444756004) (lf 974919) (lf 974919)) (node (lf 132507057856689) (lf 8781695095570539806740) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6509813785) (lf 1080953530968047640) (lf 6509813785) (lf 6509813785)) (node (lf 35738356211759) (lf 7084369466302363254814) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 134155384815672) (lf 15101305045) (lf 15101305045)) (node (lf 70926889607277) (lf 1071946878650138660) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 128104447402149) (lf 123156242071648) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302198343) (lf 8264979110216524578862) (lf 5302198343) (lf 5302198343)) (node (lf 9003074085041038983332) (lf 9445525674049088651272) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195157) (lf 6936777505910978658346) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 9445579735936314867754) (lf 1335429)) (node (lf 1053944579064422562) (lf 139648178307096) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 128106595147913) (lf 900825483422728244) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960214593576) (lf 8707745983091911983112) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 900812294652502150) (lf 3408215) (lf 846774590641766450) (lf 900812294652502150)) (node (lf 132504104607913) (lf 123157785346106) (lf 132504104607913) (lf 132504104607913)) (node (lf 62128917192783) (lf 8265060189303468556360) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485231) (lf 6567806583544469602324) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12282224791) (lf 13087604776) (lf 1071964470836232254) (lf 12282224791)) (node (lf 31339638497305) (lf 83571205636120) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973385289) (lf 950356289807319082) (lf 5973385289) (lf 5973385289)) (node (lf 16846315699) (lf 765702100767555620) (lf 16846315699) (lf 16846315699))) (node (node (lf 125355399856260) (lf 1080956280485314600) (lf 125355399856260) (lf 125355399856260)) (node (lf 35738356260921) (lf 8265042151815214858270) (lf 35738356260921) (lf 35738356260921)) (node (lf 1153045214564942040) (lf 1153051261945249900) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099734106334) (lf 6494019617145101828134) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483200005) (lf 3522869) (lf 8781695107665167712298) (lf 2483200005)) (node (lf 26941189349415) (lf 11274715176) (lf 26941189349415) (lf 26941189349415)) (node (lf 7181295691) (lf 139646433460276) (lf 7181295691) (lf 7181295691)) (node (lf 7449960491) (lf 738668407972724750) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3211625) (lf 882808885621522488) (lf 1171471)) (node (lf 1089973376620322978) (lf 131954818023496) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132506252353737) (lf 1080987064193646688) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 8707655917696434176020) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302683) (lf 13690830915) (lf 1302683) (lf 1302683)) (node (lf 138001394393267) (lf 9372026936926361485336) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007709) (lf 1153037514493132842) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 9445525689442251440164) (lf 17114783987) (lf 17114783987))) (node (node (lf 8486322024707362447522) (lf 13087244340) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 96718788228421268288241712) (lf 9371729708147047514152) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 7231862342004387381256) (lf 1892515) (lf 1892515)) (node (lf 17249067249) (lf 936839987327336486) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 882802288551723056) (lf 2617319431)) (node (lf 61027123585063) (lf 109962840309806) (lf 61027123585063) (lf 61027123585063)) (node (lf 15906480331) (lf 8855301948771138011194) (lf 15906480331) (lf 15906480331)) (node (lf 8389501005) (lf 8781442890692871716878) (lf 8389501005) (lf 8389501005))) (node (node (lf 927837190347636870) (lf 3482023) (lf 1153035862406725688) (lf 927837190347636870)) (node (lf 64325524332597) (lf 14228095060) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762089264516544363790356) (lf 1004399483859370004) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225898279994892218925104) (lf 1153002877057695764) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 120958896783508) (lf 17046986878) (lf 120958896783508) (lf 120958896783508)) (node (lf 68723570860085) (lf 7527055295275178770462) (lf 68723570860085) (lf 68723570860085)) (node (lf 1728667) (lf 122607492382770) (lf 1728667) (lf 1728667)) (node (lf 140753864818904) (lf 1153011673150717988) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 26940786647049) (lf 105564056027200) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 9371954888128416448552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 6936741458422261956616) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 8707908129171172032550) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098481635332) (lf 3391821) (lf 1071953475719905328) (lf 9740061028098481635332)) (node (lf 1071952929991475342) (lf 16107044916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858267791) (lf 8855355995265201438784) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438094895) (lf 6272631656766815633428) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268876947) (lf 3539325) (lf 8707746011679214305340) (lf 10268876947)) (node (lf 65425170161703) (lf 6715371531134182948888) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827033) (lf 1004406082002976804) (lf 1827033) (lf 1827033)) (node (lf 141303419314385) (lf 9445831925420820168724) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 303139) (lf 1144003925751349272) (lf 303139) (lf 303139)) (node (lf 69823350956079) (lf 9371765731446508404766) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810645) (lf 1062952873400885308) (lf 1810645) (lf 1810645)) (node (lf 114852675792889672658419772) (lf 8560172045895129923620) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 97318121808009) (lf 131954482577520) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503843527) (lf 864786794288775214) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 74770951897096) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 846770192461004842) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 1062942977796063274) (lf 1335431)) (node (lf 3288686629) (lf 100066161770526) (lf 3288686629) (lf 3288686629)) (node (lf 128106595131529) (lf 1144019866924613684) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257833) (lf 8781587002582412951560) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171595) (lf 3391835) (lf 9445579740334361378866) (lf 1171595)) (node (lf 131954281685166) (lf 109964048269376) (lf 131954281685166) (lf 131954281685166)) (node (lf 62128917192777) (lf 1008916276016054344) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 7674611227969055965204) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3825410069) (lf 548916) (lf 1071986461069115454) (lf 3825410069)) (node (lf 11511056563710617518104) (lf 819738703387082776) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 5973286937) (lf 1004406082405629994) (lf 5973286937) (lf 5973286937)) (node (lf 68727329169461) (lf 8781415881189735350308) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88859811120685952419553314) (lf 864786796906020910) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592313) (lf 927828392979054622) (lf 4362592313) (lf 4362592313)) (node (lf 876647) (lf 7674485120582419595272) (lf 876647) (lf 876647)) (node (lf 1148555360443678942) (lf 8560054953404329705510) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 9445795908718429044778) (lf 10000343173)) (node (lf 34637904994343) (lf 109962437656616) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772278987) (lf 9371783759039157452854) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 8560027918612425900046) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593105864873598986) (lf 3342697) (lf 1071960072789655608) (lf 9961593105864873598986)) (node (lf 33538930286643) (lf 116561923440716) (lf 33538930286643) (lf 33538930286643)) (node (lf 1080987069898670280) (lf 950352988990685192) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856716849) (lf 801722101290909716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671579283) (lf 13826023502) (lf 10671579283) (lf 10671579283)) (node (lf 138001260109995) (lf 7527028273677414498334) (lf 138001260109995) (lf 138001260109995)) (node (lf 614427) (lf 950362887279837232) (lf 614427) (lf 614427)) (node (lf 16577781943) (lf 7674647265562168016932) (lf 16577781943) (lf 16577781943))) (node (node (lf 1384489) (lf 1008913531129298998) (lf 1384489) (lf 1384489)) (node (lf 17181450428) (lf 9371765736944066543656) (lf 17181450428) (lf 17181450428)) (node (lf 1990851) (lf 8781388844198808289288) (lf 1990851) (lf 1990851)) (node (lf 141304358904001) (lf 846767993571999782) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 1098975073886732336) (lf 9597689991)) (node (lf 97318524510351) (lf 123156980039726) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832738501) (lf 918836586887086138) (lf 14832738501) (lf 14832738501)) (node (lf 1080994218402152652) (lf 1062927584633225230) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1204243) (lf 3195253) (lf 1071986461069115448) (lf 1204243)) (node (lf 33538661720085) (lf 139653010145376) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406084) (lf 1153037513016737812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 8707709960891962720276) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4228112399) (lf 89620398637080) (lf 4228112399) (lf 4228112399)) (node (lf 8389140541) (lf 8855220868584682405918) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 1153044112099770418) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523833459) (lf 8560136017098110894116) (lf 8523833459) (lf 8523833459))) (node (node (lf 57727112224777) (lf 109964250021960) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111478853765) (lf 819750793317351470) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 8560054936911655288840) (lf 15638241477) (lf 15638241477)) (node (lf 3260681) (lf 792726996664057898) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205152083657170948) (lf 3408207) (lf 9002947953457562779696) (lf 9740205152083657170948)) (node (lf 7583703087) (lf 105565330604086) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 8855365002464456196160) (lf 131405532684431) (lf 131405532684431)) (node (lf 110621361578709332567638062) (lf 6936714443421567451156) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14295408773) (lf 3441023) (lf 8707800054874742849596) (lf 14295408773)) (node (lf 135252212596902) (lf 7822176175558769311768) (lf 135252212596902) (lf 135252212596902)) (node (lf 1728711) (lf 1044957720103157796) (lf 1728711) (lf 1728711)) (node (lf 9445818464107210014928) (lf 6936723459416915230756) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1351843) (lf 878301993499017246) (lf 1351843) (lf 1351843)) (node (lf 69823216705591) (lf 8855274911780210950174) (lf 69823216705591) (lf 69823216705591)) (node (lf 1040479) (lf 1153024867290472508) (lf 1040479) (lf 1040479)) (node (lf 114852675792886373586534460) (lf 8707800041680603316260) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 792726454291169416) (lf 95667712540696) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729259987013) (lf 8265069182209072152622) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1152996279987929096) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 1044928579018096682) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 846770192595255338) (lf 155653)) (node (lf 1044931881915941000) (lf 109961363914776) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 48933166948361) (lf 9372026949020989390894) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 8707709954294892953608) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370117) (lf 3342673) (lf 9445831940813982957616) (lf 110511187370117)) (node (lf 7583703081) (lf 123157516910646) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092016033906830) (lf 9371900858127027437632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735783) (lf 8707601874500905631764) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893331) (lf 10939990040) (lf 9445777904215524180028) (lf 10268893331)) (node (lf 31339772813353) (lf 819738698689445912) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826967) (lf 1099000915631702052) (lf 1826967) (lf 1826967)) (node (lf 9445818463007429755056) (lf 8707610890496253411364) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3557105701) (lf 1080971123556745246) (lf 3557105701) (lf 3557105701)) (node (lf 69823216672815) (lf 7600923336363444011038) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826975) (lf 130856849883198) (lf 1826975) (lf 1826975)) (node (lf 115457138711704186634747998) (lf 8781695104366632828964) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1335443) (lf 3162419) (lf 8560172049193664806954) (lf 1335443)) (node (lf 7315365931) (lf 113260301500446) (lf 7315365931) (lf 7315365931)) (node (lf 7969930299079227113608) (lf 1008919572671742004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145129) (lf 8781713103371979554824) (lf 16175145129) (lf 16175145129))) (node (node (lf 11476787339) (lf 3490145) (lf 8707908135768241799218) (lf 11476787339)) (node (lf 92484965266054652776169490) (lf 131954281152576) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 132505178595533) (lf 9371954907919625748556) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372022478413690945710) (lf 9445498659048394145812) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 972861642219094152) (lf 12483584058) (lf 9445795929609149972560) (lf 972861642219094152)) (node (lf 33539064487979) (lf 9371810764144247308312) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272265) (lf 1044951123436044330) (lf 15101272265) (lf 15101272265)) (node (lf 134706416615636) (lf 6936768495413189017636) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 96218610196615) (lf 100066497314868) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362575929) (lf 1144001175227432990) (lf 4362575929) (lf 4362575929)) (node (lf 1925349) (lf 7674512142180183867400) (lf 1925349) (lf 1925349)) (node (lf 70927023743073) (lf 8560081975002093977638) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1613957) (lf 3359035) (lf 801737494856351792) (lf 1613957)) (node (lf 34637770743847) (lf 131952670539816) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114947140) (lf 9371810780636921724982) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 765690005736996878) (lf 15772246187) (lf 15772246187))) (node (node (lf 113811198697611) (lf 3285391) (lf 140746078797880) (lf 113811198697611)) (node (lf 33538661834773) (lf 116562057658446) (lf 33538661834773) (lf 33538661834773)) (node (lf 1745107) (lf 1062924286098563080) (lf 1745107) (lf 1745107)) (node (lf 70926084186161) (lf 9002812830075578630164) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1269909) (lf 15033983072) (lf 1269909) (lf 1269909)) (node (lf 9224218816401005428890) (lf 756691607138664478) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056413) (lf 1044957720908464176) (lf 2056413) (lf 2056413)) (node (lf 16443580633) (lf 90164114685988) (lf 16443580633) (lf 16443580633))) (node (node (lf 31339370061863) (lf 1080966176089964602) (lf 31339370061863) (lf 31339370061863)) (node (lf 581699) (lf 9371810772940340330536) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 6936723444023752441864) (lf 7315726437) (lf 7315726437)) (node (lf 1157564758318907584) (lf 8781496947082539794470) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 8560136023695180660784) (lf 11208351879)) (node (lf 96218744414351) (lf 12482723892) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 1144016568390221882) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957302001868) (lf 8707709957593427836942) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 12013756563) (lf 3219847) (lf 936852081955291196) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 711652307498156056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 974937) (lf 950356289404665892) (lf 974937) (lf 974937)) (node (lf 132507191877809) (lf 9002947938064399990804) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 122056462221454) (lf 954870333587488792) (lf 122056462221454) (lf 122056462221454)) (node (lf 35738356244527) (lf 954849988058710046) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241820749) (lf 129756532932664) (lf 6241820749) (lf 6241820749)) (node (lf 16846315707) (lf 936838887815757860) (lf 16846315707) (lf 16846315707))) (node (node (lf 89462576903014139050622984) (lf 116561319788628) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8412670170696942895236) (lf 8264961095818015064110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 6936768480020026228744) (lf 16443547845) (lf 16443547845)) (node (lf 3244303) (lf 9002803834970951778346) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 8707709972986590625834) (lf 1106053)) (node (lf 102816082649227) (lf 123155503644696) (lf 102816082649227) (lf 102816082649227)) (node (lf 128106595147973) (lf 100063880069172) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 936823494652968968) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900803497552822404) (lf 3473749) (lf 1062947375842525234) (lf 900803497552822404)) (node (lf 106114751783081) (lf 105565599039546) (lf 106114751783081) (lf 106114751783081)) (node (lf 62127843434573) (lf 1080969472007602240) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735727) (lf 6272640663966070390804) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546515) (lf 10603749406) (lf 9445804925813288452156) (lf 10671546515)) (node (lf 31339772715033) (lf 918817891967991832) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002143725928598) (lf 122606687027238) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846332147) (lf 6567806592340562624548) (lf 16846332147) (lf 16846332147))) (node (node (lf 125355601207458) (lf 1144021518340046878) (lf 125355601207458) (lf 125355601207458)) (node (lf 96114251527134608856891438) (lf 864777998195752990) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 141302345441489) (lf 1062972121565462608) (lf 141302345441489) (lf 141302345441489)) (node (lf 115457101795695841518534718) (lf 9003074047650059616292) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 8781587021274110623786) (lf 1409359877)) (node (lf 7315365925) (lf 10604216350) (lf 7315365925) (lf 7315365925)) (node (lf 8560262142083443753096) (lf 1144037459110920244) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 6936642382528994508814) (lf 1925227) (lf 1925227))) (node (node (lf 1679499) (lf 3228003) (lf 9445795913116475555890) (lf 1679499)) (node (lf 102816619585683) (lf 113263120072776) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085556937) (lf 1008922873085821012) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946257) (lf 7231916391796985692180) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118757524668552) (lf 12885450816) (lf 9445831973799331790956) (lf 118757524668552)) (node (lf 94905178124558541550665754) (lf 1008889887736987672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564270233) (lf 1071979318270083114) (lf 14564270233) (lf 14564270233)) (node (lf 2089207) (lf 8707655926492527198244) (lf 2089207) (lf 2089207))) (node (node (lf 127005875364007) (lf 123156241842228) (lf 127005875364007) (lf 127005875364007)) (node (lf 70922862534705) (lf 8264925063722461151272) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925351) (lf 738665109437841416) (lf 1925351) (lf 1925351)) (node (lf 70926889525313) (lf 7674647266661679644710) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1105927) (lf 3244351) (lf 9002812845468741419056) (lf 1105927)) (node (lf 61027123585067) (lf 100067235512366) (lf 61027123585067) (lf 61027123585067)) (node (lf 12249124504285802504260) (lf 1144014369366966326) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68727060930637) (lf 8781415869095107444750) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198828687) (lf 3408241) (lf 1062963868517138488) (lf 113811198828687)) (node (lf 64324987412501) (lf 139651802185806) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 1071979316391034894) (lf 1744981) (lf 1744981)) (node (lf 70926083956785) (lf 936830091722686484) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1810581) (lf 1335420) (lf 1810581) (lf 1810581)) (node (lf 4362575931) (lf 6862972508620426952734) (lf 4362575931) (lf 4362575931)) (node (lf 1826971) (lf 1099000916437008432) (lf 1826971) (lf 1826971)) (node (lf 140753999134936) (lf 1062939679261130788) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 57728185999399) (lf 1008913531800387648) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 9371873823335123632168) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 8707610875103090622472) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 8707745999584586399782) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7305658333200028598407) (lf 3424585) (lf 9445579739234849751088) (lf 7305658333200028598407)) (node (lf 792729753094504590) (lf 13825065012) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 100949364644900102929465358) (lf 900825486912454720) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 8707800029585975410702) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 83418980840614172431630340) (lf 3441021) (lf 1098981670956548156) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 8855148807692109463576) (lf 34638441930791) (lf 34638441930791)) (node (lf 974871) (lf 116009483042852) (lf 974871) (lf 974871)) (node (lf 141303419347153) (lf 8781713109969049321492) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6510092319) (lf 1080971123154092056) (lf 6510092319) (lf 6510092319)) (node (lf 35738356211743) (lf 7822239229252087496734) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305037) (lf 140752454680632) (lf 15101305037) (lf 15101305037)) (node (lf 70926889558125) (lf 1098968476817014820) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 97318121824393) (lf 123158389555296) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893181639) (lf 9371783754641110941742) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 6936777487219280986120) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 801734196321468458) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 882798990016888874) (lf 1597573)) (node (lf 1053937981793255562) (lf 92369580261406) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128107132035269) (lf 918839882200645684) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145191) (lf 8781532959386884407304) (lf 16175145191) (lf 16175145191))) (node (node (lf 900812294652502148) (lf 3424599) (lf 7674692309255023198258) (lf 900812294652502148)) (node (lf 105564995961000) (lf 131953878499386) (lf 105564995961000) (lf 105564995961000)) (node (lf 53331750395977) (lf 8855355999663247949896) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 765693304271880212) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282159239) (lf 11677491246) (lf 1062963868517138494) (lf 12282159239)) (node (lf 94298575369917379513745432) (lf 1143997876691959832) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5973385241) (lf 950357389318963242) (lf 5973385241) (lf 5973385241)) (node (lf 9224480056519836713138) (lf 7674611236765148987428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368103) (lf 92369916493864) (lf 1368103) (lf 1368103)) (node (lf 4362592317) (lf 9371846796239801221150) (lf 4362592317) (lf 4362592317)) (node (lf 1153045214564942032) (lf 6051171642093026263048) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1153061709118619870) (lf 765703199876530214) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 9003056036550084984874) (lf 4630683653)) (node (lf 34637904994347) (lf 100066832859176) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893214411) (lf 7084387493895012302902) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 6936714440123032567822) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863667727) (lf 3228009) (lf 936852081955274808) (lf 43433863667727)) (node (lf 1089971177395601554) (lf 13422788680) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1008921229322191048) (lf 9372026976508780085344) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856913457) (lf 8781442893991406600212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269907) (lf 13691805772) (lf 1269907) (lf 1269907)) (node (lf 103916399583387) (lf 1143997876692549656) (lf 103916399583387) (lf 103916399583387)) (node (lf 761883) (lf 950357389721616432) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 801730897383931940) (lf 16577880247) (lf 16577880247))) (node (node (lf 8486285992611741450374) (lf 139648916504628) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728433) (lf 819747494782468136) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990891) (lf 7674584199774221926408) (lf 1990891) (lf 1990891)) (node (lf 17249067233) (lf 1044926379994841126) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 1044931877552980016) (lf 4764803079)) (node (lf 61026049777679) (lf 112161863598126) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432133) (lf 864793391358541882) (lf 14027432133) (lf 14027432133)) (node (lf 110016824881924623630630988) (lf 6936777490517815869454) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 927837191354310794) (lf 3506545) (lf 1062977062656868408) (lf 927837191354310794)) (node (lf 31339638464533) (lf 139652204838996) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 122605479067668) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 846758097967349780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 17046683715) (lf 1302559) (lf 1302559)) (node (lf 8389107771) (lf 7600842271570151194654) (lf 8389107771) (lf 8389107771)) (node (lf 2056395) (lf 1098994319501459506) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 846766894060372004) (lf 2056315) (lf 2056315))) (node (node (lf 57727649128485) (lf 107215269625920) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115941660810297348) (lf 1080956277868068904) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 765686707604766728) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 8781713119864653971494) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205152082650513412) (lf 3457357) (lf 1098975073886781488) (lf 9740205152082650513412)) (node (lf 1450033) (lf 1015860) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 918839885421969472) (lf 131405666967695) (lf 131405666967695)) (node (lf 110621361578709332567834702) (lf 6493992585651732906004) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14295408787) (lf 3359103) (lf 8781532987974186729532) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 7084306412609045069848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777863) (lf 1004410480049553444) (lf 1777863) (lf 1777863)) (node (lf 141303419314353) (lf 6272640672762163413028) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 319523) (lf 1144021517937393688) (lf 319523) (lf 319523)) (node (lf 69823350956063) (lf 7084387480700872769566) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810637) (lf 1062965523153518652) (lf 1810637) (lf 1810637)) (node (lf 114852675792889672658288700) (lf 8781532974780047196196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128104984289445) (lf 139651063988348) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893165191) (lf 9371810776238875213870) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 936823494652919816) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 93462649569322) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1071950177185021994) (lf 1597575)) (node (lf 4094042155) (lf 102265185058846) (lf 4094042155) (lf 4094042155)) (node (lf 128107668971721) (lf 927851479636181044) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145189) (lf 9002947931467330224136) (lf 16175145189) (lf 16175145189))) (node (node (lf 1269899) (lf 3318163) (lf 936846584397152306) (lf 1269899)) (node (lf 1080969475564880040) (lf 112163071557696) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 101553901350691461298487368) (lf 9371954905720602493000) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9372026984762366017710) (lf 8560054943508725055508) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 31337759285257) (lf 1597492) (lf 1153051255569743934) (lf 31337759285257)) (node (lf 11511056563710483300376) (lf 8264979098121896673304) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 15101272277) (lf 116009885745194) (lf 15101272277) (lf 15101272277)) (node (lf 13724904574675183108148) (lf 9002776810074652622884) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88859811084653856798556166) (lf 1008901984982138926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 70922862583865) (lf 9371900839435329765406) (lf 70922862583865) (lf 70922862583865)) (node (lf 942183) (lf 8707502788712033533960) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 8707628905994274553894) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3178809) (lf 9003083058147849257002) (lf 11074084997)) (node (lf 26941189316623) (lf 112161460944936) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 7379562420672666271798) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 8707601871202370748430) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961593105864873598982) (lf 3195245) (lf 1098981670956531768) (lf 9961593105864873598982)) (node (lf 31339638579237) (lf 123158993305676) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069898653896) (lf 950362884595482632) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084186217) (lf 6936777493816350752788) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10671579275) (lf 14228414548) (lf 10671579275) (lf 10671579275)) (node (lf 846779546229620890) (lf 7600815249972386922526) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1007643) (lf 846773493344731184) (lf 1007643) (lf 1007643)) (node (lf 17249001717) (lf 8707664933691781955620) (lf 17249001717) (lf 17249001717))) (node (node (lf 26940786663461) (lf 100066497888310) (lf 26940786663461) (lf 26940786663461)) (node (lf 140750441906352) (lf 9371783751342576058408) (lf 140750441906352) (lf 140750441906352)) (node (lf 1990819) (lf 9445471630853560107016) (lf 1990819) (lf 1990819)) (node (lf 141304358772929) (lf 7231970444888118886438) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 1153018270220484656) (lf 10134560903)) (node (lf 131403519221931) (lf 131953073193006) (lf 131403519221931) (lf 131403519221931)) (node (lf 15906480325) (lf 9371873833230728282170) (lf 15906480325) (lf 15906480325)) (node (lf 131957302051044) (lf 846754799432466446) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3422724115) (lf 3277173) (lf 1099008059235991608) (lf 3422724115)) (node (lf 64325524299813) (lf 16107143280) (lf 64325524299813) (lf 64325524299813)) (node (lf 8117540287063797563540) (lf 1153044110086504468) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 9002857866071852417044) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86441664369572064459407374) (lf 107212584681496) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 9371729702649489375262) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 122608163455032) (lf 1810525) (lf 1810525)) (node (lf 8523833403) (lf 8707709969688055742500) (lf 8523833403) (lf 8523833403))) (node (node (lf 31339370061833) (lf 1008918479804039244) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377247941) (lf 1008901980485484590) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 8707628889501600137224) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 6936768498711723900970) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001325703) (lf 3440975) (lf 9003056039848619868208) (lf 92919001325703)) (node (lf 35737416622121) (lf 109963377180726) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297862) (lf 9371873836529263165504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361578709332299202606) (lf 738671706910261268) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954846693886673028) (lf 3473791) (lf 8781587031169715273788) (lf 954846693886673028)) (node (lf 135252212596886) (lf 8264898033328603856920) (lf 135252212596886) (lf 135252212596886)) (node (lf 2023635) (lf 1062965521542905892) (lf 2023635) (lf 2023635)) (node (lf 9445818464107210014896) (lf 747687702258040868) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1368227) (lf 837759151492251678) (lf 1368227) (lf 1368227)) (node (lf 34638576082975) (lf 837756400431480862) (lf 34638576082975) (lf 34638576082975)) (node (lf 778271) (lf 1153037515701092412) (lf 778271) (lf 778271)) (node (lf 2089087) (lf 8781587017975575740452) (lf 2089087) (lf 2089087))) (node (node (lf 1044931881915957412) (lf 10200973336) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 40136939708425) (lf 8855446057362144362542) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 846751500897583112) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 1062942977796014122) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 7231970447087142141994) (lf 90119)) (node (lf 1400875) (lf 112160387203096) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 837769590141796404) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 8781496930589865377800) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110512261111941) (lf 3375445) (lf 846774590507515954) (lf 110512261111941)) (node (lf 7583834161) (lf 131953610063926) (lf 7583834161) (lf 7583834161)) (node (lf 1712209) (lf 8855446067257749012544) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 8781388850795878055956) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671562903) (lf 10201096216) (lf 8781713131959281877052) (lf 10671562903)) (node (lf 31339772813337) (lf 837753097467363352) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023623) (lf 1153037514090479652) (lf 2023623) (lf 2023623)) (node (lf 1990771) (lf 8781397866791225835556) (lf 1990771) (lf 1990771))) (node (node (lf 6778429477) (lf 89620801880094) (lf 6778429477) (lf 6778429477)) (node (lf 69823216672799) (lf 7822284265248361283614) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 140751649374270) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634616894) (lf 9003056033251550101540) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597587) (lf 3195187) (lf 9002893906963499352106) (lf 1597587)) (node (lf 4094042149) (lf 116558836432926) (lf 4094042149) (lf 4094042149)) (node (lf 8560226109437932765320) (lf 1008922871206674484) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 9003074032256896827400) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624270987) (lf 3514795) (lf 8781695112063214223410) (lf 13624270987)) (node (lf 92487031319406406334308386) (lf 12885917760) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085573321) (lf 1144026463994871884) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 6567833605142233874452) (lf 1974385) (lf 1974385))) (node (node (lf 118757524684948) (lf 12482797626) (lf 8781713156148537688168) (lf 118757524684948)) (node (lf 34638576115755) (lf 8855355973274968883224) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843417) (lf 1062965521945559082) (lf 1843417) (lf 1843417)) (node (lf 8523800691) (lf 792723698531827748) (lf 8523800691) (lf 8523800691))) (node (node (lf 127005338443943) (lf 102265520603188) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362575921) (lf 6715398561528040243240) (lf 4362575921) (lf 4362575921)) (node (lf 1990885) (lf 8707529810309797806088) (lf 1990885) (lf 1990885)) (node (lf 70927023743041) (lf 8707655927592038826022) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 8560090987698906873904) (lf 11074183301)) (node (lf 25841409253391) (lf 11275305000) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052440094493458500) (lf 8265060179407863906358) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9224444023324234301610) (lf 6936741461720796839950) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 3309935) (lf 936856480001851448) (lf 96217938911367)) (node (lf 64325524299827) (lf 123159127523406) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728707) (lf 1062924286098661384) (lf 1728707) (lf 1728707)) (node (lf 70926084153425) (lf 9445534687845413175316) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12684845205) (lf 16107462768) (lf 12684845205) (lf 12684845205)) (node (lf 1126002723126591642) (lf 9371702681051725103134) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810587) (lf 1062965522348212272) (lf 1810587) (lf 1810587)) (node (lf 17248887001) (lf 882795691481956388) (lf 17248887001) (lf 17248887001))) (node (node (lf 26940786663433) (lf 102265521143866) (lf 26940786663433) (lf 26940786663433)) (node (lf 614467) (lf 7527172394363048755240) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 747672309095251976) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 9445579733737291612198) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 8707709976285125509168) (lf 13355835527)) (node (lf 131403384971431) (lf 12885426228) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806735) (lf 7600959383852160712768) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 8781496933888400261134) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 1044938474622795836) (lf 7748434236364146507923)) (node (lf 1499191) (lf 6715326495137909162008) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 1004399484933111844) (lf 729111) (lf 729111)) (node (lf 141303419347177) (lf 9445669795834234535956) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 999886538786652302) (lf 1008895936929988632) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356244511) (lf 1144001175226843166) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369941) (lf 129757338239032) (lf 8389369941) (lf 8389369941)) (node (lf 16846250171) (lf 1044925280483262500) (lf 16846250171) (lf 16846250171))) (node (node (lf 97318121824421) (lf 1080987066810892384) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172895966150788) (lf 9371765740242601426990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 7674638242969750470664) (lf 16443547813) (lf 16443547813)) (node (lf 3260687) (lf 9445525692740786323498) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 8781496949281563050026) (lf 1138821)) (node (lf 129205167055019) (lf 131951596797976) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107132035271) (lf 864793387331960884) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282128667113555558440) (lf 1062924286098391048) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 900812293645844612) (lf 3490133) (lf 1098976173398360114) (lf 900812293645844612)) (node (lf 132503030849705) (lf 112162668904506) (lf 132503030849705) (lf 132503030849705)) (node (lf 53331750412361) (lf 9372026958916594040896) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507191861423) (lf 8707610881700160389140) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12282159251) (lf 13087522846) (lf 9445831947411052724284) (lf 12282159251)) (node (lf 35737953542185) (lf 954846689523826712) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 1004406082137194534) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 765702100364902436) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026913085091496068) (lf 92369915904040) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 96114251527134608856825886) (lf 9371810767442782191646) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9445746397716005191888) (lf 1099008066416705644) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358985967) (lf 9445795905419894161444) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 9002947950159027896362) (lf 2483101701)) (node (lf 1351139265865973802) (lf 139648580960286) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 1663051) (lf 131949717749812) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 6125057700878335901710) (lf 7449976939) (lf 7449976939))) (node (node (lf 1679493) (lf 3342691) (lf 9445831941913494585394) (lf 1679493)) (node (lf 133603213631667) (lf 116561655005256) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178579145) (lf 9371954912317672259668) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946225) (lf 7674638249566820237332) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 9371954879332323426328) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777817) (lf 1098994318964588586) (lf 1777817) (lf 1777817)) (node (lf 2023655) (lf 8781442902787499622436) (lf 2023655) (lf 2023655))) (node (node (lf 127005875298439) (lf 123158389325876) (lf 127005875298439) (lf 127005875298439)) (node (lf 8657575993) (lf 8855220874082240544808) (lf 8657575993) (lf 8657575993)) (node (lf 1990887) (lf 6936714436824497684488) (lf 1990887) (lf 1990887)) (node (lf 70926889394241) (lf 846767993437749286) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1006706695) (lf 3277119) (lf 846773490995888176) (lf 1006706695)) (node (lf 61026049810447) (lf 102266258800686) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432139) (lf 7527136375461634375738) (lf 14027432139) (lf 14027432139)) (node (lf 8389533805) (lf 6936768483318561112078) (lf 8389533805) (lf 8389533805))) (node (node (lf 783713206178758790) (lf 3441009) (lf 1071971067906097208) (lf 783713206178758790)) (node (lf 33538930286629) (lf 123159530176596) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135043605) (lf 1004392886789505044) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991999184944) (lf 1062930883168108564) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14832607381) (lf 1015875) (lf 14832607381) (lf 14832607381)) (node (lf 68723839311931) (lf 7084333437505344225310) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728715) (lf 116010422566962) (lf 1728715) (lf 1728715)) (node (lf 135256306680024) (lf 1071946878650089508) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 57727112241161) (lf 1080969474624847936) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 8855446054063609479208) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 9445480638052814864392) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 8560226090190170095654) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3490121) (lf 1044931877553029168) (lf 1122313)) (node (lf 8781442908838841073806) (lf 14227767348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 9371846814931498893376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438324303) (lf 8781713106670514438158) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10182981059645083369476) (lf 3473789) (lf 1153024867290300476) (lf 10182981059645083369476)) (node (lf 34638307680295) (lf 9371657641756916432920) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038938879508502) (lf 122606552809508) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347121) (lf 9003074038853966594068) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6510092313) (lf 89620399226904) (lf 6510092313) (lf 6510092313)) (node (lf 69823350956087) (lf 8264961087021922041886) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843421) (lf 116011093704764) (lf 1843421) (lf 1843421)) (node (lf 70926889492541) (lf 1153011673150767140) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 128104984289447) (lf 1144037463741677664) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503794375) (lf 8265006131814288850990) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 7674647250169005228040) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 8707664936990316838954) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 936842186350641194) (lf 1138823)) (node (lf 1053944578863022218) (lf 95668115193886) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455598217) (lf 1080969471201902644) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 8560226073697495678984) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1138699) (lf 3490135) (lf 8707709977384637136946) (lf 1138699)) (node (lf 1080969475564880040) (lf 12483264570) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 62127843418185) (lf 918844283468480584) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452463) (lf 765693304674533396) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253401) (lf 13087653934) (lf 1062977062656868414) (lf 1253401)) (node (lf 11511056563710617616424) (lf 7084369463003828371480) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510288969) (lf 116009885696042) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 8560054952304818077732) (lf 2007157) (lf 2007157))) (node (node (lf 30239724216359) (lf 1144006675268616232) (lf 30239724216359) (lf 30239724216359)) (node (lf 70922862583869) (lf 8855355976573503766558) (lf 70922862583869) (lf 70922862583869)) (node (lf 1153045214564909264) (lf 6272532570977943535624) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 1153061709118554334) (lf 6936741474914936373286) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 8781713122063677227050) (lf 4630814725)) (node (lf 26941189349391) (lf 102265856147496) (lf 26941189349391) (lf 26941189349391)) (node (lf 15772262603) (lf 8264979114614571089974) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 738668408375377934) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961448981879698046982) (lf 3260777) (lf 1044938474622779448) (lf 9961448981879698046982)) (node (lf 1089973376418857106) (lf 139651399532616) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1080978823360118984) (lf 1144037459111149664) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084202577) (lf 9002803822876323872788) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1269899) (lf 13825761358) (lf 1269899) (lf 1269899)) (node (lf 138001394393259) (lf 6715371534432717832222) (lf 138001394393259) (lf 138001394393259)) (node (lf 680011) (lf 122607358115888) (lf 680011) (lf 680011)) (node (lf 17114783975) (lf 6936777502612443775012) (lf 17114783975) (lf 17114783975))) (node (node (lf 8486322021408760414342) (lf 837769597188259894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953551024) (lf 6863008542915004121128) (lf 12953551024) (lf 12953551024)) (node (lf 1925315) (lf 8560027915313891016712) (lf 1925315) (lf 1925315)) (node (lf 17249067201) (lf 1062940778772758566) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 1062946276330897456) (lf 2617368583)) (node (lf 61027123585039) (lf 113261375242286) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832771277) (lf 9371810782835944980538) (lf 14832771277) (lf 14832771277)) (node (lf 132507057873101) (lf 846754799298215950) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 927837191354310790) (lf 3391859) (lf 1071984262045827128) (lf 927837191354310790)) (node (lf 64325255864357) (lf 131956428636256) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 1062972117538930708) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363565) (lf 7231970434992514236436) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080595983) (lf 17047249022) (lf 2080595983) (lf 2080595983)) (node (lf 4362575925) (lf 7822203200455068467230) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 1099000916571226162) (lf 1663131) (lf 1663131)) (node (lf 8523849851) (lf 7231970443788607258660) (lf 8523849851) (lf 8523849851))) (node (node (lf 31338833158153) (lf 1144019869408149568) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 9372026945722454507560) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 7231889363602151653384) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 9445795906519405789222) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869319544422404) (lf 3490125) (lf 8560172052492199690288) (lf 79791760605869319544422404)) (node (lf 3288719401) (lf 17046683700) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 9371864829330008408128) (lf 113813078204559) (lf 113813078204559)) (node (lf 110621361578709332567834670) (lf 6567779561946705330196) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10268876933) (lf 3383707) (lf 9445615774628938547260) (lf 10268876933)) (node (lf 93696104730989123407757334) (lf 7379454317788934766616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023641) (lf 950373881590972452) (lf 2023641) (lf 2023641)) (node (lf 132506789224625) (lf 6494001601647080685604) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 352291) (lf 107212987334686) (lf 352291) (lf 352291)) (node (lf 34638576148527) (lf 7600896314765679738910) (lf 34638576148527) (lf 34638576148527)) (node (lf 794719) (lf 1062952873400983612) (lf 794719) (lf 794719)) (node (lf 114852675792889672121417788) (lf 9002893903664964468772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 128104447385737) (lf 86871619387416) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486430125394151096454) (lf 9371846805035894243374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 1044909887320424456) (lf 16577798375) (lf 16577798375)) (node (lf 3277089) (lf 882798990016839722) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 1098971775351898154) (lf 1204363)) (node (lf 7315267627) (lf 105563719991326) (lf 7315267627) (lf 7315267627)) (node (lf 128107132035209) (lf 1008916274136809524) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 9445669789237164769288) (lf 15638241481) (lf 15638241481))) (node (node (lf 1400971) (lf 3375457) (lf 1062947375842574386) (lf 1400971)) (node (lf 131954281685160) (lf 113262583201856) (lf 131954281685160) (lf 131954281685160)) (node (lf 12396716465226540220488) (lf 1144024264971616328) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8855513644349823500462) (lf 8707628896098669903892) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3825410057) (lf 12215148598) (lf 9003074065242245660740) (lf 3825410057)) (node (lf 1531963) (lf 837753101896597528) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 950367284923760682) (lf 14564368585) (lf 14564368585)) (node (lf 13724936101521842143284) (lf 9445498667844487168036) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 88859811120682653817520134) (lf 1080959579020197934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592305) (lf 1008893186271871006) (lf 4362592305) (lf 4362592305)) (node (lf 942187) (lf 6051198663690790535176) (lf 942187) (lf 942187)) (node (lf 70927023841393) (lf 9002776811174164250662) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13221568645) (lf 3211577) (lf 9445831937515448074282) (lf 13221568645)) (node (lf 61026184060967) (lf 113260972589096) (lf 61026184060967) (lf 61026184060967)) (node (lf 8634004080183119200394) (lf 7527136373262611120182) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 8781388847497343172622) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370723245044522893318) (lf 3162479) (lf 1153024867290284088) (lf 81605370723245044522893318)) (node (lf 31339638579221) (lf 131955086458956) (lf 31339638579221) (lf 31339638579221)) (node (lf 696403) (lf 1004406080123928584) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 801722101693562900) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550660251) (lf 14228676692) (lf 12550660251) (lf 12550660251)) (node (lf 1126003273486450858) (lf 7822176178857304195102) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 104576584825608356753915930) (lf 1004406082808283184) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896681) (lf 9002812838871671652388) (lf 16577896681) (lf 16577896681))) (node (node (lf 31338833174565) (lf 107214598537270) (lf 31338833174565) (lf 31338833174565)) (node (lf 17181450416) (lf 8265006128515753967656) (lf 17181450416) (lf 17181450416)) (node (lf 1597603) (lf 6272640657369000624136) (lf 1597603) (lf 1597603)) (node (lf 17248952545) (lf 7674692302657953431590) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 846773491130138672) (lf 11208302727)) (node (lf 97318524477583) (lf 11677958190) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906611405) (lf 1008908579434659898) (lf 15906611405) (lf 15906611405)) (node (lf 1080994218402152652) (lf 7231970431693979353102) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10134659219) (lf 3252619) (lf 1153051255569743928) (lf 10134659219)) (node (lf 64325524299797) (lf 139654083887216) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406036) (lf 1004393987374891044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074417) (lf 9445579723841686962196) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 87421577519247) (lf 878301993096364056) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953559227) (lf 819741997224329246) (lf 12953559227) (lf 12953559227)) (node (lf 6510321749) (lf 14160478264) (lf 6510321749) (lf 6510321749)) (node (lf 17114816755) (lf 8781496945983028166692) (lf 17114816755) (lf 17114816755))) (node (node (lf 57728186064937) (lf 1080976073842098252) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747289221) (lf 1144009971319865390) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 8781415865796572561416) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 792726997066711082) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187370119) (lf 3457359) (lf 8781713125362212110384) (lf 110511187370119)) (node (lf 62125695688745) (lf 112162400469046) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191291231262545068174) (lf 8265096213702441074752) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 7231862348601457147924) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 3506559) (lf 9445669817824467091516) (lf 1237015)) (node (lf 1107986125593821334) (lf 8855193843688383250456) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728663) (lf 1062972118612672548) (lf 1728663) (lf 1728663)) (node (lf 8892402629997261095088) (lf 7231871364596804927524) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1400995) (lf 864780749256523806) (lf 1400995) (lf 1400995)) (node (lf 69823216705583) (lf 9371783745845017919518) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843423) (lf 1153024867290570812) (lf 1843423) (lf 1843423)) (node (lf 70927023726655) (lf 9002947946860493013028) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 8560081976655523119240) (lf 100065759117336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874309) (lf 1008901982364893230) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 7231970428395444469768) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 1071950177184972842) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p33274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47b63a18e16a3d705cc0df8253033546de0768db504b2372470681bf236d476605291d8a3d308548ea82910cc1479e47187f90311479607682211b69478e2cd81a0a3c3027c05851df82b60e2a8eec1810e1e0ad28edc1810e260ad2433c89d10cd476612d8214a3af467c3fc51d588a6117c2ad51d38efe32428e8c4510ab5473e3bf8676a39b08841168dd91c3203be04f80eea39717dc2e0517b830203b46da821b0452376470c809f22f5472601988ae87cf177c0768db5005600dc0198e111b4a0f2426c83e6a38f06fc6fa51c58a3e14328e1cde703a237d28e0c6d50c5546fe03581b6a37b180428647538136033a3a5c74b09ee1d4a8ddc821116b237c45a41438c6a19720a0c143028200a23e3c8050f8e20f418b51b98c66386a8d9c26500ca08542d681b8a30b18ec32e471f82ea0bac15341938bc61972076cdf501da379c3e785e31c32087c6ec85a502f6027c10b8e0d230a37bc18f85e71c3a062c0dd819323660e64174871ea36f08c40ba82ed033606642f880571c3609a46cd51b58d6a182a8d9c1790e120a9c1748e0ca363190c2ad5193a3260a2a8d7c4cd099e38448d6c3c907cf11741f345d18786174426783d6a26305ec89851ab91c620920c8c17b032146a61e483e6a34f17d431551a580ca06d28d1c1b10366005c2d68218831b05ec0c6517582f645d28d0c0e12319467e47188048f9305ec2f380430321064e3e48def032637d23f5c7eb100922be0a58da48f9b1f3440447d38b421f4c457419382f60afc1608da5032638723fbc8c50fed064e02385e703251f260768de702f61f246d2804701c2064c2d385e3056e38648c2c21f045646146ec519d8cb6466e31b86390ab5053e0a7855aa3272014471881c835f170401481af0b8200a439d9181822a0c028bdc33101dd1fae3e388b10c151f266fa82d90fd503b60bd8df52302369407682d90f912056472881481db03b48b0c1e70315063e0f3817b04b2375c0c785a30b4a464a6ebc00d001e06d42d68214831705ec021818a8f9338742f387c891b703741524843848a210c6ec48d98dde197245bc17b001e064a421c23104a609448bd47ef82f6064a076c0ed0fd738743e8c5e70f9f05ec3e4c04303251c7e18b882511c620f2076cdc901da37d41768e0c86330f2402585e907c50a5e1e4804b0bd20f92077c63b042d03b66e491811b4a03b40dd81f51c2e171c2f780ef099a133c70883c9009617a41f283f90c1e22dc3e78841063103be6e4817b01de3844025916081df03b40fa8e170bde171c0dd81752302369401a82970d4e182c45888b30f8e1f2440287eb085a00240774297a302369401a83cf078603b40fa8e170bde171c0dd8175052e1f1c402819b063220fc42087c90f9e218446d88b707aa1c7c3e8860a86330c646fa47d18fa2193c70c47d18bc6197431a863b1bad0a5e1e185c710be22c446c83d70c161c7c220829681db46046d28df5231238441e185d1006a133c8cc8e170bde07348cd871f01da20143e3885f11620f5c30584410d4e0a5e32686611c3103b66fa81cd0bde05d46d2819b085a08c400482970d4e182c45987c90fd644d407642979b4a37d414b8391062e44d442180ed0fa21fba8cdc1cd0bde05d446c88db0f8e1f24402883f1166066c18b860b04620e443538296a33305ec2ee818c9027238c4094319a26a0c628c0c17b008e460470c85e30325465640388e5104d46068c091951bb1465e291812aa32b052c1128e00a30305ec02381930bba385c899818b1bea027c8c0821504ba0a3c1468e1b1c1a1aa41cd8c16a32706d400b8214a32313e4180518f8ae6137a431c8df10c5463638782b6a31705ec0c5518982f6012c2f4818ea30f237c3fe51838c8a02ac10b5181a30236948c18df4a30b0cc4700518385a20afc16c8e011bde387419885e70e1e0adc0088192a303011c0c985a70bce37d470e82d3058238046f7833101c20ada8bfcda51b6a0b546fa517d8c76198a456c7cd115a16828bdcd9b1c3602948bcc641042945d615882b30022169c0c946658ad614742c846618cc2169433247f382ee015c123819c81af23dc3f940d581aa005c06b4aad955a45d424b848915912ab68ba8ab3091a2ab28bbc181026a04e415b517595722afc2488aaaa2e7014c2f7819c9c2b02ac2ad4dd79bae092470d83ff1c29375e6ec83ff1bad45c62bf84c50a3a14328b7c57f0a4e1efc2c9516d8afe128c21a847e883316048a8440d88321034286516b8c8608528b4d15f0d35459e3b387650b81459609e8028885b17bc0cf4427885a13d4213516382f645862f48192a2bf18fc31e855aa2bb10ec2ad863d0909456e09a813700514566296812a91132284309c8eb1111184630985990c21455e47588a0a2ab10f424251538b020fb421a84a108fd45461f68482a29f0fb42bf84a708fd45363b18796a29710d423051498ec61c4c15b4dc19b82378c0e68de88d47190410c46a18d4616b435051478a5e04aa8a2c7f5114e23fa096c211042a04e432186450ab5048e09684f902450cfe19a80a9042d0cf619f85590679450e2f686330cf14506086813b02cd44fe09f8160a27b0c0c1b182a305e944ee151834b05c944e635986ad220144de0998160a26b369408d8df4813b0274050855aa26716e42d29131808e064a897c0e10569) (ReplayFast.packedGroup 6 0x386e2b785929c330fb421548e991d623a2445c88b0eea23844764e1785460b92706c56f0f86164a6fac52f1b3537be470888a9bcf044c89f4dd98af61d5c3d188290f0e372647488eb11f136963b1872d0b061edc3ca4d9b820e049a661d15711d1330639685830c2a17043b0867f0f25236e0858126915f1314391915f0b811fd645387f4908723dc429482b82161ce417e48298f46209e3ab8774904b041c89f46658afe199240cc5210e99205e09e81609013147c2b984dc900b15c41ec84dc8ffb10f48a74709813e099c8bc4601900a238c3ea433f8ec60ac639c8794855705f430091be81cb1cbc8de40dd8b6a16e407282b6800b0ac46f780ed1b6a05cc6608cc3000a379c3fe821b0452089c6ec8e191c0205fc31d80ef067e0cdc8ea814b1b4a00cc16480dd1012205c0c487f911c62094155870911ba387240bccc3198200146f380ed1b6a08a470c821b1bb2089c700817f0c760cfc077833723aa170c3314809800a470a3fece0d056237bc1938dd902fe0c7c0028de701da36d407782291c3110b632083e782fe46ba002ce0d04620ac46f780ed1b6a05cc1f38e1d0596174c384842d064e376412d825904ba366c6e48e1b00ae0bbc2f881a1100a201c47188e50ff2209c1548005238e0622216c2b11bde0f9c70e870901da36d41658e0d046205cc2168dd90ffa372412f88091b360264105881711be20a442182a68ffb10b46ec82b11bde0f9c70e870901da36d41658e0d046205cc17782a71056231440588190ffa366c1318e1b0c6617c48e447fd8132015c8f1820a885b0ac46f783e71c3a1c240768db505963834118817304b6096412e8d9b1b92386c17780570be20a9c8ca81a087cf03b46da842d07ce170c2e785cb1c32385c37591851bb203b46da842d07ce172c70b85cf1c3247948e68e00885b18b42168e1b0ffa38642cfc5df0db61972216c2b11bde3834316862f1c32177c216831f0642380432e829106c110b611880ed1b6a05cc4048dc90b360ac46f78e0d05de18cc6ec825b1b36015c0d0880711ca209c2cf842c9013096413091b91bb10f9e70682b11bde0f9c404884385d237d2404ce0d04620ac46f780ed1b6a05cc4218e1b04ba09841318dd91b92366c19380570132082c40b88df1012471c0cc48438b3a383411882b11bde03b46da81730be2372412c825f1bb2366c19380990416205c46f8829085b45ec15343e787ce38643fe842d1c351ff60768db504ba088c6ec442d87ce38647068231056237bc0768db502e610b447288270446376412d82591b36372402b82ef0342202446f88c30ffa387c421831f064248247004843856237bc70682591b920bbc0768db502e608b4700884311b622ba421c0ed029645fa216c3e71c32383411888c1085a387c3fec77f0d5619da216d1ed11660f9c70c86a901da36d48f5860a87cf383411882b11bde03b46da817307ce177c4218e1723be38042168dd9064e47a46e4825f1b360264105881711be1ff48db91eb83b237d28dbc2b11bde03b46da8173236d47a670682b11bde210c70b83e723be380411880ed1b6a05cc17781c30336201447187f9236f46dc0c4442d9c1a08c41588def01da36d40b9825b04b2097431d8d9b1b92386c32e805705de070c35386ef085a387c8f3c8090efe237c4618676a3bf38341588def01da36d40b982c30442376412d82591b36372402b82ef038610b48eb818890870f9c7068231056237bc0768db502e61bac8e68e0106420b0c1108dd904b609646cd8dc900ae0bbc0d088051012238c46f87f9109a062442181bb053d473637585df0cba18dc3308cc1198605248ea51c98342001c10551c381da470c6da51b7859222ba8bdc2bd1be90ac61588de701da36d4113917b1c0146be04f8216a26b0bb42f891ea9c2317ec90648dd8bbe198a054c0a90ab50ac646e82b11c1a03b46da8cc1198604e489a8e01045a088470c8dd90676475470851359bea03b46da814b226a048c6d2839b05aa2c22708c2b11bea06040768db502e60cc404f8e0101620b3c116802b008a3864708863b0baa085412c91b71b9220140df91e691bb0ac40c080ed1b6a330466188dd1bb20cc419c833b013e38041168e190c7647a246ec2b101da36d4110835f1c01210e1c891de8e3b14ac28642b18302484490480ed0302481470688430402480c70c8e0d1bea387c1ce9201240a210c70b81bb01da36d42e591c90ff6239441f831705ce1ffc46288dd2402060415982b10b4e1c1c387801101c238746d291af0e3947260768db502e647240c44843837648046fa818101da36d40f78dc905da210c90391cd1c02482470f839d23e947360c091cca40b48149055211a39a3802902cdf501da36d40ec8e171982330c9028e190dd6175c32e86610b6a18e431b857522ee156a907c5b50cb9482e9059201030247347008af1029644d2906c0650371473607691cd1b69482e0c0812301c20ac48a3c10b228d48261da8360a40f05cc41e884111c6231440287ff033606642cc8001031148160768db51bea06040df8dc9240703b46da82231bb2096404f8210a40337d40768db505aa0b5c6d28e1d234306048d051ff84be17ec0f791a4a3fb03848fdc181056147e65228a430f56291a8fbc5f50d3947d618b8df4a3e715ac26f51f18e6247be29586290e9d)) (q (ReplayFast.packedGroup 6 0x4a4e1f5846ea523149c935c56f0b21484e8af869ea3671ce43ca51a38bb60f8a8c0c1a9230145ce2188468a2c71cc40dc515d8cd60e143c5513b83460be26ebc629084d33063ab91de91ef1cc43a748eb87da108a472c03b007e1372471c11511c3018428648df87ba136a46bc5df0bc21d24469c507084523260878028915f1c8445748178226205a096c17f02590bde39482f6918b1ecc66048bf8b02457245ec04322c522ee181913a91570b7c93548a98952484a453c17f234521760bf91b28af318dc32e42a9839e45ca153c17f1bad06660ba819882f305e415442a582f20a9a105c179054906760ba819c834305d40d0419b82ea066a0bbc17704150f4e1e183d287ab0f0c1ea43d787860f5a235c57908d5135625f84d489a312fc268458b8aee162a3c3c57b0f0d05762be815c8f1315ec3c447858af61e123c6c57b0f1911be2bc846e88d315e4234446d8af211b20c4c1730311212e42e884a906721744194893914e224a437c8a710dd002e46f800a8fb3237c3ec489791ca225a430c8e510c11fee47287fa913b239445e487591a621d240dc8d310352046469881089df2384277482f91c220ba385c8eb0e152256475889490e723ac439453f91ee14fa422c8f71089214642888c89137214445d488590a22212434c85110d1220e44e88828fd322743f447dd913a1f72427c8c5109d210646288408fdb23143f645a191c6168244cc8e3117d1f8647187e08e17235c38545a19152168244bc8ab0b4114fe44c853e912b226c29f44ef912a13ba449c89709dd1f2e44984ee80171f2c005528f8bde067e0ba819ea44715dc911528d803e0ada945c1332513041c0b0478b8af61e2a930c52f24c1454625491509013131440445d1806a1742708c17d1c2147660bf91d8a34b05f48d2470982fe1c228c6c181231945ae0bf916aa29b160c8a651558b0245528a4c18122911a8e0bf86a287cb0f241f2471589921c52073c4cb01cd06de0be81b6837305f40dc421182fe08422cac57f0b2916462bf85908b1f15fc2c741b582fa06d20d9c17d036506c60be81b089c3131427044dd898a137221fc3cd087d0f861e483e087c70f241f1447f8b0211fa2cbc57f0b2d0fde1e583f6843305fc10c421382fe084a10bc17f042d08560bf821489031604240447d8b0211f2241c581090512162c084848f37160c3cd47938b061e4a3cbc5830f2d36d60768db4856f060415b42b983020ae215ac18105690ace0c082b2a25f060489741658b0a05920b0c58502c11e562c187948f33160c3cc48cf8a4a233a077c17f01dd47fe0be91fea30705fc8c151418b0a4502943c0291c3a041409245938ade15fc2928592a50b1e7470d52838afe149c2c9528180b6022c00780d0a4ff04cc08981678b0a059a89bc585226d49f62a28152a4f70fbc2865279893219348925277803203f293ac13f02c716140b152718b0649c2939c039011549c60899136a4df142c093526d8b020fb4286526b85b20b847a1526588261432467c57f24c912ce2bf852b0f7e12ca436c8cf10d921de4538876a4d3223c4785267821604a2259c4b30b2d49962b684ad0b2120962bf88249087210c1d951518d1e454247ac8f70af623d43c352638eba15ec1bd87290f0d498639887508563161415851518b0a03348a844d3897e134a92fc431089549762bf8592a4b70fac20548cf91c2233a92cc7510bf2143292bc72d0e9949562eb85c0867f160c19f525383c636f2909c3ed242549462848124911f229c447524f8afe14a42c9487991ee21e28dcc17f23710bde1c282f6a49b46dc4654805898a2012468c8d311a1492e27c850b0e99492639786150e91491e2c188249b833e940f18dc085ef065c17b524589521062921c8e910a949062c28113027e059a91fc2910771104621a855a85f7104428642f985f2142c17d523d86a61dd291dc0f92473042c2918126a46f15142a383409bcf16146f3523588ea0352919c52d024d211e4758846a4631d5c8bf522f807202c241ac8f7106946562b991948d271a4c915522d813600a2448c8f7112213ba915c7330e6e17028c7c4c5231d216e42e885aa45323f443fc8d310fd45ee8b3917aa3bf15ec1c491dea44f0d7c1db52258266471a911c5170936162a910c4c90ab545ee1a08343055e45ea90fc5fb0c55487604e8028a43703040144e1b8afe149c70d52198e621d3289fc585227d205e2c2881700b6059240bc585238e205c09d8028a3e713148f9521785ea20de47088368fe323843f852158e5e1cac2e04843908623d2909c68b08f948462c187950ab20582906c583226d482e3b0875f0b8148262eb862aa40b093c83452038b061d8c3cd44df898a137a900c5d70cb9136e26284da914b229c45240958b061a343cc40938126003404a4cc18c3a33028e0c5f50bae47028fac6930d2e17028f6c5d90e4947ae3ac834f0ee947a61519092a3cb19fc34285c0a3c714bc09351df8cd61e228e6c30705e94726095809b00b638728e3c585022605828e1c52f11b546fe2b781529077217441d482986b220a28dec52b0c461d42706c57f0a4e38328dcc63b042946de47b88f4a35f15ec394836f0f0d465607c8152a2ff15ec39483870f0d45ee10785c0a2f314d43ba51578c461c0a8a7c3772141387e394836f1bb1387607b80f30051) (q (ReplayFast.packedGroup 6 0x50ae15e82bf1d0149e693c82d5057e3cf293ccf4d05924232869c6350cb53e063d592789dcf3b9c7c082d521a51a1e34383f308f950a62b88435094a19641ee8460a84f106c2ed803f07c92236289888ca84b175c2ef8748a847145c247858aa843145ca0fc5630b154d163ae9344a83b01949f252f7892619a4271878509ca13ac2c592f708d1138e47e88ff10fe229423484e30b15506e0cb83851f61506612e8214a82f03e426e54158c824d6aa09c68b096a1c12a08c3f907a5503e23f869ea81b038415c540b838607247925409a812502c7b4822b1ea9502e113822921d150267939071045a417a2c7c4a30b1d501e5498a0102d62872a02c37906ee2d22a01d04120a20c9c7ed53f984124fe2a00cf1d1f1a087c79853ff85963bca5eecbdd041230429fec64104254fee041807d00514fe613b8f0a9fb307cc8c54f0d9e1a3f64824821b1e793f6610f82231e413c367f78fd904523c329fbd3f727f23cfc16c8e76a7f30b5c16a8ec4a7ef423c75d82e11e694fd62f1818ca7e715ac28e925ca7e3283c24c8a06a57704fc1a0833d2576058a9f7c7970f321cdc90553ed8c4e4dc29f5c5610b154fa62b084990b15032606480c300514f9e023804b09b94f960dc87370bfa1e6a9f1c57309b5308e327865118454e169c288a0a7c315cc9cd53df8d324532916c13b226e04cc07d8111245a058a9eec53908d14f6e15987130e221e5290dc13b27a244dc099816301f6044490d45478a8a151c1a153d9887a00a2402c51f10094f5e28f842aa7ab010402284dca5cb0d0c972833c83ff175c0ff5165827605940b1811122c94f4e9158798a7a315cc89b813b026613e4088816309ba026c0228028a79f010c9be47758eb21dd29e6c09b01a54f2e90586938f2a1a4c3cb53c986be0ef29e3c7630f761e529e2c89b10054f0e099857502a54f0624988f4a77f1d7447a53bd8aaa11829ddc4f90a1210a29dcc2291e254ede1a89094827704ec0868160a76b0b1c17a532fa65e0f4a9d9c10d227d4ec60998152a75f183403a93ad8fba22e29d5c47509714ea6218846ca74f15543cb529d82224a723dec7bd274a4974908c4f709f248429d2c5470a8a4b5c3ca53a380724b329d0c7590c9a1dda9cfc0cd02c54e7609a8152a73704e41af8152911b15941e8888ca7330ddc10490209063084410b82690ec21e6a172c4d510620b929cbc2a318bd4e5632987769fdb20c470b4c5f86ee08247f64b1f96fa2c7c0b58c5ea727086c114822720194e46110822320cd49de0069276a71f011c9c6c5e70fdd4e2e9c5938d07120dfc5b4538d96960e045f0538ba7120dec1c38b4ca7130e0c1bb838516fd1076007801f01f9103e20e840f0a1917de2fc85f70a194e1e2af84d4a70b21cc225538385462a129c0c16b13f94dfe11082271fcd23d647a858aa6fb178c3f7537b87a2134a934d269104d4de6452858aa6ef1c3c8975375868245ac19e4595895616529b9c04101f920ee41d89009063223c4184e1786a6385a90bc729242e23ea9b8c3ed095210aa9b7c0890216456299dc13926750f6e1ed80fb10114db6398934e91eb23d444f44238a56188c211536b855e1c929b4c00f01194d9e2939218a547144c951536590c220fa42ec0a510b94d8e30282750da54d8631484bca6bf19041338214832718ec0c9535d857e0cb29adc09f04294d6634784a509014d5e02f9272a6ab007c00880b0a6a70f342ad53518d1a45329a7c7c123794d36345847ca6971c6c91e53498d321e629a3c5f524154d161bf92c6a687482c3c95341851a068c0fe533f8bbe18d42e052578f6e495a91ec75924794cf639c869526654cee3b18340a67318a43a85337841e0d0a99ac5750ab54cce9058794a663074c82e532f90d2200a996c529264d4cae34a86910b814ca62f083e2827b04f40618166a64f15bc92e532580724b62446c4d1111a1132991c7590a7d4c860819231263f1ca498ec4ef11f54c6e196884b909623ca98cc109011d4c5e1f6847ca62b042c095531380fa042409252fd80fa042497e5311808a0f82987c52f24de4c22986c045261717941f253098a5e4c1e3128750818f18943a540c18182031c01453058aea456c0a9514b894a452a981c7b30e5a1d4238ac2af0e294c06394929aa5ff18842e052fd8a5e04a22f4c5e923514bee0838164a5f3142c09552f790fe228a97ac10702554bce29c844aa50f042494352f187da12e2977d1b710f21d5c334878509d611ba976c05f03f94bae262855b09ba011422892bca5d3199c3c252e7808a0f8a972c713225d4b8e9348770a5c321cc22652df8af60404394889311fe1e1296ec46924521e1296dc0c902c94b6604d80b0a5af142c0b052d589524ad2969c56701d61c6c26a52d1807e0232967c0b302cd4b3602d808ca5971d8c3ca52c988b202c2963c66b0f114b1621492c38a0e1d42960c5390f094afe1068342a57b0274058468188761a0423e52bb8ece476295cc03b01194ade01c80b1002e023223cd15f08f210fa95ac3ed08fd4ace0568028a5630fac23552af8bbe1d3a956c5df0cb94aae21b855aa553142423f52a78a4e1efc2cb48c9822a2322952c5270f7e163a951c3d109a61114446c87511194a86237929fa4521e2294ec10d00514a6e3ab8786a53317941f152978f3a1d2a94ac43508f9) (ReplayFast.packedGroup 6 0x2acaa73c52329cd5466104832e9b0b0e049df4be797ce3612a6fc0f92a1623940924c3b86da0d9c61d5469a8d2537c5bf52438766490c3b95517801a003c06752f3919623348db88730f0e14cc97940f581ea03ec01455158ca2194c631536383f64d8c1005513a6e6054a7f7cf2d19823f8271ece651c7a088472543259fde406c84f832521d13fbea89900d06423fbaa89c3270646425aa88c2170b4a1fbaa87c3cb098e1432a86c2610f35542ea0b85232532539a943c4f9250d542612c8300a8035004a848229043640e2a84d08104463f92073c10501cd541e27884ff024d49be27b926eaa0b04240365503830205f417f550189fa132415b82fea9ff3b5487184cf21d953f687490e308864392928c4f524a153eea7d83a507360eac82f54fba9f641441d390b0a9f70e7c1ca904ea9bf0d9ca6f54e98ae6148ca7454f980b653de01c808ea9eb05b451654f3944e05b456754f194e253be0b68a18a9db12642468ac680f723e4423832c80f301e4000807aa6471a3c98b51558cd21e2c91493a8931304c4991497b818a45524bcc97912f600a24c3c987131200a2a75c10900fe0492a74d41729ce17949ea83e2a9cf03e48c7434d869a539614383b28e671ce439982b4a9c714942538590a9c313d42c8537b8aca4dea06fc11101be00a2a6fc36306d22dcaa6ec9f728cf05b4506546582fa519a97bc7a525ed4e862b493a09063029441852ef8f3e4bba23cc54308f1235e2eb88d6a8730dbca324bed87122fb28aec72922b94e4616c94389983086c9c8470b8f3e3302261c4c30e15535e2c194d6a937157ca4d44d98bca1362195c75706554d5e0f693568b1f15b42c754198c8250627ecc03d1fb14d9e3e19366a5a7145496948a98b0622a2388c7110b6a16bc34f87130f35536e083913ea92f1474a4b508b8216422a9eec66927ba1e229ecc48309020fd49ec54d9a446126c45188d10da51cde39b8733241647943cb51c5898a471223cc0a708f1535e26383cb0a5e1cb428654d5869e4e82a69d4d329aa0b4c16e8f4ca9ab42e488482d71eb9278685c82c12211277e4ef89e10ca227caa69d0dd1f1a0b3c88454d185464fda445c71b11154de69bc88f09117222c26a54cf8a424f8a4efc6530c9e277aa66c35f2675532ea0b85bb0b521c92a0bc573282d532628e856b09b5531e39687b7287553163b4855aa9871c94a60c52f24ad52fe9fb8ed1057a3a22a5ec69d090952ee0f98190a97325140b5890884070a4c3128202a96f52d47fe82291fb552d610d822320ad52ce14983c0a82f148ca0b54b1879a0f2c9a6442387920f2c21154a783ea4662a51d4a7294552be29094ad8ae61372a55c52109b9529e3d594a6a95314bc26383cb0e62042c28654a792a21702a52c7310f31528e4a285c0a94309ec7f0549f84460f9c7f9486d8922496c43686d2a93b1ecc3cb50d3a1a6196c31b8792a93714442c552e38ace4b8c26a5499895223aaa4bc56b09b914f60d1830089b313641f2432b8f4646ba194c32b0a7a0ca297fc61b25fd1dee2fa863d0b811dce3b985330ef5525632786d0a86302943209430a78b0f942304c6598ca34fa9c5c00d002e02c267dccfb2716089c1168d48a717339c1158cfea35b2f1459c838717711a2602285e123591a0e34486830b814e260b58a12999b2a641bc8a8a97cf056c66649a38b0616149c58be7278a4e241be8c3a81b316042c2800d001e03624d0c9a1134617029e2c5830b0a2f9c9c4938b16e534a604f91b8868b06040bf83449a3734a468d82231af134a6110822d1a51358e0df8cf2855305d41544d11a78a182a686c17f042e16dc0144cfb9af234fc1148cf299bf343466f8cfb037e344266fc1cd03b2337a686cd0d1ac6070c6775493813e0842a48c5fb036507de2ee81f7007a0642a3fc1f128fd523e44c88b0a91b07e437b829ea917160c2bf86ef0f8932e665c87a9196552262338ac898cb32fc0e98cf298731414279812696fb160c2c29489187231941c38b7ca913160c2c29489189a0de45d2548987020dec5b854878bf606daa42c05f00b609baa41d461171d52061c08c34a8ff17ec02f81b6a8fb17f40d9547980ca06c2602d479180951ee5ae866916a951e63d0879f17f92fb61ba838717c52f9e2c1858527162d745f68be6a8ef119c8a154758f5e1e8c6004bf597de1e845fa547399e634fc0de8d0ea8e300ec04754678bf6519aa37c05f036951b602f81b0a8d717ec0da5365a6ca0c728ebd1d728a551a61ba836f06d22da2a33c1b5003a1702a32c38706f62dd2a31c053289951861bc8c56a8bf17f40da545d85da066a65bc7b10f4e1eb465b545b80a6067aa2cc5810b0a026ca2154578d6a51562f6860ca8a7015c12a944c97db0de45f654518e161f2aa27c11f00e551362f8819ca717160c2c2938aa897026c0685449833a511e30694459136203aa21c05b01a1510650a943f948605ac4fc543d8bfa46926a2cd451ac634dc0ea8ceea87714bc3a8543985a20b547b04d45a87235140ec8ce6a87307440ef8cfa812314ac2978090a86f02941328214a86b01ac032847ea86718ec8ec543184d20852a17c075285b21a43ef4ebba85a3aec16d8f34a85b0b141618e78a85719cc3c4508b8a52049a760cec11d9a3d24164908a9e430b5415f8f209d8350ac76082d51e75)))) (q (q (ReplayFast.packedGroup 6 0x11b427592c0ac8b1d8c3c9564381d60f52b20c011001e0cc4b1fc2170b6a0adab1ec40707a53b467648ed105ba39e2b1dc5270f6a4972b1cc72d0f664c226ecc88b09ca3762b1bc645042958d609583b700be07b40da4817821645640428816ac67149c3da9326ac6304e40569374aa072fcc3d58bf09963042c398950298bb454caf2826b0601186630f861924153146628838106ce31f2628cc5106ea3172641cc830f521ebc6584c8399061e846424c6d98da1e843d78c6ea8d3158c3d595cc91bf1c8c29088de987730eca3454d58f5a535223cc55708f1235e29588d6a70f14449c355f58a2257d238ac7350e294dee289937aa9d714b4a7552e18aca4b82975c57325d54c862bd9320a6671ce499954d58ad253528c8d1910ea158be39687b7012958b60d1810ea6bb0d449ae562b8e1e1c92974c3e909d64ba424252c389ea4b0a64fc53d060206ac0474c6d98da1ea464f562986220c1c62156278d1a5272b12c4932b4d588e2f38724ac43181ca6c560f86ba583ab0fc71b2b7d58762b185111115586e97f8204ac33177c39256178ee20b4c3bb56158eae1ddab09c4cb09920ad25efc37106ea2f7a9eec78b09d64f72619c6150b8130c66188c910f56323a618c7a50f423232617c7a116452cce5998c330f5630c2599c7a50f4230ba186c30d16661eac59a430d8f4a1e8459842f7861a0bdab08d15304c65792a9ac4352a69583e3278776ac1b0e24a15560b803a008c1e580cf08fd56562459594abdb57b48bd560980864782b03c37d186938563b181390b060d0c70a941509fa480a9a9c4c726a558162b18776ac07456c2ad55fbabf62a6a808d1092022087c8355601891e2a7aaffc10b05f957f61a88c54abf7126c55255f98ac6209aafbc4350901219666187768fdb1fb443255f58abe1342ad9c4352b661212ae6c7590c9e5732a82c1a52a0950a62628581086a129434394288823160420843df87be13729acc43526b157ce1be8379149957c622c845308f954b6062952cabdf50bc1e955ed835a09c2af5c60d07a657a643088b2abcf227c9f555e5886a128498b5599815a033aa14d4292b3148862e0916724414d3621a84a52699487627f8109243945168a2815c89c7158427155e381f2048a97cc4f725f14afe0a092bf005157861c48bee8e6f1cdc3ca434582720d12a30d48128c23112989c523262613741ef80288a6300bc2e7818889b314c42344049809213625f0c36d17c1577e428880e98770dd461d55dd838e518aaedc18102fe0cf2aecc0472a79575e03281b6abab17842ef84daaba716b432e432f82621d6419755d18ace222a197c37d04120d54327832f10961ddaae7c5b90cb956fe1ae95beab9b0d543bb558d8ace5632ae5c1851e85572602d8028ab8f093c0bb55c5805e06228b6c3f522d9570e22a931097c30dc45f044b18ada12c42c855c185060a1c52255bf8c9e1dcaadec065019d563e222958f0ee116562ca868b0956150c2a2847d0a0e1e4aaddc1a32b731ce418055b793f60a0450755b58272465295cd277257156ce27d855aab630f64213557f900a02b4abf54e18ada128ca709294ab5f128c2c8557f87b655fc07a55ad8b82195cad5c437041e191aad4ca0509222822ad3c2872929569646888eea9030e1ca4055a3869e2992ad0c7392405567e1418a42ab3b15a41ad9394a9bf15cc29194deab3710bc44a443f8c8a10faaccd1670ab5565e6c5855aa3e714748f9559589d645caac9c04508494a6628e93d52531564639c80948b2b1ee42ca558f879e1c5ca64558d81d6222aac5c27b14a1562610d8f62ab0f1d5c3ac8c569c2b385409655298ad254a2ac2c37506da312aac1c37506e23002ac0c37106da2f92abfc8c9089955f685e82db1ea13aee75d8f43210e0b24764531ba63648f2abdcf8321aa06fc7e954c58b7616dc1e694c4aaf30f3421e8e1c9c2307ec7088204a97b16c41e585b7079a52f2abbc00d01611b8624286e108fd55d604d9570aae7042c180557180b6033a6adc30105f21cd415b45e99a1233741648d5a8097012c2f4556f8b4a169c3b4556d81c20adaab5c3f5096d0c669c78319299106c60d881b300d2039294cc51d23e64a64a4b43e3882e23941f151c5828a156a226c3f1238911262248531089926266d38988a34710548d15569851a0edaab3c1392acb1d8c1a15563864a501aab0c4f709f20bf2aafc70d0ed155761f88081085133366668381070e29e2aadc05b0115369e08d811f1b4d043e17c8301021e0adaaacc1ab0601555e82b90d50d6a436aaaac5472735554e2f280452351554693c8ecf1d0a553e15e8ec2aa9b13cc2ad554b8b06460c04f855b0ec2085aaa4c1a304d9551e2ef85e109c155162d385b50cb5262676781191bf115f62be898889c710c4245867309c61e2aaa1c63b0425550624593eaaa7f1eec9a8553d8bce0642a9dd53b07020e245f5553b98c20df46005539816a2b1aa9bd0131fce089c78f553587ea1212a99c5730ab554c67ec8f62aa5f1eec1de552d819600a2976d2ed040954a63ac9528aa5713dc8c852eda5da0232a09d4130df954a61aa9394aa4f122c562532389524c8aa92c133226e058c04d80dea5e310a49788426aa471d5c47a552180720edc18081ed2a3f017c047551d890212141f684bcaa3706147ae4ab3892a) (ReplayFast.packedGroup 6 0x2aec9cf9526955f0bec550835f05e92a4617a91c91bce289a40bc8f9108e4a922cbc517092a54a4207ccc327d50bd654882fb154229bc17a92c715a2317c2078acf15a60d4c2b182fb15423eac56a810b0e620bf415094690f4a1d7449f893d11ce23c442288a524462abc40b8a2702620e04196440f8a5e042c398857f26ce1f0c845924f0b2e50ec8a391a10a82103c2ec85f705fe07c43154c5f85ea0bec5508a0b244a383462f8a26a9cb1edc3cc92570f2a1d4434b85d924154b1e17d8aa10f823f2c96354d5811e04a2963c2f5258e489451352c785f62a843e082f50e624724505810b2caa50ec98486150c3a1c9438782ff036a017c8a34fcb85220efa17ac2f5258e3f2c51352c785ea2a0c53782fb15425abc548837902622a4417d8aa11f562b543ae92c7106201ea963ca9106a62b4a17ac2f5144e282c8e4c7bd18bf05ac56747bd85f6383455042f59506282c0808a6f060e2a4415182fb15421ef456a837b0e520bd441b88fb24c65abc418c7a115a51ef65488a6f15060bec55082a3127e24f490687bd15a613e4285810d2c962b3c8fd87b70f2a1e643af883118be2964b1791f515a2509432787ab215901ee151807b24c53f2e49f893d020e059429791c923c5361e6c381b11f954a963ac83552a314a4e86283b520a114ee3ab92c685f70beca7982fb159e2b4c3d7816f1416041c912913f0a762a42562c2b10ab2471a17dc56f15a658cc56a87570f46535451383750a4e0bec52c92a511fa21fc468942b15a20a043358591090e1b443268abb095a128c5578ac5016a4a4aa15c56f22dd4a968ef942b15a22b1425592a485f715bc569963315aa1e8ca6a8a2706ea0bec54192311202216c8b78ad114de0d6418194e485f7535451382fb2cba042cb4e4d5fac1e2b4217dc7310a4e15bca6a8a272c662b541ba857f148205a42c88a0b0216470c8a38a6f060203dc18781ab011e357c17d56aba5561702a6ad4d515225aac6f38a82ad57149cb558ad32d5a0d6453756adac662b541b78ad30f464c04480885b2d5a282c18594e4ad5b5354a6d8a90a9ab535456956ab95a21efc99356a580d606d2a6ad63315aa1e8c912853aa66723143af949c8a772a0c1b196ab15aa1ca498088fb106e14ec50581012d4914ee54183632d562b5498088fd10fe23e4474884726660d3c3ac932d24d61efc2438ad129aa2aec46784a3155e2b1433483eb08d214ec19682a314dd5aaeb199333959e05bc5058a6f15062b3c18182a30ac61ebc1b1834f0eb25aac56a930111f2240442388e910b60ca43bb821f07653eae49f893d298e1edca6085d91f562a0c99985af0e493eaeb368a271b4a2a44a608ad31f562b44b5696af9c1a2b3a7d5c2e7298e53042ec8da5152214bc49f893d0e5a160cb1c88c52c5e185453792c114823b143878fab14b15ab62b1837902621c5c3d58a6f26371d64151835326355aaeb54928b29e55aa63da932ca4d714a493556a786b20c0c1d956a5a27a29bab51c10900fe4562b50d10b1ec65a7e1119012ad3b05a45054687894a452c34086872d3719642e056998bae1d2a8ebd5db0ec61ce41a19181028132263b183608a3f017c20f809328e2478c085947e89c31cb43cc44dfaa8e138426f845d0a3e4b9a643c2650bf64692618cc31190e322c3cf8c88a133176c1f24f3f888610041e945978a52165a24fc6ad08ce127a762c2ab036e01a428642dfa3ae062216dc46714ad0b1600b800f011d0b0e16282db21320b741618ec4858b5a641628f61059a3cda162c2c505be3cfab4cce771cf60b1c744509985b63af41658edc85b70b8416d82c921315a5e00b800f01155a562c48aa29daf5a5401980371dad5a5673d80351ead5a4eaad805b25160342b48c5d305c200cc0c4568f8b960622b46c1bf03115a2e2ac8166a7bb1e8cb0a446da36e21e4334846d02b64f72b44c05b2799111e4398446a633049c98c812287c7539ca0b85e501f215cc291812307c619929f0c0f927c145562469154acfb2a74511816d15794246b3e82d505924242b3eced3057a3b1aa78d4f114cd4bc6b3e92f109794e0e549938314e15a1ea6e8a02ad0b382c20390f6ad07008c00a80b0ad03008400980b0acff1794973567d8a56149c25e567b806e218432883d2887710ec24256798032007c06956778cd211b2b3ac2ab036e17ec214567386a65872b38c20503fa017c0dc542d8b92101c03c942d07a559be47888a5293559b6083920cacd7029410856698e1e0aca223c3d1088d599e2e285ef08121afc30656658b920aa4b31c3d32cc3218440356438baa1fec43096430311507602d808d001e034a9f2d3e5283a04440b3565f8a3e4f52a2ec1c528b942f63218216a11f42f479f9099059e423a85ed65f1ec20af485e565f85760b0c7a853b785464edab01c123025603dc27f85050212580a9a9c58502664d4a7d5c305032e0a8c7d5565d8e6214f2236c879236e11b2b2dc13325b2059aacad1b710f219ccaca8784acb3149c2cb565788fa12041fa80ceacab14bc3a65653a9561c92b28c057047a0672b27cf231e96072477c564d9cf20b347a8564b8266058ab24c6430425591e386956f0e4923ae25088eaa1c31ca43d488f49de73bcc87082d51f214b0626284c90e4948b609993b306be4e6c916951288df1ce43cd446d88de)) (q (ReplayFast.packedGroup 6 0xf8622a83e0acdf158cb37934aae8f54f43a45577813655dc9e657458e364e1a3e9c14b1be905d60ba85f10fa55d0e6d781c71df55d0693c8ece9d935d04764811f1b455d0608d81191be14dd69ba82150b6a0ad2388c71105693ea60e88fa8ae7f0decb9cc7292e72498a271c38509c5238e47188e501154afe0df9054868b0d1495f573d8ab6113c95e573b8e624c1ab9cc83b239916563dc8594a39b040415191cc8abb1f042ae4087810e14ac9f657378a42463ab9ac26305355cce246864d0eae4f74334883111cd112e32684310cd220c4438844aae63033493a572f84c6592a9f3d3e727195cb612d966aae571cacb2a44d58ace1352a0dc30528355ca6084812aae4f1cbc30a8750a67f1cbc3958705267e1c0a17bc10105ed44f66f18dc3037a36b241ac83522795c962d7873b2e470adc17e55af806256ba7f6c71b01d64b4c1838fecae4314843a8571f8e5a14ac30c8750ae3b3ed40ea8fa089ab144c26a571b957637129a3c72d09c24d1c3ca57198e5a4ccca1d54e58e5a5392b86c68d012a5c343cb57179f46393c1238fdcae2b160ca3e81b12e2715443cb5711899613142a99512a85315c4a14570f86be48fab86c55925ad5c2e0b281630a1615643ca57098266596eb2d97078082054a8f4c36323d15c162eb86d50cb95c0e027840700ea4eb43085701848e015c3f980b7816e5bfe3f4880c8b3f18d42cf56fdacae0352b7dcbf117fa1ebc6014bab97622eac3d78baca34711548d156f9a94a1ce4130810eadef176c97356f58bde073402b82470fd55bce130945e805b04740168076ade317b430688b1233e092415451d1808a474495e56efa4de50ea919c05f26ae06dc047810b2465511e0e79446addb00e404d94f904c65a4caf280b08c1f22e430754478bde101c01885cd2cca0aa43289446add71be414f56e98bba1f3a078c4cf01e151260e185ef00ae5122b73c1490ab55b96a1381f90836539c04956e3882e0f84046521f83de487ab70c8690fbe01dab6fc8b31172590c3ee8076adbb17bc3f554bb807a52eab6dc5b50bbe0d8439285730272466ab6cd5e90c211fb6898938d0e4a594c26b93e681e31fb407856d78e260adaa85c64f248514f6085853c87c3542c1f056d584be56f2962c52b25895b4e295873126715b4601c808ca8e33eaca3856cfa53a1432b66cdc90f114a8633992a0a9af041ca6b56cb8f5e29d2b64c7a114e95b1e6fa80f901bd5b163d089b483cb065c0f256c381f2148c6cd56c18e620bfab5fc13f0ab55af639692caad7718a4b1a56b98ce61e32b5bc72d0f6a4b2ab5ac7c325055ace091926f083e50eaa72c52f29c9222e2b3851311155ac62958750ad5f0bec9e856ad820a478ab4ed287025558f61bf86730eba1e32b1ac52b0855574623a86a088271434209812aab8b06040be82f8ab831e943cf8bd0ab67094c3bf8bb2ab5f1724b1e5565827e5592abec59d033d549e28084f50a1213ec2fb81f9082618aaa92d00b1f82091c73147eb8fd606721ecc57107b21182a8cd3330df54fae886901304923f1a9cac5810aea56ca9b5c0cd0f3615542ac84850a12059a9b3caa30f422aa298dc7310a5e49843a685d92c554b6eb09912f0e26156a963c08922b1493e08492daa117144c845523780360084069521d89920ada8e4c379263545ce08583010256049c8a4c05f28e1422e07495d0a0e704c45f0c71b26350a16ae08a39050a2a92053c0a701a52da65f0907316d20d945a5507386c60dac5a6506fa0de41cc35490709f5704244704be186ce2f82051c0a3026603425f4c5a32ba5174e2e995c497c705f40bf826e969f2fa45a7837917c53b4622c86609abf041490e4cc38df20a6a660c7bf26590f9629083e48e3b18ac398871c98bf317c89c90f90d5243ea62fd0fd22061afc8834ad595aa4e4c6608fdc95ab3c947ae821f1e212b4e85f8f63037e3f1a567c6df26652aee0eb81cb1df52abe7df81bf1eb122ae76888ab2af92a8616e8f3495070b1c8474a6f94de0b0416b8f3694df3d0c165908694831ce441591490f29289ea1d85d92981282e23d80d4927f0cc415b493d847e19e2418c879236e45cc3c3c4eb0f09187e39882fc85f70104a9242f58ada56ba06fca6f0f7a2b3c17d8aa105ea369456a883101bd1576398810b05fa14bc90c92610bb24daa06fc2fb15420bd406f8a0b29b6289c6d28ad50c3e470c9cd8a8315a615742ba875724622aec47c88e906ba4e5230fc2fb1542037c50582f502720d7c297893f127a03dc3c387310216489c8a383bb05fa0c043e082af00be07b45688ad3011e2904548963522f6187c8c5874f06ba193c0c285df1eb92a462d185fb14b31c943a7478785f62a8417a835f07762a0c17d8aa105ea369456a80df14162b4ca6d8a27070e4c0447c88e90f7a2b3c2b187570f82357a06fc7bd159e0bec55082f5127e24f408b8a91155e1e1c20e813915a605ac513922d02c24ecc2ba923701be0ad455d91dd008e29643e08ad12a8a1934a694a5985f60eec550478785f62a8417a8da515aa1ef456788310f7a2b3c5488a83155e1464569878706ba1ef4567856305f62a8417a8da515aa1d5c3bb82f505f62a849cd85750ca62aea3c3c7bd159e158c17d8aa105ea369456a875702721ca447388f1236e229491887870b16289c1c293c314b2) (q (ReplayFast.packedGroup 6 0x6f40e192be97cf0bbc79a4be18b0a156c27f81609543122c56449f58b6a169439249e582fe003c01180a522c9278e0c6918b0b4a003c10b49ddac96029485e91830b0a04cc89b84ff02a2156a4edc9db1faa090c72149db847e08f473749d99492290c3d08a4692f3481c18a493b8226356a29dc7ad06e614ea494c69926d5227e26394c488d7480c285913e884711ac211890e88d7227c2b7846b125e5ad444f446b913e11ac2bf94a9127511ae491846b1252227cb5b8978937719a43d3878a92f325444ab893b0792505c48e895f89d6037a49dc169121113ae2b3835912bd108e211894509d6149cbaa846b127624a449189512d6e255c4bc942b129525e619588fd11a21eb4334856f0b22121cad344eb89d6227e21189448a7b227ca4d4423884614f2498c72d0f665912489c52b085114f64ed846b125224d429e894b122636944ab87c11276122c2c383c9121e52e44a8835f282e1e843ab923f01be526c48b9595113d244e49789db091d14f649d893508d624a44a8853d12ae3694497846b12522764247453d8ac210c43ab92f6884725444ed8423091e24ba211c56313b6243c4dd8587127636944ab87a10eae25e44918423113e22848db88e92c1a245ca5c891d29521cc46d289570eae00542d4853d12260644b07818512961f04684442392ae007401189db01a2243c49d85b70b62508c0b589311212108ca54869b129619a45f349798f42158c1e4923111fe22940b59423121224c4211941712f2526c06f49db937625444ecd4db0ac624ec011801d1302242449785191b4a255c93a835f0f4202cc06989bf12f2252c2c592ef113d26fe3e0923e8f0b19a43948784937711ac4944423895e108a4d9c60724b526362b894aa930f5d744ea87a113b1261639687b32595260e3b18583079a131c09c9334930305bc48449798926252a26ec7a709b925d6809906d043e442a4b6d497271e53224b2c2b102265a2a4aec52b267120ce13580d28f7b4894543446b92ba11ac4ab87b70f7a20cc4848023003a25b448784e1077e592cb9780d292c70a8c8464961a97e4fdc16082cb2c9911ae235892f12c625844919225121d25864b0891712ca25c63e08fca92cb25944b8837b0e5214643ae87bd127616dc2dd85bf0b6216a44a594a312ea5ce42b189b292eb528c9e049718f7a25124b6c16b12892596419890892c3258c4b0890e92c71ef441994b892c34894419890906fe24ec49187292c7a23ec41b91cd123920ce4ae831f004e16ec41982e705720f2400a85b70b52505c4b287ef0e4a53043b4928b12c625b44b094d1123925b618f80270b760b9c15c891d0546354a4b2c83312ca0c7c01385bb05ce0ae448e82a312da25a68478969154229ba4b6c0150b521fba4b4d08f05a629ba4b2c3c92995258e1bc837b131925861e684c7029f051c0a7495d88d624ba419c31f1066248a4acc7b709c120ce2dd802702161cc4b9147bd88d613ae706892e88d7254470b890908d613ac2bf94a9124513ae2358959106604c41b3932d0f3a0f24a0b87bd09d62472235c46b128925662358e1712ba16144ac831f29ae131c099896113ba15d4a62496192b21614a5494d7137626bc1a583c9282e278c4f7856513da257e38d8e1e92b30c7c4ac495d863e25a44acc5270b0a131c2b78133264e1ed4a62483388d6260c70b89591982009c00a801d004615fca54897906c60c7c4c3834f2eae260400e8023002a009c4c38567130a25e42bf893b079216dc26385b10ade5aa44c6869b298a19a470f911321d6133c0a38ee289d7159c5f0446b88d6123a26ec3692eb5123e0b6890e88d7385c49d976108d6535c4b894d70b0a13744af81132eaa543c295896512c2123cb37895c89bb158ca6b84dd12ca13ac45088e926962572275d423293625842438493084625b226ec3c90a42533c2b9871709ba257407491eb117620cc479446baec2385c18f893b0b6e16ec4df87590ac61da4945897506d204cc9a985730aea25944b18511091610c4aa090e111ea227c4af84eb10f211aa4dfd7610b0a385c4fa8971295226fc93188ff114a24ec4f2849313b62b724f2c3c92936505c4f257618f5e385cbae94d712e15d763d489569c2f05bc70b92851289276e49d848f090e108c4ed4e179c2e4b3e0b4890e8963149c2584e179c2e16ec18f85b70ed24d4c2b7816f128911ae2358113259d4c7e080931f24c55d6e3ae86690f11385e0b48e1702de58cc4c1575387920f34b14c57508c145e639696289c2f58cc70b91790eb205bcbac89aeac531ecc04a5179ac6645e270bd7531c36385cb1457539c2e1ed4b14c16f13c5385e290975b2eba1ed418f80270b761cb429097530572160c1e48391079a131c0748133299e15cc2ad87170eaa385c4d99629137e5d7e151836321115d762c1872d0a425d4cbad80e90a420f241e684c7264e04cca6785730ab61c5c3aa8e1722f305bc4f64e179c2e05bc4dd4e17869e05bc1858363135e385c151882d105e2114476917906595d6e1e494acaeb314541ac958caa1f1484398950ea5c34b8447c54bfa7ee52fc15f82c91ea15d5e1e49416aeab1cc4ba9c5850226543aba8c5510a96143233ec63b286d19ee14d81a3053d166e33d859b0cf95d3e7fe832721195d368cd92008ba70b5c2e9574b881201e2ba4c5e72c55) (ReplayFast.packedGroup 6 0x1bb432d46718bde59422ccc5cb038617bc30643659002219c2e84321847e57720c1c4c506c905e620393f68013060c68c8009044e344a004c0091a1605e469585fd02fa132426384fd09e20c8431a85c10bae4aba190c1832982346215cc6db0c6a1a7a0bcc17902aa00246858d1d02b6166466541798cce05e4190855109fa1e6c0048d0b057213ec2a7848523fe34940ec867103da32ec2a985510a9e13fc2a084f102562f8408f8aee8ce3154c2a884fd28f2471c3cd8b4682f30c8415c86730e3e1e4c65d81d70ff22f345d986710cda2f5c0bc86f51a491fe6333855109fa1e6a3c9c3210ce61c7c33382b90012342c2a884fd00be51bc2fd8d2503b21e6c5e68bb30cda2f5c37c8d2108ce4f34665471f8572002468584fd09e21c7ca3785fb0ea11c7e333855109fa1e4c65d81d7149119ce0048d0b03da32ec19086670aa615442a784fd09fe1504278812b023e1e6c5f08aee82f3172c0bc8cbb005e3444b474321864234722cec6f70ea10c8633382b9030634642a9855109fe1dfc1a18d3302c20c841bf859d16aa19a45ad86ef298116760048d0b0a9e13ec242859981365b52190c6670a9e13ec5a686730cd62ddc5bd86f908f90ae60c180091a16154c2a8854f09f613f427f82612a1a097c2428ccb1a3a059c1a182b902b62ddc2ce8b7e85730024685825f1a3a332c0ad80091a1613242a981830aa20d0c2658d191a3a0c8468a82b9035613fc12f816709f6153c13084850b320d545cd45998b320a3427f80091a16097c2a981671996098469584fd0aa254342338d210b3a2d1c0ec81d71a4a32ec323c41f29ed16760048d0b04c234ac12f8ccb08ce34842cc828d052213fc2a981670cd22d0c0ec81d71a4a147c65d4599830634640048d0b1a3a0e4c2a98551068613fc12f8167199613ec2a78261090a34ac27e950d0992132c2cc82b90346056c59c8b85171e07643bf86691a4a34cc37a8b8a8b3334741c984fd09fe345417e832105d230d218ec7ff10820c721b2c3f9080e102468f95c31a41067e02780748307052c668811b0296541c0048d0b030632ec0a58cd102f21314587836503da2bc40ec8d25284e347c267819f1a5d0d960bc80091a16060c65d8d1303a22bc40f882a5272208a46934183829633440bc84c509fe13c403781d7023a04a458781831a5e5a4426788011a3e1f7415284c5008a42641fc8078854b13f4278874e830705e4278814b09fe01bc0948cd1023a075c57880330012342c0c193911a4e14c440088670fba0a94665804f00e50a96693806f02fa15442a784c7099613ec2788065013600a40228d1f1e7e34844198647054a47fc6928429080e2c2a152c4c9098e586a0bcc2cf05aa05e468c419f8bb24b020bcc14b19a1002626280090baa173c68f86891a4d002600488070ff613f427f8195060205e4262968d006e00cc68f8cd10d1253040a58d18801313f427f8195060205e468e82ed037e131400491ab0ff20a94947819f1a4a1664b468037005e347ca138cba854b06fc262800100a65a34b478cbb0baa3494a138d1e8417015c128819882f30af4b098d148013347417681bf0aa615442a785410012066ca2d823104a232ec6658be12ae900261058d191a3a0bb427e84ff032a0c040df85530aa2153c2a0859d054a34540bc871f0012066411d837f06ca0df468994d1076a1e545f08b72a9a3154c27f816116d50a9627e84ff032a0c04b09420b9a3a0bb427e84ff032a0c040df85530aa213242658349059e0d0c15c8d150642082c15280092af9532e01c84c70996026cae454c985d62692a62d4c119fa089467054c1845a088469354bf89e25532a5ec1c1296522062218880a96717c4a2994b1abbe19e2a4fd453101a1fa405c54818a2a4b8aa1ec6f909794e462ef92c0a11f168c2d2869c9dbb1314a994e89803a008c0674a6f9556126455844778b0213ec23b855a915722ac74493911cf60b5c76e496992d229bc8474a838032007c0674969950625a2744c8ab27220b3c1698e889c2f07b470b48819e7e10044318881093d472e39a91caa54f12ac953542d8dd61982419c09b08ea01944194b4f96d22d3a16dc24305b54fde0189664a7af00c4a1653c18baa59ea9b5c0332c854d2e03e9504a67b042cadc533986be0eea79fc5cd1e7d289e3968a26a66b1f04a5951eb899647aa7d2c5d51f49174e0eb85d2a65318d4b82513d879a44f223cd4bd084510fe2a78478815702ac21f48df815658da2b8c57111bd4c4ea588422a5ef09948d285ad286d2f8e5f195eca5df15c498941afab8a06ba95fc22d293d4a8e99e94a4a5331eb4ad3525bab52283a8f5c4ff2a0147362b292a2a27b582c21151138f4257e2870c56726953f562b592989f6b0dd4a404fa5806e0f5a7d0c72f0bf650ea7c8c5a30b5e1cbc30d8ef7ae421c92771c1ad06011c563b287149cdf15d42b991a89c2f017cb794df7808a1a2422e93d7265137a6135943c9bc706146d68f4b039e3be26e5c24904a63fd26e1c1c7038a44f26e0c2c9059a3e421efc57107bd354e84682ef218134266848d531b82077c0ee8dca9aa734246e18fa103c23ed2684cd091aa6071c0e48df69aa734246f181cf20a934260e281cd039637a2660cd091982593c0e281cd1e553426684971d03a207647d24d099df23bdc0ef8f029983))))) (q (q (q (ReplayFast.packedGroup 6 0x531c56783c08e6f32ec39b554dac921e5a2c5c5630eb20d4c2c5553b8f825012a9bc7312ca954ce65d82b09097573442592a49bd737ac660551b8cae5a6aa87c22321051c7e2ee871ea76b121421152dfa42a143296ec38102621d7496e459d82c2142c2ce83bea5bb0d4c03d4d1d8c4a347257cc10b2a112bde57c8af69767379c5d952a18eae1ca4081838722fe23e447d88e9106e1dc43bb9617276921c61c480b5254114de96e853725bd20c633487570ad21934218883110e2239cac7550d87025d6a4d9c51b00e226ca916c337066a02ac2ad4477a45a0d7caed41258a520492053c06709f6156c23b80a6a9930af4a6455058026006c297852b0119540e2c282b523f6584c38996beaa030ad41614c2f83863eba5dcce0b1ec6076c8824af586ba546a579caf506220c0c5794af597720c1c57a4b21964a30bc5904c7f990631fa5e2cbc50f422efaa68cecb1e8a0b2484454c19d52416c1669040a31f052c8c74207857e081a9d7c02f2727014c2f793aea663403c1218e469f5300c4b814f33a3760a2a6f5cf331bd651fc7d4905d037a3ee27d4c1bf1f513cce7a98f3303ba07146de947f1e1137ae9988dfb03a237aa998c1d726614dfea9b937f2b1241b29bfd37f043a3cca7f7c3cb079a11f42114f0b95aa3fbc785821d04563c62785cf2d044a3c2a7f7cad5272608b47f754b58baa0b7a426c7cd1099523e34784230d054fee9fd953b16b20dfc5d042079d3e081c946d28d1ce908f611e8f96a8bb086c82d4fe79fce08a481d52e99e3e47dc7995145a5d24512a13c2a10c3d4df601e937ca80b14bc90c810b2386468430f4d0d813e34329fdd53b16f14fde0609164a28b451479153e78082010c4b04ebf9ab60c04070926e9d233afc7484449892e0f4422453d3a7a6046408d8dd0a7a7368408f8e94a79700f40fb938d0e954ee601e81e923153fc67f88e9520020b347f44ff1a7723a8c15f8ff0a7730b641608e92a743084c10885a5116d476e8ed96410fdd136e9f384daa67b1cc49258300a3ef086c10f8f8e9e4f18d436a91f69d233a4479352e9a96e3c3c10f8f4ca51b3a7c10f8e84a123553cba04bcda1222f3474552558e620c0290ec70f021d479685e855a9e433c848f28ea9059241028f2c2d5057a3a9a790cf231e4239d2748d07104463f7a674c2c119d1081e103821b1d213bce1708ea904363a52769cef31da60b5c16c8e8a9da73b4c1708f52a3b716942d3928d042d4146104837f1d2d41168229050a0eb03ac1898e789d7f3afc7b4821b20353afe10f93b8948341d45208ebea0eb0af415f8e7ca08b41d41609044a36b00f48c551ab856647ec2da801f042d3a468a282d51d22453e1118eb2a28b52d47ed4e9f9d3e3a441148e72a143087c9e78ef0a1271a6425d4f398e5a5ac2205d2e9081525e617689789dab4fcc99680fc947b291451e864d148d34ce19e91db06853386522849914792eee8588f5517760b5c16a90ed23423b525dec2bd06592eee8588f55057a424a5dbcce123652ece09d811302ca24ecb9291a497531cb43ca4ba7976e2e9c5d4837b17652ede5db837f06ee2eea5dbcbb7070a2ef2697c7ab17b12bee2d185ad27a52be657c83d115f534ae69581d703ba3caa695d05503a63d2a693c5270b211de6952864f108a239c3bc478d88fa11fc33380b3228a1e32692c5630f56583a690d3fb02450496083812496eb1c5c8894b6986065d7a5a7cb69169e34841bb838316e93486b038b6a9a3f13f48af92149a3b1f040638293267e1d425fbd2ff0e951dce32687ad0ee52e56b438b9502de05a45144b95954605ac50f40d3814a034a5a8cb9506e60dd45a84b9597ee0dc45ca460180e61804a314ca5994a1e8c6514d198b061604350440da5821d221f2c5db081a0f942864bfd808a39ba5f7cd1317de2ff43d68bfe9a2f14842864d158a561092689d5030f5e1ec46014d1188461a7c9e5869a881f1eac20747618ebe1d848fa93d297b750145ed8b5e9a174a4c7b782bd214127864f0909699c31d7c3b18739021e52942fe81b500320454b914cd186ee2d62665c8ab2ada25a261ad0ef186a426a65dc75f0ec247949e94bdb86f20df45ed4c35864e404a5e6cf53057e3d02207c499081e4e823f5c5ef0b961faa585cb0b1b892196290886496f70f2c2118e890d161212432cb7b0e461d22415c82b2949162e432858a97370a8c8a74b4789f22d1c9254b7f8ebe1384a638a270ef52dee2ed85d909b522be2ac85450a4220643a885f5115d26f665889bc94830b5479c482ba67a290441583bf01c2385c0914b778022023a5adc5c50c5e2d56305948f0ced2d3602b85ef047a1faa5a3c5d90ea12d0e2f3920a96172c2c7e04b39848e093c7e241ff8bc607fa585c1db1df52bc6265921c9067210c98047ff86060d3c15190868ff30994b35479382fe1324263863b24a919c60e486708d472104405423b84765172152c1b5002e1a8a0c1c6352559012e2f685c703be46d2004c00919c2012c0fb800919c2012c01e938d0549012e0258d16823b57a4306404b9976002467084ff09e21e4c6688129023a1fe469280430096060c9c68b0b05b234ba3fcc0092dd23382215c4ff09e204aa025c4c509f613c4214842b08aa012a3c9c4c5099613fc2788047025603f238fc5e70e9d00260048d168ce7) (ReplayFast.packedGroup 6 0x1444a28402d813e506401690f7169701148f0402d9696443488586ad090e110c79f8bc7192a21a437d87df23c200b40208ede99171aa4a2a402d83de3f1c85f80530059318635386f70dca4414886840728a930060eb90be97db178ca5d4b898db24eaa559c3ff07a52aae555849915652aae55f849b15552d662f092e69697102420091052dee43da32fc65f0c764dfa58cc2ed251d0bfe70d82fe861307cc0fa8c6085ff0c2417f8de705fe4ce4551830925163002184c2ff061232ca2f9cb1906162d2a02cc5f300b20672184c1391b022d641848b951712576c297926129525c9c30e917a97132d641848b9526a204e45428adb1546465456c8a7109d653ca5accb5906130f0409c8d7d1b02322c9a88291172a0c2487795db17da042c57c87310a5e4984a54834324b218748b3430999160a445c4935117420a3c5a08cbb04ea2dbcb0983090766214c8db832b173d322e1dd8b5885132b5c1448aa29883042c92a4bedab0a322c1c38c4096b343bc5ac8bed067e560caf08c8a97db56045f696bd19152d665ac8b892b060dac19f8b6e892f125c56b4c4b96b22dbc1c28ba085ff0bfc0998c4b264e15bc27c965a98970bfc9128ee318964a2c17f520f8072556a771cc8305fd30065428c011419320e099970b274a054c02092d898c35a148824497957a125c5374c4b98962832600c30b217d19b6336866b1dc519b6654866d1801312e5498adb150a5cfc5384b7b98c2312c1bb8c0085ff483c5bd82fe816b27ec05a8a0885ff50ac17f8c83197735f46c08cbb1729320e6419461171132ee297873124c2470c8a3973b0c4651c217fc2ff2b22589c2a285590ebe054ca06938321350bfe6be8d812d6a2e5439696390a5e54dc08591c323420bfa5bdcb7b241e48fc70693fb21dd2dee706920f145258bc5bd8cbb0e5a4cd48de943f0126382c5068071156132eeb1794052c7214bc65d971502f62b4c4c85461a8c243bab5fd6ff017d037606e855aad6b2d3c87756b18e36443ab55c52f2b1d4a362b49614a41f386c659c6611942442a651d0bf1ec62b4c0eb8e171c1532866508cb30ca2328a8a7c5a7241d3a7e321876897e34a3474f821b229d21ee5e08a8722762fc23c3c4310cd212342bd889510f623e43c38468aafb55f48c152ed80724bb2650c64f0ca63282b52d68d01bd5a6eaea961aad1b1d5c28a4ee38cd22fea598d1b52316011c091473b8e763b8a594c38526012c9e5948b310ca62c9a594c64f0ca22ca2b0bcf5d057a425a639cc730c9e194463a4c73991a194c6394d5b9ab65c940da53a98cd24ea21ecc43507b114de3e0973a8a37124428d87290a6d20c624688308a6f19a41f5853697bf10248314b6797be2d9c1b98b48ab07560cb0b8ba0ad173794831840120c15a1e0f586feacf70674aef8676acf3296c13e8a42ac9f0a1c56f551baa361182979c66b25e50f8602283e0ab5715a4b2755198f66546249ec5f1127901ee3ae807a88ef536c23b53d99fde4f62a3bc7672b552be63988af8910300c44404cb58d6651da2a0c5412e2130c665a8c30accf073cb3356078ec6581ab32c7b72b29060e36b8182968f142c5a34f3f80623cfa513c7b7144d468e02291a2887f152421f456584c648d2223c565088d48ce01c92329b130cfcb7c44138a5a104a548c5af1521361e6c48d868d0f10d434356258f625892b28c0332dbd593e3d19732ac9b073cb7855ad8f665c62a8ccfef2a31147e0f8851e9abf14146af407b86f601ea3f6c5e70fd9563604c9700a893172ca245477849e51da28ac5152b191a0e8b386832b59590e2338255296532b645e896c8ec30f2c1e693b48d271d843494b5d834608025a5c31118150dc65a5837116b9320e61d90ee989b0db46264bf997f2320c3d18cac91c713144715141acf24502053c13f0b0a029ab20c50b23dd56c63d887af15b95276345949c814f1cc405352aba2ce5aaa8cec4af2b6132be397921522ce4aaa623c4c52baa46725fccc83195d2f265fc8c47032e2f22b1bc47f0845354e6a98fb6ab931934ae455b18c4656c2b0dd19b0cb9585e1b9837516b12d2e1b98b4aac270dbc1ba8b6eac1b0dcc1b78a4cac172a2c1b58a60abff18449d68078a93343e47ac81c31f7d1d2627c850b0e9131262959498966b312459a524195c245763d78ada98931e8c3d48c48966b31343d78c4a965f2cd43d78b2e814f4904053850c85030dcc3d3828122ba2dce181884286e30dc41b58b7296970e441b78bed169545b639895fe85ff039417f40cb819645b265bc32b0a762932072c50d01ca5a9265accb7196932e6398810b26360bf265accb90f5e1e8c65a4399a1de0e6485f400f842a003c0c853f7925204ec21193f6925324a4066850b02c9481672792051fb9581e09f8346abf30bac5da55ed889e115c2ad4b1996220c0c58c4b7b879a2dea8fac981128922ee34c842323e920d69058796905b421c7d782ef2161139e827905f05da3e8a144c28914850b9615188bb05ca20b427384e5106957762958748936712444d955c989321b42ae1c69924054ea624693a8ab7306f47ac55a99b924d121f7c3ef0d494bce97986d0ab4f00e421455958e5a4d22ac7c72d284a434a271c72909c55626a8e84b8aafb15542ab83408ef31d643bc554f8e961cac392478d82621d741c0878c9977)) (q (ReplayFast.packedGroup 6 0x173c04f8575025a08c412d82591cd23f1c02b82c5220a1aa40e196dc858b3d8c2ba809f1afa360409682591f8e096c734823115a6015c2e7862f08825134403842721ee0b1422a86ad21fd109e43085f102e60f0c01b8fa5112e168416f4399a21a442c000802d0882382c1cc845b2026010ca5391050b8a1aa42fc875b084d17e6a539105231211540f390ff1f8e14c6204964c88b7382c885862f000200b4220818f1f8e116c88285c50d52073c21382c59afa3604162445ba94e00021ccce0b221a442c3178001005a11046be8d811ec6173c111901307323f1c0e0845b220a1aa421382c588aa0b1487f96431cd1116e88685f10382442c1119013005e173c317802d08b639a412a82df28a6201c2fc90f708aa43fc35685308bf3218488585cf02e618bc22083c31f4a225c2d0c4cd0e321c1c8f6910e88b700040168d811afa0b1412d88df08b658a2162c25b013e0b1222dc25b0dee0eec14d4399a2163d8c1119013013e173c705910d000200b42208d7d1b0209641cc910517720b14213ce0b084e43da1ccd10b0446404c04f800104b208542db85ad0b4a05fc886802d1afa36048ff81ef292239a415381b5119201ac38e86f721fe220487b82c588b604b2156c25f03da016c9e695e529f10006016844120da0b1415685a121fe0e6430b803d0bc617e48828191037607a47e3800108ba43da000c5ef0d9617241ff860d116222cc8cf88610ce20f4c734800128621c9a30bc3990b4243fc156906d005a3d8c2fc91050d964dfc384943108ba34a47e38e6921ee08c41ff94488bf30ab499483998b4243fc15682c5005a3fbc9be910d20da11046be8d811ec64dfc22e90f7006e17540a0910503aa0ffc1e995e928ad050622f845301de18ec0bf8d29013e00e422e85d7073209c402d814123aa48843b285f924021a1c30b96928733175c0bf8d2900be51fc1cc803901de05045f145a18d120ab21ccc1f1190d0ab688588b5220a41b436085a1058a0ab443d8fc7039225d4a1894151cd208c4338919f103a0e64145487b83d217f4a37826712e90ab645a893d0e0a43fc836910b220a1b042d082c5221a3fbc3178975013e4ee47e381c9047e14c473490bf007a05ec836805b078200a4877839905da2a1c43d82ad2a2124f645a85a1058a00b488591050b8a41b43608457127a25d438494311f8e39a40e48b4c927b442c88285c520da1b0437e93b912ea44348368fc7047e44140e4803d02f624f45a68e68927b42fc04f906d1afa360402d83c121de0e644e882ed22b600a4543887b2e7a0ab485e48b58b4207dc162467dadb256ba162c67d279e0b12393c19d0466404a344c459005919f688582c51c1641b44ba868921fe19f4a0a870904623f1cb74910505525114b33467da21a22f433e46899c1600b4220845521ee19f488694150e1208c47e381792dd2441233ed0f70b9a382c01684412dd244140f08427ad0a0bfead795e919150b16705802d0b4241b47b181d3005e110422c845d21fe43dc2ea840107a64dfc43487df033e01d473480530cfa3f1a016c2ff005a109c39382c517da3d8a162c727084e00e4058942d220a028404d91e120261a2416286db0cc10b162e590ff1cd2443424086b308ce18cc1279143118622d4162818514d90b162f694b30c1a3f1c1fc81ed05891a263448727a79e109c01c91e126fd109e9e784268a63119ca5944279ec624f488285cb17721c9c87f8e0b0a6235f46c08a6f084e01142f08e6f257a18dc3314a6f8812161c5558a6f0db644342f6860d11721f7403c8a3b052605bc54d493da85a14c2393c5310d131bc43304531a79e14c232fc0310b92067c9d694568a63382c8368f6303a600bc6be8d810a6243fc32f91050d9610242e593931f8e05f439384270792011434485e11bee15cc1f88885a2b6200e8cd86628e4f44148368e0b21fe3d8c0e98409040a28ea32fc5d722fa4dfa298ce0b20da3d8c0e9802f0b0e14c488285cb0cbe0fe4393818926fe47840208edf05aa42fa393c5cb03a600bc40088030fba226c0cf94571cd22e24886465f9ec6172c705906d03a600bc25e86d9221a2d64b429457116222e48cf87dd033e4dfc734867d06423f1a298c5d70dd2197a016c02d0a623f647b1910b00724784b4f4531805a00e429845a1a21641b41148f62805b00b439385a08eb706ec8c547279c16442ca539105008647840589013013639a48b08fc7048e511c33ac8bd21ed168601680430a6347844ba449f90460a2a1eacaa1157d015619095df127900b688582ff1ec600b4114906c80a3047c03c402d9ec6382c600910b1ec6088c809809f283244342e78e0b0b0e00b41fc805121fe478402080451dbe43dc02a91052776322cb28804f00a639a47e391372da901568f0804521ee0fe404f9419221a1bdc25c846300aa524c99c829a80ab18bc118825b04b239a47e394bd28a64f04403405187f2088c809809f283244342e7802f090e01447348419009e119c03a87d50fbe467c442889b28a6127c6458fc70ca644140f78bca80a3027ca0c91d904b6191498b9576805b442c04f9419221a18bc2e7802f02e6161c6bd8d7f005a43fc8f084bd096a010402286a70dee118c76f90f7220a0f0c63084070bda22c445996510b4222643fd886100a2015433a85312d220f54393875b0592) (q (ReplayFast.packedGroup 6 0x393c22a90610786173c0178173033e3e8c2f8945305be201c430889707ae1c1c38c84cd23da41aa0cfc001005a113c22b807520d2028c20285fb20ce41a469d8d3f15aa027c05794090efe0e3c0cf440587964ed21c7c5a50bb2085c835914d0eda2b820cfc12d02fe185c349855b149206948ad40a3a0ce1aac3178d3b1a7e2b5404f805501463e8a03ac02d0002115c22784550882067c03a8709071e3d6c7ab860f1c690e3e11483092202183c879419f8002116c0168457089e1154220870900ea067c1c743fd900e203c8cf889d10a2207432a86770f460a2a1c7ce3504863d7422a8f570b9a115c22080011eba18bc6788cfb15aa027c0bf812d28121dfc1d0828b103a207c44c889d0b361954231876d08463d842ec8693077a2aa20cfc30908aa08a4879844100021754121804f045200bc56a817f28121dfc1d0828b104220748c388630fb222640c483d700e6166c07584631db6108c17d83bd02b6287a03ac70919f6116c2438ad5013e01d46788f5d00aa18bc77d80a38d0e04b203ac70919f6116c56a809f005e08a46ba8d771ae643cc2ea80551f860c84213880710c20f4c1fe8405025a0c84405884f047e02cc04f8687281218b4219866f0742085c958831f10fa0e3c1c6810305e613ba02ac7f9286e015409f91b0805b01bc0008ad5005a028c62f819f20c63c94833906920ca102401785cf191622e43ee939300ea0ab4027865f1c9d067e62f806f0e12067c7ae8f5b1eb218bc2e285ed0812515c458919f11320c84156865f1c6a090c2338678833f01bc017822921f6440420485cb28ae4e4c45c82ad0fba067c32f830881471bf456a80a31e4a41a483385cf20ca01bc8f08041008a3aac8308407191622cc9b58b27265a4bc2051c6fd0e12028c7ae83b1077a31ca32fc20525ed028e56a822901464402307c4070cbd028e2e5822923c201040228edb21e6101ca2b88b311724dac3ee807880ab0994ade402d80022b5404f80a30e0200b467d805520c6419c69d90690d5a18bc343812d0ade162465040558002028c016805308b61c24190880d0fba1a24114862f00aa3d64b2184630c1e38d2344d0fb1eba00bc03a83f908025bdc879460f800218bc3439576805b028c56a802d20c6419c8348fa30b42393c5a5888120c10eb62219060805b000456a82ad0b422b545a5802c82e33d0c1d683b91549028e00081710d12028c83390690d5618bc56a868729264534ad9905e81471a240b8800108b6028c3074709a20e08a47af40a388b6291456a91e100820034353842708c6188c051468982e2065403781fa8d0f17c4118946323ce502233ac5f12962518a30bc17f22ce42f2307c1950c2e39944ed91070c1e514a30bc2291ebe0c8411f860fa33e20741d8828a884f01548838321047e203c428859b0efe502202ac2291ebe18bc02a40a3896a028c8df417180020ab48d18ad50b4200b479281711c9d00b622d84271eae3d7c71a8f43006200b22d0c09f00ca1682156c2ad1df516863fc826510ba379c067445b8d8a1ae4883402d809e00b2213c427061105c6827804f005e047c1d780730fb61fdc0b8815b20bd109e027802f045242e4883802d875a090c016828a8613393c1148e64855b3e8c1148fc2805b20843ec944e80030004156842708b62fb42f18e0b294e441401681bb039e06447e3800d2de500b6000842708b600b45f68e0b08821174a5393f521ee44140f383090b9256bc7e388670bde183a22dc2ad0002328c21382ad000200b42d08e0b0cea404c70b8fc71ec6185c7349329220a17bc22d96610fe5185e36d83bb2e6916867b18427005a185c7e385a121fe014c017844108ba43dc2ea84012bdd19d621382ad0002097469446179ec600bc15684270c6a000436d802d04c217f415c869d086a1684a1a81b5037207bc19f9105217e116c43388012d1e174c16a82bd221e3b7c8d0909a8b431a24213c2ad000200b488585a1220a109c7b180430eb6109c7b186171fb2382a30bc4271ec6110430b8fc70d0e19d487f4687858a404c220845521ee05e412385651cd119d6b3388b310c256bc33a456584c61b9423a85652ba24f34088920c8c2f01bc13085fd03ce06d48c4804d21ee5a14ad78031285d168615680012216529c7b18427ad3e0b1612e9414855b0004016910d058a0ab45f68e0b084e44142d08fc7039e17b4705844108b2117487f90f72d0a1acc2e4811d823a56ba2d0c001058a0ab40f393f4884f0004a5382ad858a44340168f63084e44141568fc708b2117422d90ff21ee219c35983ff1172166222dc5cb0882116422e90ff21ee00dc55942ada21a109c88285ed1ec6172c1628001005a110422d901308b2117487f90f70d6600dc1ff83d310be219c44c88b9196a183473482ad1771116e2d082c4884f3d8c162910d000200b422086eb0bae109c7e3845b27d6116422e90ff21ee185c705952703f24a5414c8ad32dda39a42338a3e8c2f175401b81c100a61004b31944c884f175c375910d088235f46c091ff03de17ec90f8e6907f2109c809824f0132116422e90ff21ee119c01b85d507a6217c3f085f91c16549ca3f935702161c722fcc04f0171168600082591a51116e00082c5084f1bac1ccc63b24010b168868001005a442c1cc82c52026088ca9842c59fb2442c6be8d811ec6) (ReplayFast.packedGroup 6 0x88c7ac48218dee3fbc36286150c4a4e2c0da876c8ff34e2c2aa8545279a026c067847d0a125c223b6cefb04463e5a362c64307ce1d9430e8c32855b4e3c0a9427f880e51220b3ce1b005b0f04156800104fe00b483287f920cd00b615686c5000200b413f816720ce30c434c91990c5212ec83186c30d991b766f28fa91c9d1b161e08001005a09fc0b386c503151a46348932b29460ff2362c001005a09fc0b382ad20ce2084a0a81eb1f463f74362824520bd1b16b7d8d130c9e2ffa156c001005a09fc15645cf8bde182a156c167055a062a1d6cc6d19350ab60b382698fa2031a0b3c1670fb22b5404f86412d7a085a0b3cad50eda099c7d182691c9e015c11890671e4a173c36286a7055a41941de8166855b502cb6e41678d1e108c3468269013e190436e862320c60eb405782171c9e027c09c816705590eb61eb96f70759208683287f98d7a1b323fbc1c11bc91c1602b96dc8d8b05ec0bf8ad48cbf1c8440c41c98cbe06f40e48f5a8cbf3bec0ea8fc084ff00b4000865f04fe15d494183c10d8a30c414286990d9a1c143fc862909751b161e086cd050e562a13fc7f72c6609fa144cfbf08863ef213fc001005a197c3fb827f0d3212e43fc83b90d9909fe36283c10512344c36687b104fe28e2362d63307821b1240fcad7145620760b58a0e8d8b1b14366cad72b622a92362c6c50d9a1c149b090fa90032aa43cf8aa68fef000432f87f68ff31b1436690fa8fef386c3ecc3bd18611c1636286c92201197e01680010e0a1f6434694151e16197c346941505e63c2a3ecc3bd0fb11fce7c8874a8fb7298452f87a114b51f6625883b08f9b5b2c538475b942628443d08a0c884f109c1e88c7e8e3331445c24705805a1c643ad87050c4a4664346876da82a2b523adc72d237a1d6a3b5d63917291d6e36e942b28251c661e087188e4f1614b67471d8b4a1f3a38cd42b07620002384d29d02c908de4c389ef13da1e8c11b4167a53a059a1d8c3b10d134d9c553423da4ea2e5211bc987139908ce11b8e470466390211bc23704791a1e71a8e55059238b233bd2ed040919be5e08bcf0f5e2f521fec9d113e61ebc4f443d787fa0f5a32fc625233119562f8967a8b9b2b7c56e87a115ad00b601696e905e516665528adf0f462b722c9c3d121e5139e6028c02833f2f540cf8bce88b71e5c396875f0ea21d2c2909622886713d427b86032685109e6368c6887fb32943d787a9194d0f5e63a8c770f4231c21d0d32d0b26024a1c7c74b0f2e1cb43af8ef685ff023c049852f1f550bce3e8874a85e3026c02180b085df383456b423997ea2fca0eec2391c06077485b423983c2077c6f8419f8f422f5a02cd331047208dc733402d80b23c94016819f1f4606fc827419f80b20bbc792802d033e41940ec904e85df01646f280591e4a00b40eb904e855b417c1de815b0746287a0e2ce1d260901660168059055a0bbc77d81c51e850bbe02c82ad005a067c7ad81df1e850ab601681d1037a3ebc01681d103aa42dc0cfc05f000200b40dd851f28fe1c04a52803901164cb41db8c308147028c6d781e11eb5028e0ea81d31c05016601680591b5e07747a14059805a074c0e88df080ab5d0c0e981bd1b8900b6000802d0146419c8348de50d56067c02a870120c6016472795f708ce413c1dc9409073a31ea02cc19f20ce41a4355862f1a7634fc56a809f061208c413294091f461dfc2f8867711861f34273819a80ab067c220906720d21aac69d8d3f15aa027c22a844f08ae0c24830823100aa09c428f83fd20c901567928037078608c483386ab0b9e18bc0b98d3b1a7e34e469e8ad5013e01547d194090be21dfc33b88c31182461c3e68863115a22740c4805903360f4c7d2865505de0bc417985130e3210ca0cfc03923c22b52051c02d00022b5422d82ad1fde1c0417f819f0e12028c6788f59071e57dca448e3481471c240008ad5005a0ab438082ff033e3fbc22d82291aea43ec051838f807205fc02d857522b650243bf83a1084e4534aa542ad8e12000417f84550882116c0168ad5013e33ec1568cf11eba36bc7ab85cd061208c41c783d70a3e3d6c1fed4090bda1dfc5ad43d79c6a08c43178efb0be20ff4a29438f95aa027c67d8cf1061208c47ae803908ae113c02a9409071e3bec3bf83a107ae17c45ad8f5a88671daca2842ad99f6115c227845b15aa027c0bf82291aea381401c8309055a1014138851f00be1bf48ad94092e7a1dfc1d090bd0ec6109e1dc8c8e855b2b5404f8cfb045235d4184803908aa43cc22b844f08820154a0482ad0efe0e841c783d72202109c1fc81fd29f1109e2ea803707a657a42cc43d780b600e40bf841f259a4cb41e084bb13a2323c8ad93df2a950e3e02d84a5095e034494592cc85ff00b456a91e10072067e6d782291c0905c62f685f11f8101d62ff81b8805b000401680750e0205c4792906720d2418c3568d3b1a7e2b5404f819f05fe0c262ba812c85ff419c3178ad504ca1a1c7d1419fa0ce41a483186ad014505c63848075033e000422d870102e1067e03a8001005a1c0422d822921f635d456a8cfb013e15d40968231014616847e1940906420e848c940a3861257dca444075805a110422a80751e4a419c83490610b9e028c832840705fd028e03a8001005a113c22b906908823c94833862f0146)))) (q (q (ReplayFast.packedGroup 6 0x91c14882932716517c37282c510a20a4c36f83af05550f5e069847b0e46109c2c98704875f0b14460847a848f00040b3824701210eb673181c31c690aae2c48a42848f1b7c16283ad051e4e2c1238e170bfa06e4155868b2aee25943b542abae765b4c29082aa848f1b7c16283ad08f61c8c3728851051e06ec35380d307ae1a2cabb842700ae5b741238ff30b120ebc55147238b8a172c7ae447b915a44021ebc3ad058a034c37288512d024e2cb41828f0dbe1a9c1eb823908f600e4058915b0e96026c2138975048e346c806844310c659fc2f291bd1cde347a23dc23910a206ec2c9809b2aee02c423d8041008a5aec44e459381a6109ca928975048e172c6e98409275d0eb61d6868d05290eb636f86c5075a385c49e43ad858a1b7c1d6874b0d8a18b401c85932aea556c4e6813311851b163628bc50f5e1e8c5e945938472549446089d8875b1b7c3a58263058a109cb40823107ae1b7c37286a70b26523c39095530759164e11883d70d4e179439183ad90fa22cc2c983ac93db27b472082451c8d27b6128824b1f2d27a66d78e050446374a4edc9d11e6e0afc73d49d1857a0b5475e49cda9f23124b4449879cba3eec123900492eb3c4477d82471c69230646080d890a3214487d493d927a3d6c6d781e31e8524f649e81d703b2380a49ed0b703b637c2498d1032016093c73149139e864afc85c48c7a00a3d5411190e891874654aa948c1839a070c7a148b397f231fa048c09102ce010c4598293231522ce048804302ce02c404d968323c20004459818b03ce0a3c41082389167059ca53817b11660a540f388b58e5a1e5c3a592c30c062d0a459c1671103010c147918a8ff31fe44ec462d8c5a2c2a144d14d2a9902ae498954c812300040b380ab05121384048476da94a2bec0db40d38eda3f0a048c0d305220a3c3538881012209ca456cf5b0446402a1d6d1011eba51247e142aba6220eb2048c6a701a61bec147829111024e2c15580392dc602449ab941724c206dc2d185af0e4a4922155d38b2d025a0c37d82ab0a5622b45ca92612cea06dc02285a322b646548d448ad82ca142c8de42ab896a592c5ca9261036e0aac2d1848525ce55e444ed4af075922061eb825f01365bb40588041008a52bc1d683f911021db432986c50c5b18b40e181cf1b5d220688391011eba40347028fc30b965932144c3bb051113de55a87a1156112a62a185572e0e02c2213c87b1cc90a26000816701a64e2cb40968301560a5421384e104722084144852b2da65c9c0dc42898472208406381ed0df659fc14483ad0a421c8c90a8750884f034c37d938b013655dc3a980b1095204cc0208039008a52bc1d6927d0f2d0eb61eb84f7220238148798407084e31b41d687a3193913de431865309ed21ee71a82231c8d1fe63ad80710f3331b455846c597a22f643d48bc28cab374c703824f1b31192e5218a470f5e28e2316cf5b1c0607047e044f78c5a0eb2214c4c51a2d08e611c947514bd06c6b898583294a1e6427b81b081b33f0477d81d91f5d02ae000816701a61bec8f0801100720114055829126b6237ca4985b5271603643a992c304ff121448984b481b3489415a92ba8157034c37d91e1008a00e4020809f0d4e0364118825b04b217e405591011eba38148798e6504fe3f0a055c3d70d4e192c32984290a8602aca55924507ae12d423183ad0c5a37fc72f8f5721ea52f47de462d884e0f445fc44298caa12d42958429277618b232ac4850a1218b60b29251172917e69a890bd0f2d036606986fb26b64e2c8f08039052a011406c8201051316b40dc92c52e7612d427a843a81b3524c09c935b0b6a169414a809f22d6237c8f080d91dba1c9406340d38dee1a9c144910721f63d74069900d0c6617e41498291271651ac7e1865527160a4487d91070ff21d4c912813319060d0c87485890efe2dea2fcd00d0c661bdc87d86a710f60a3c9c585f91f8618b432ace65054e590a316c2312dda381487481c100a61dfc32a45f9851e08c437b90fb0d4e47fc73290e90132119c3bf86230b36231c3f485f929ee3812153c1bf2171034e1448f5d0dee43ec88386a7013e47849c58039008a381487984010d8a0a4c14882a726b6524c46f8fc30c5a034c0e096431cc91b167028f5d10f609641478fc30382188c51d42898dee0a243628293052221449c586232dee218c2218615036a1db4440875310422952440d2250b122f22362c2890d8a21ec3cb86f710fa188cb7b42898d8a1bdc353809f23c24e2c0208039008a22041498291054e4d6ca4988df0c5a4534069862302720a2444e88ad088629544598f5f1c0e07044ec48b384a6095472e48ad9eae43d46ff8e5f0382590a069c0d3019e11f4284913e913b35c47ac90f11c023b6476e81c10232048c57b42899f7e37147de82890802324c64b87a1193122068f0804500721b1437b86a710f608c412d8259051e1e5c1eb864b0ca653f4144888108863d5c87a8dff1cbe119ca5e4881a1fa00147ac877f03822f6243dc62505291b1631186c4904321ec7e28f97049e3902362d6810dee3fbc56796f70dee3fbc362887d104121ee43d8b390492399a43ec29107ae2144221886290431bdc7f786c52dee20843fc885110c6110c52a887b0492088c7af487ba01e095472348639eae088c8034851a012) (ReplayFast.packedGroup 6 0x1ebc4ce43d7897654d425e42f3ab8234bc5e942eb85d61eb43d88bd085d72efc3d58bc2854b218c14e416784c21382069cda5114e52942fe82a481231d44295809280d7385ca52946c805b0b1408e4005805a0244000802d000a034c03583bb053e0a6c0f7826102cd01ae069806b015a02bc002802d05d6385c179439d8e1e45dc0a942f3858a1a944f4811f128e252c507852f2d39059e03a816681a70eec06942eb800a000427085cc82cf4404355910281a700040358441000a00b414f829b02ce06ec11880d318620bcc2138057073a1034175847b07ae1c8c2f786b10d7a11540ce8f5d220e43cc40380370d322184a0884ba85d7188417585bb079a22ec202439d800a0004618823103760ebc1fe82eb09ad0bceb9a84e085d718849a3406b80d600b4048d4a705e501d635886bd220d01ae175806b000a12f4048839d27165b4c03a895c873b0bac016800505310bae016806b000a12e425e83ed0122098412f958912f612a2035c001005a0014048886905d60e741eb91ff03de18fc2fe8de928fa06d439c806b0f2a155431e940e85d700b40008005012221a444181ef03da0bac3a5967f0df64d6c8f085a50b6a010444ed4af0e49220e0168001000a0244434829890fb51e491296d490d3098412c825f073a214456b83d508322aaa431c26110bf138461847df8072547a153c2a71f851f3655790b48ed72eb43d58bb08c7f17d4350869d211e18fc95a91a68df712f44288aab15ad1a967f990b904463d0a33ecce1148502461dd8090893b3efc804824921f9103620687ad0f6227aa206c9cb0f56274a048c02d000a0a6c048800509720004aca8c3080930124b8d8fae809301246d781bf1be102460168001000a059c118809103765a04b4180d310a2103424e83d709af1f3423d449d800a0004618861b0c521884556869910691036029805713d24c9421343d787ae43ec35e90f887af1b0c3639100875f27c44f387af139d0e761ce90fd0d5643ea1cec6b70d86441a0b3c2c5013e30c408ec797229a42f2048c005053e00b2002c3bb0009012655d81c11e85001601680050dbe1b94024809104c2385c175829481230124048802d000a1b9436f80af023a059c0f982eba5865aea0b3c52b2312234cba3411d809200b400286df023a14ac981411d800202440168005058a034c36f847b0bde1c8c372885100920fe42ba84410d4e14ac30488b911061dac147811d011246f4b938b9509fa140c099915f0d4a118c2c4849c823b14ac0dd88510d4e5aec1eb93ed00ce4f32024c091005a001437282c50dbe000405680af0d4e04740dd828f0092079c70b885108f60e7420487990d16164c213874b260614847d4930b075d012601680050dbe0bcc016811d051e06ec0488005058a1b7c05786a708f6034c39185ef00921a2c33f96390e5a182c96588b1233e0804b44808d0e96244c2138019009a4634b7a928f05d63faa024c02d000a0b1400080910dbe11ec3728851023a0a3c056857504721e6420483ff073a0ebc3a5804902ce4ec4ab8411d812202bc8c58005005a0a5434682610dbe1dac00040058122001425786230df5001604880ad0aea1104353802d000a1bec252844f08aa108c26b81bb051e04740be81e703da0e74206847b075e132e203867c823b00b426b828f0122001437d844f094a047421184cb02f622d2265c17b084615d43ef80d50e9604cc156411d805a135c14781bb0122001437d84a50846113c05680af0aea1a9c08e885f2d1201f4431817f042a524c8ad80290fbe16942d685b50996160c9554863884e11ec069882100ae1f3242fc4d7000a080208ec02d09ae0a3c0dd8091000a1bec2528423089e02b405786a7023a0234a0e801b009a1f7c2c19713061211ec06988210f991f7e0568575000208e4410840d842a524c8b585a5027252fc3a8840d0a0632ba3e6c7232db9047601684d7051e06ec04880050df6115422780ad0aea1104353839d023a524c8b58139297e02b410a85a5081a0c242a7c5851729103627e840c823b11ec06983af0e4617bc203811c89af024400286fb08aa000405784410d4e00b414a82310a9e045c26b825904be547c8c588c7084e11ec1d789e90062013c20395af10be21a444c87df00ee076c7af8f5d0c5e17b48e744d78a9e024400280af09ae023c8c580010a5e1dac2c197130e5a3eaa3b5c6c501b3036446090b7037e3d6a26bc4d701211c1627086c48a9f02440168295000a1bec2528423015a02bc2a7817d04be1c245ca454f8122024c26bc005015e135c8c5862c8a934fdc5ca44d7805a0a5400091790d8900163128004873b32fc65e830913d10016048802d0dee5d4ca538001052a00140be8259118e4ccc3628689073a572c3e64005812200b437b829509ae0014ba994a7000215249a88549266605fc2dc80d31226072c48845498d8a2aec7a181c11f5d135e048802d0dee5d4ca5380af0002023c049801b00be0424030854921325b9426284d726661cfc362850d1aba358c6874549812200b437b97530aea11842a78549086e187429792de8bf33d7c111900e800b00b4a5386f7000202440568e07000a27a412d8dfd0bf236649ac877f08ce31f465587af1951164e03293cc875f218c87942478526062a0b3c9ed130d024604882690316024600081670122)) (q (ReplayFast.packedGroup 6 0x30c20ffc42103fd09fe02a81a7034a0a0c0be800507820a94374870308b209fc002870308b201540be87610d4e06ec1d88d3f1a76419436e90610bc20114737888484ff1d84b1388350aaa17840e4827e8dd30a941e0805503461a3434483b1166a417c1b79240854b0f042e64283854a0154141805f09cf00e42734283854a188c02a817d000a1b543b093330f9a1ba437587390d8a1e6434482832d161174b7b47cd800a0a9437583c0854b1ce402a87cd07760a921eac3d515ad1f3600280550bf6175c0be83b90f9a1d8441047398c4a1ce43fb876100aa00142eb85fb02fa208641a8c308fef1ce402a80050f9b175c0ffc63503fd167e2cf8de48e7301540f783c08d9b116425e46b1927a067a34bc86300a918660be85fb0bae1864315426f84de31c234acf5f1c6a093c788400f8c76178c00741ff83fe30c2348c44108ba132c31645f78bee1ac487e462da1ea397c127900684df09bc24a848b18cd167e6e9821b1b5d13d669480588467108441a41ff8bfa05f434c8d10839313d4283942480ab001402a81ff0b3e1a3434581c904661964abb423383fe01542cf868b0d1a072400286d9246e4c4c3428635241648ac3ca41c980aa00142cf86d50db612240e481ff0d1a34a41198a31000a167c02a86db09121ce22cfc59f0b9b1b343fb95b110d10ebe1d786950d21167e1e085cd053200141e080550c6a19748a785a90b3e16ac5fb45cd83fe001402a86350d321a5c2e683bd04c64ca432e87cd051a0014a6388d72e16024c31694408f9b07fc00283bd00aa167c994869909761cb4aee45cd8c6a05ec2f18d10893b038c8fd41ff83fe1f321fec3fd0b9907fe0ff800500aa127432dd08f028512760ff849d0cb51f361de87cc8cb71f341de80050cb607fc9fa80d9033d1f360ff8c308cb707fc00280550c6a175c79385f523821a6cb08865a8ed726544cb87a113211ce636a81fc83ff001402a86db078200149e7800500aa1b6c36a81fd03fd1c8e1e583cd2c6d07fe02a80050daa1b6c0e486c480ab015400281ff0e5a5914077405583fe001402a86bd8c760eb6210865c80ab015435e870303fe00141d685e30c76116433146bd800a07fc1d685e30d7a0a3c45b91b88d7b00149fa83ad80aa001439183ad08b21c0a355c01726d10eb600281ff0c761ce40ff80050e46196402a863b02fe1af41d682910d5646e21d6c0550d8a0eb414a4739851e4d6a391c00503fe18ec21086628d7b07fc00280550c7618b4382829126b51aae0119697242a50ea1d6c1ff000a50cc35583ac80ab015435e87d9000a18949fa46bda94e01520a0c79f1859015602a80050bae46140ff4055800a015435e81fe80ab30c402a81ff0e46001437594730c76175c33186150f261bac3748fef02811b2601c82fe83f7027c91740558d9207ec39c86c900aa067a39cc6c900aa0ef4391c6250d891b2600285d703fe18ec375865c8d7b48fc69442aba8762574046427d84fa0aaa1fec6bd0f4a0ff2363c09b2591139e3128623011d12269e78004855741a4358906484fb1ae4364910283ff00149e781fe84df31a42448c7883ff0aac1e086c70f2e1d7c002863709ce0aac13e826f075e07fc22c8fef25fe07f20ffc72d2b1e5aac869852b274607fa363c6c705560f02363cc3109cf0aac13e862503f90aae27382ab000a1e5c21085788d7b2b843d583fc8d6f16244f344e785560eec61844a98952139a325c629008a569a2fbc6c70d6e440a24ec28d18610aae00286f11fde1bac13e82ab000a1bc413e828f052608e424e85892d2a2b6c219c7a315b10aae396820108421d44a82843284fb09f415583c08843177cb4c42f38ed62eba155c2f3055613840cf42ab84fa0bcc00286f105560a4451842ab85561272179c27d07820bcc00280d90bae50b490084590b5a16e42db88350f9a16241fecadb15ae1e7c56c41c5815a0712179c2f3078209f2179c0050dd6036213ec27d05d61af413e826f01360014a3980550392175c01c82f30c8e3fbca7c955b08420ebc61894cb005204142fb883484df08cc1378bee85e7016ca42823317dd09f635e82f304fa2eac3258a390e4659e213ec0050d7a07243748fef0bae0bcc1fe864b04fa1a2449593328c973e8c7ee824920d10ff611c861507fa4cca179c64b0d7a00140e486e905e6418cadc8fbe839307247d1940b20c90bce35e805504de53e4243915680ab0bcc02a8fa28d7b0a5442f86bd0e0a001437596ed0c591af6410873917de2eac00286f10dd61af4a4c888308ce0eb61d68e409107001437586f1293208e42c48bfb274e120239cc739053d21a63d68ad88fef2a8c39fc7ab154d1ce641080050dd61ce47208e471cce38d473185f10c66172c0e1873f0efa1b1239fc6a716a91ce6355864a8e471ebc52346fb80ae1faa355c0050dd61bc4316803929321af4233858912821aac56346bd9f8a440c0e18f5e8d574f649ac801f0161016602c92048cdf17ec2ff8fa112ba19da0eec1dd20ca413c0f18de48147028c7928de503b64192202c4052a6d18feb1a879889af49847d081b8864308fc8c983208953296c3d28a60884f0174470423384665c5a206c03d2a79101639f874524ca0bfa179c0550fee3c920cfc2f3033d0ebe20683ae85d70bac33743ef8a5658d470c83ee87fb16f42dc89a11336) (q (ReplayFast.packedGroup 6 0x2894ad586691446525446788cb119a0ecc51043b98a4e0bd4a718a2314424a3447388ef236e234429d86d3142e18143038b5d14290ece43c88e907d61364b0743ad8c9e0a1c0b483ad14120ebe334846d119652521d6c7570ade0bd4a718a07140a09fc9468cad11ce23bc8db88d123be1b4c4fd86050c0e2d744fc42b98c9a4a3213ec1250f7e1e741a4827d05720eb4af18283050e0bca141d26b090e0ebc25384a305050ec638d888c875f1d5c5408a1b01be19a41ba96cd2c3d0eb61a487bf024a0ae43ce82eb850e0bac179c32b06de2dca175c9ff02d2286a15cca8709d60774af18ad084fb04943df85270ade0d2413e8a731a4e538c17a8487184608e4af18a6914c629ac06f832b07a24b8213ec79d14e608e4af1827d14310ac629392f484ff1d5c06f97590e36281413f8a06854b2a04ad58a7e8507037c53e8a7f05031c6c13fc64d111909f653695ab04fa233c535427d94d2298c06f83eb097e144c990424d87220d8211cca1902d227f2102c7bf03bb08140ee8aec840b05a45074125840a08e40a58124847308143df879d15ba08e4b548ae08473451c1a48237846e28b4143926b090e0dd41d9885310aa46dc5448729235e1e2c4dd85390cce2b2ca7084a715822ad4a74844701bd08de544830314e9081650887bf0122081456e87b51bce0864143856f0f3a0d2469384870467379c5708a7515120a041b78a5f076649d442980b3019a59dc565421986220c2c6064205812228443da879d15c22a5c9128a892e7e29d20ffcb1b06062c4a0eec169145506c6099876308d62f8421f964a834f0e0454641a581be29dc54c87590a29059e0a58fd481cb489454440d382d228b2051c56f226e13e42c84091945a05a4508406589322a72000c00500010166351831480ab296c52e8a530926454c52b400f81224392002c05900ca0154002800f23fe108496186f10db6097c2c995f10d02198a048d0fd049a4022032c055001e0164002914f04be47fc032874b08424ab42d681b90e623bda02cc09100aa003c02c920f02fa532c01c94590146042c20292608147483c7d095d681230154007805900ca05f41e08091234a51e4a3585a30b62034c05186c505d654cc3a940d380aa003c02c8de900ca0244a35845b00aa003c02c8065012251ac13f40918782015400780591bd201940be800504ca4fd404d8091294a1c1461882370146188c2cf87f90a5e38749334091800a01649fa8055001e0f04032817d2bae521c2d185b101461a4c362406980220104a80405980d2015400780650122189406981e900b1034e048862509120812048c06900aa003c032809103e207a426b83c118623ce433b409180d201540078065000a10841e080911c2230c49e68753294a0ac43af83ae812301540078069078201940f5874b18621fcc39681b90ea21484ba4956080d3003c02a800504d601a40f883b90072026c2708c3125921c0a034c055001e09ac27083bd00d208143128c3080d3003c02a826b000a07ac034870300861b1a034c055001e09ac27087d8801f003c02a816700d207b4048406980aa003c0b38069012351bc2ff805f28d6135c048406980aa059c00782a503d207c402f80598cde458c0ff400f80aa001402c8069034a059c0d381b113b21f6c375800f0caa24c40ed93f50d29003e007893c80d301640d38167053101660d28761034e059c02a817d000a034c0349333087634a402c8a3080d31d840be89d90fb6016431d800f18ca028c2fd85d728d65244a3287932396005c03480e504321d1438a40d3834a1d840d3816700aa00142e681dd01a61e5c02c861908760bca0eec4f5095106960b381a700aa17f40da801d28fa001431a817d034a1b6c11982b8834b01540b381a728fa001411c86d524c207740d2896517290776a9781dd13b108e60b381a700aa17f40da801d28fa001431a817d0d3e08ce34e84212545069e13e876100aa05f4002842127de069c1198293000a1bc402a81ef258609f40b382390c7e34a46fb86551262101c316423380aa0014210827d0ec205f414195d304650a0e13e8055034e07bc0dd8167000a12a433086bd0caa24c422c85f70d2109f60028635034e1b6c1d641a782ce0014694828300b21d8402a817d07621e5c31b875f25fe09f452e870308b2069c10243b182ce0014694828300b21f6a141c0050782173436a93cf0409069600286d90daa18d40b383ef0f320ec46f28bdf20c9059e02a817d05060694130876102ce178402f81ed0eda30c436e93568bc30a0c00281a50bc20a3c9fa816700aa098449e87048bc3069434b816780aa0694141800505220a340b393570fbe14b4330845d08b2234ca1d4167834a0a0c0028291051a01540b393f50d61069e2f18662834b0a0c02a81a5034e017c2f092730dbb017c930852f2e4e06da2f0c055050606940d387d900be1cb4a1d9272834f069414180050bc2069c9fa80a30e09069e0d281a72c5e0a0c13fc00527ea09fa2f0c1a5050600140d3868d07721b1421dd3f5014509fe05189d8834f00140d2828327ea028c8fc41a5850601540be800504fe07a421092c3034e0f040d287610e0611640ff850b242a10ec25a8165258e2e520ffd309237a19da0d2c74b034a05f436c8723267e4c248de96d0834f015400281a702fa0f040ff87610466) (ReplayFast.packedGroup 6 0x149c1d684c511ca15c4467808d003600742ff873d0e6247cc0a38caf0b190eb63da8373822e00ec3e1879d0bc1031606287fc85e700ec3e18aa685d7233c2fb403b8f6a00ea152c57f2afd09fe28e88e504fb17fc04641a5ad124bea01dc1a524d6121c3df803b0f86049413e827f0cc22b7c5708ac32c9e193c152808907c62adc1d880de854b0a7c8da8a49030a3cb213fc27d0f7e0694935803b024a01bc3ce824d119e0a0c2118adf15c2254c5668ab701be593c327961f0e36144c478886d111e181c26a8a4901d2020c03e91e3020a4aca13ec03b14ed069601d83b90f7e09f401d856f024a0d242fb8d27082e09fc1528a13119e04cc293856f0f3a15fc0d28a7715322b0c62394ad244a0c4432691fd12c62a2a152c7bf00760eb213fc56f00761efc13e81250bee233c1798d27082e149c3ce8a770876052ca56427d80762b82119c64f0ca62e5a10cc03705bd0246398810b1962470c1b99579028e0bf4578827c80770d243ce8125012208643df803b029614a417a926b0ade538ca7484870afe470c01c80b1087a026ca838127257a14243aa84850cce08cc175827f253249343c4403b82961efc048812524d600ec25b80890f860a7c3308417282e08643ce8349238608cc175827f054900ee01d87c306c10dce02f91eb1f5509f62ad87132ad900ee0a583490f3a024410c87bf119e09f4935828300760dcc21187bf0122470c9358283075e0baa1b9c7570efa0dd41b98b6704fe2d445ab908b238500ee048926b050609f446784230f7e0864092879d007609fc175814b075f49ac768926b027215bc22781250072193c29487c30afe0a946c1829f1fb207b42ad807d024e3da47e490c10666041484f94c925650bae539895f150d0a96143864f20e10a0e22a941684ff0dd41b78b5f05062a1a01dc7310216470c01d8c9e84fb02443df82190f3a0d2411982378296470a119c23715b908663e9809083ff03cc6cd40918f860d8410c80910f7e07fc2b781250f3a0d2411981dd047205a469382eb050e121c39883af0bfe2824a7196d08467086404887bf03fe15bc092879d0692077411c82eb0e6217fcb6888cf29c6288cad58a2484331efc2b78d27090e02440ff879d0432077411c8169050e0ebc504824d094e09fa10cc09103fe1e741a482392d4a27da048c09103ff04941a485f7096607fc6f3879d04fa0a920ffc1250ade17dc2598de70f3a0d2456e8233043207fa119c2870a4a1644243877d046517fe02e806122e117de2fb801d2da117deb6886ab001a006c02d87088a7315a49bd91cd1bde14e447687768a77304c29d8c6e888f04c403d4405860a310a158d2dd187d04961588e0d080a04943df84468a774a8461e44478cc231cc1de85ff14050ac670681250f7e2a947068125080a0d8422382b11bce299c501830714f5111e706879d0f7e049420287b506c204e42b78d27090e149c17a88cf0afe0d243168a03088e299c5538a1f0a762aa454d8a9f098a32b4254830706261d5c1f5866914f628e443885f714a245a430d8b5c8c5b578c98a862c8c7f15ec98f462d8a76167a30cd68d1062037a2ffc14b1b4d17de08f8e24880b1ed43df8e0d080a049455245e18692111a2d6d29d226d167e50f859395522a9c53d80df2462159c22d458d943e2aa45538a8d14f64b7453344479552111c55344f595d20e1c58b44898e3e1f3a22dcdc92c291016706856f024a1efc2bf840502664a2405191372c96163427f850b09ea052c04d845b13aa274c591929d131202bc639445b8296193c4c48a0282cf059ca418c44834f069c5544405880a149c22d857f0f7e15bc09c84a9024a3834244853b8c9e2a9a244d5e31406052c4c4445b9c1a04943ce84891c1a04943ce845a888f1d5c22344f5ae9a4abcb0d44d7971a0e1c62144a9898a5a6a244cc9118363214b0f88f1111e4b4c1de8b2488b72a9c1a48757077a111e53380df0a2a280a202c4051c1a049455495e3034e37cc501811902963b2a0d3c1a7143d1016706812514ce3834092879d06920ef45538a0301be561c28a43bd8296048a0b3cfb502cd0ecea189274840b5d3c8604167a8722daa092c125040a1ed453b4125877a149c97a8391077a04943da8527076608143ce836102ce0bd420280df0e36108cadf88f1111e4b4c4b980ad015e4a7489f4405877a149c3ce8125040a0ecc3da816705ea108c1c883610692111c143864f1bce2a2c181924312a61012223c56f1a4e1c5c22a94ce82cf059c21dc0df2c3e23c444792d31425059e2b78d27090e0d240b394e30c9e2b0c2b4843b0ee623c443b925f159910ee38b814b23e5101690d960a877b0ef409295e32d520ecc102879d069228bc8a380df0e3610ec143864f080910ee1818a8a880b490c1b68a8a87df5694adf43bd8f6a08141dcca1302d228ba1d9c2050f7e0eb63da8ade85e706c456f424d8ade128c6934205849a04943df879d069208146f3827d25160a96539828714c627f4195836f0616210a13ec56f1a4e121c293879d04fa379c3ab82870c9e0bcc1d68a81054a19a4467949514fa232c1d988cc875b379c17a8a7f251a239c8db9731196d09f66f38a8709d60bcc4a5894701be09e490d8a5c840b049429387570ade1e741a4827d228e08e41028d27050e193c24383ad13ee5d6406f8cad0772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9429780150b521d3c3f786d8891f108cb3280c1125e123c4a243a98752001246bc14b12c1030600a80270b7e030497d48cda9f626a2366c72512d1163e4d789a902da25da23cc42308f2129439144c7803a108c2c094a9002a0f3426383cb004616a4b41858f119a1ed49a687b729ae033c89e848522a61b3422b878f0ab6260c0a487ef05362d3ca0448cd919a5a0a2c7d6830b1e233694584230dd2129489e458f919a5a0c1e58423269a234c2c7891c91a7245c13d894a919b5a0c21183cb269a0f242dd85a9282e530c14d458fad06535c89e8423003a008c067915307964d34297858f0d9a108c2dd85812952009c15a8015098e008c2d483090fde3c2c461c14b1e4123060ad958c886f10dc8cd846090571edc41548afa9d622ba1edc3db100a4b62449c133273e108c90d47f58e7645ea3c6c75d0e521e32232c7f5020604c40ae846511251e3608181312b361e3245dc133238e1f040638fcb1f22003245bc13b0182592a3c5c7770f1522d609891c8915f02bc0e244d182161cc48a384d101125482456c35910650b767a282dd2185229e0df8fc0911b158ca91488b8cca1154a4b45cf839a173a444d6a111123e3c1128f1e91130884116903a8d6305b4485426f8d6209ba442c2251c61220e9e98989044a3b22254c0a511be45ac2ad41a58b0612a4aea8559034a197226dc8bd09b51fe60858ebf05f1125e55584968c5b3aec31682d1057639da388c7110ff121e61e4842308ea11820d9cfa103650f6625083d8858f0b1c820486d8d42394a434c1390685218e3ac967289a31cc4297810b2476451c18084d128dd217e547973f14d5215638d80eb2901214e53892dd15251de63bc919490871d641a9883b81be03a4b0e4831a1c22802412cfb91b9e075c78448218b5e186c3978a58900325a48fe88aa8ffb553c3a847cd80fa5ca2388c7cd142e0e1438847f9951628bc1c18a608fef1d2c684840d1981080e29582028fe72dec1bd837f17c91d163a28b790e8a2fac1c18c368fbf06fc6de47d99f1243640eb8e228283050461446c78a5e1b1c3a5874d03ee4be2296c52d2a3d1f361c387108f4f193439492f28ef303e41ed87788f331edc9d24793ae7e29ca3c5c2a306a6426a38aca110e2a2b623b9c7590ee51de6a75915a8eef47f49ce91fa8ee70d4c28a476d800a44123a2c74516de0df45f2474586f2334239cc3532d611c560b58a2c8e2329341c48a1a8e17040c1c3921724611c1617b838510764c02381c4550bd51ba674484788dbb0ad44b446d3a342463436981288db307e478546d380322dda367ca2b0f4a28ba363d5d9081a048a0dac4d103691af62d885b70d3a3fba358d60115351a7ea4d8889270d1a5e3d08a968d2b5b2453b4691ad8a26c2101c72f24f500360638625052659c42f387ef279600340dc82028d07450438846818e520e14b5c466fa6ea34ca1d9c46b07665592035c1ed00d514c635985308cbf00fcb7146558c361fca292c5ed0a4918b616789d08c1f0784307419584ea065230cc1ed0fbd17fe395865e814f044c05345e189fa32ba2cec7c10b39167e1aa877885cb0d2c17245998a9622ba0e7c1cf2725164e2818d1e8b1b0b5c779453b8f6e2dfa292c6a916b514769c896da89ab07b491944d18e5e2a4225bc79f106112ce1a591e8832b06546e140c1819a108c06044ad8ece4cda253c7ab2b9100163ce8004892b125454d44479fea047c6ea443d8a5e5c9cb2a874b0e561874341443ba9ce53ca20bc575113e4aca1f1d0c51b0e06fc7b743d18a22037a1dcc64f04f61b3a1d8c25f24fd0ebe508816f154d0dce7d88efd03ae371a15cc7ab057102ae3d993fd01550a06098828085e7193ca5042eb8aea104490942b98ac651a42499378856300ec5ca4289a5ae0252141c20904ee4fe47ed81bf1f250a061be92a483ff47dc81d41a58c6a11ba016c09f0059059e9fe8288828f1e7c15c41258ad20492062c599018a200201dc03b1c3504961e885130e3649a426840c58b321e9c3d68ae0812330ec0b340858f4e5cfa01dc7b5028e03141f180c524d6121c2948147007615bc3e181250f3a15fc1a482830f7e021425b928b0122059c17581ff034a0eb414082b10c9a0ae406f853b11ce46dc44692310e363022140cb6317022e1c1408b8a834b315460c8c43088e2e32042c283018a14a401d856f0f8604943ce808529c6069411b858c85d732446428c1b188a2e3c62b83ad20e50ac66298c1725ba2a1a0ffcc7518ee30545c182b1189d069621192fb03fe069449580c0850700ec3e181470f7e31cc062879d0692052c8e188250b3d051e3da8147018a0a0c935414786921e743e1803b0f7e051c062926b095a128c1758237154e193c2c942eb991a323c6358c17190231ec3ab8513111612fc1f580e92642470c54340c58f86031401d8a02828f1f0c1b087c3007604940628147104a287a0a3c2eb15d103163da83af028e0bcc08b803b0ade1f0c092879d0692149c1b984c511ca0ec4495892f153a299c55485690c9a4a8441882b914f62a7c4738731236e17fc385808d018a29421d8c7bf00761f0c55243af828e1efc1798117007615bc3e181250f3a0d245528a9d14ce287c2fb94e3153e18643da8aa8818b49b406288c8875b159c06f4147822e00ec2b787c3024a1e742bf82eb0f6a) (ReplayFast.packedGroup 6 0xf568c1809f029205448f243cd87aa53b41e6849315790f36a768ab886d3147446e4283a24640b41118f7c840f3d9488a8223202d023e73c81191b590086009892a8037004c495801b0296008200dc01b0d62006c0b78df5120900861e68021138e081c00d808f137a0a0a047c34b030247a2010c3cd124a006c047820700420da407c88428043008410343cd879a0da61b4801a879b081c09c85bd02f616ac0c091950d990dce10d8e8a86d305bc48243678e2e0b0ea7380de840f081c485816d00350a0e0b7896e840f006c945816f12b5023e00d87af1299006e00d8940804305ec0c08020803758cc009801b125500860478eba8037250400d890b02d224640108941040e254c01d827502f624149968cb10f3a0a0c1618139232a247c4af894c858726dc4e3830311590a0e18f834b1775006e48c801b02fa060448f81132d81006e01d801a840f250401d801302fe060419e8207136a275c4e484b306ce2704912898a840f05fc0c0894100760cf4009820713860dec1c089b9244a25fa103c17f030200ec19e837506de0da44be9225136d0086010894083ff37049ff8e8a804305fc0bd803b1e1615bc29385b90b561644010925c811f05ec0c080258c5a276a010c4590ce5006e0bf8181067a05f45b48303138e0d6441640138b72006c2d58479002a16e401282c30036004c01085ab0b7a06bc1da817f02f606048a28f0d1d220ba40a582071349006e00a82c3007616f42dc817b004a004c010817d0b56006c1e689ad136207fc0d789a505061a443d58a731b4a1cb41498291134e4d3c4c78999011e065c1bb8372850700541e685b9004a0b0c0ff8013004216ac2de81af134a26c40bf818106be269c9cc8999052229cc32e864f098e44720ffc3cd03fe263c4d882c3007626b40bf817b02fa57146f586910f5629cc6d2962f13320a0c4d341ff858600ec1e689ad1362158c2dc817f02f605f42d581fd0c0a18943148a730cba26ac3d5864f03fe53621e6c3cd077d11d60a58bcc8847052c5f843cd879a00542dc8025002600842d585bd035e247a1e6c423079a0a4c48843cd858605ec13a8181091e342c21185ab079a4b042de87250b721974263894d0c9e264c146899f08ea2e6ca6689c4898f42b417490de891f0b0c21185ab0b7a0f343928521258200ec2478751098e1dac4ca899109c21eac36f8992898f16ac2de83cd0e4a148416192c1091e1d442dc803b052607e432e95e3098e0c1c4b589670f5625ba263c03b02f6004c010817d0302354c058814b131a115476086c30d6d11d600a85b9004a004c01085ab0b7a06bc263847506be268c6b044c782f6060423a835f0296268c520448f8a061cb423ac5bd0b720d7c0a58573295e05243b491d0884705ec0be8181030a0c147a28be71df10f36161817b0302235a161c5bd02f6009400985ab030224641e6842327e63b5439282c288471f0c1e6c91902fe060419e84a50b7205ec2d58005091e11d41e68423186a3cdc11188d90649123e48c817f03020cf4252800502f6123c9bf44a586ba0d444e3448f82fe05ec78585ab0b7211e63e0865c88eb05fc0c0833d1249108e1e6891906a205fc0c0833d02f60c9c5dd43cd92320d440bf817b03023fac78882bd1fe50f2e327832487930054b25813b226e018c06493cc85f7005417d41419666050461543a782121cf47d5812a84c715bc01d93b0825f15149de40cfa0ba400c10f90de818300148774027804e04bc944402786a201ea00ec01d074e008e1d590b8803b419c1d29056802b00540118423254e251200ac01d002a24ba011c02301822422011c0230ade58ec4a580230ade149c00a84230b02009c09993272eaa227c17a85910f3a121cb98891711a624bc4ab8951124658343d38934804f0054967892e8047005406091f5125d00760608980802b009c00e8e0d0182108c2db85bb002a008c3b480cf08ea04cc9cf40cf819e1bdc14c86e90c524d4c2ba84bc819f1c8c7f786df04c61af2011c015004e00747068423079a16dc2dd85bf0b6216a439696650f6e008c32e829912ba11e4b85879912b2033c43c894b13be125ca51912480471bdc989401588f2005439687b724221d4200ac4790266005401384230b02008c44f85750161009e00e8da52d060f342ba835f004e0f2424792252a064aea1e4c01d2d0615d41e4813908460a649cf84788793108c1e483cb22961b6caf8401d802a008c0588e0d018216dc2dd8575003a1edc913876926a611d200ed3c90aea0f241e6801d08c2033c23cce0d018211d6a5c890e819f108c2c08133113e5c2c23a8958803b108c2c085b70796008c2d4801d0cc619742ba934d094a1f0423c80cf02664f2444f448f851a0a4c37440c188461604a5485bb004e0ad42639683094a0f24a0b80150b7616a424787ef0e4a1b64060868f058a0cf2060c4232d0616a426384a5091e16ec1e494170e4a00543f7852f05ea03041af814b12c2163a36cd6830b52131c2528423091e16ec1e494170e4a00543f7852f05ea03043b086d906be052c4b094f08db316a42dd83c9282e1c9436c825b06791b662d480150fde1a3e4b483b71199129621184a50d1e3fba247c4232d0616dc2d4865d2ea612841e49417098e14bc17a8015003a009c68685750b0216ec247889f028a0524091926f2632)) (q (ReplayFast.packedGroup 6 0xec754905b0b1a133c5b28c2702d603c201ac2050882156c01a821b046a07448008ffb0b1a10da0e8c21b03a20d9474e8ea30b1a1aaa1b2c03705aa1aac0c48365206908d601b8e9b1ff240bc17086b0806b081422080351efe3a0435e8f48806b08142208391046a00d43658e830d7a3e1a01aca73006a3a0c16c8f86846b3d4473c84cf01bd00d61ff8a7303be00d47398e7d046a16da01ac03505b20f4c7b68f1d10ce08d424f455b8ab63dcc73f8f771e8e3dc436582d914e5156e10d8ff71d32409481182d5086f1b2c5394327a79e081422e845308b2117c2bc914f0c6e156c1af85a5088200ec0a4814b17c2594c36184370d2200246a095071a6a0c9ca0346c399a6339c69b8d431a9a0b8401986b08ab718dc31a85a5279e081422e845308b2117c2bc8441229e0d7c0a4814b2ca6156c361821b1a62348c696858d0d7629ca361cccf1a0a33d467786bd806a0b64358455b840a10dc348800912c2086c539855b0d76340235bc14b1da51ac608d80f08d57175401b81d907fe4cbcb474579840a114c22f86b1229e58641da84210af2052434784210d56586a2d6c0150b591746937965481e303c42e846b1840a11740a5898c82bf49d45f0815f227d1aaea5f84fd0e991a462ba80dd95e20372347c4f30a061d32339c2bd2bf118b6412862d03961f7a316cdfb03823d4a2dfd40706a216f65389381143116c61aa8b12898f00545f4865d0b7218d441a44b383ae377224ec01500361f3c0c585a50b4e2fda102c14b093a16f41af85bb0076328426385b1040a05042df9175244a08cc0b58b2702464ee46204233846612ca2dfcff1043e4114a0183271d4e0b6482645bd82821c741af83e6898f16c41da84c7028116c63e881408b1f27ec4ff93971401131ea53874a893b05043e884c6884716d444e42cd8846127484682cd21b9131e0a0814b06be081433084c71ace4374767804302a20b342c7908c898f052c1af82050282198424e85b105b2335c26345b7851646ec30845b186be05043308d8f098f010c0a8858e893b108c16c82bf2155108e7778ec305823b3a125c5ef1181081600a814103161f443e785a50b4e006c5fb82050f6e29ac53984990282062c3e887cf0086308c330803b06be05240a8956f0496105605884bd01423634acb424ba3de13f428192bc840b05040c587d10f9e16942d3820514e6308c45e803b06923084615824b0f6e30b40a3835f029652bc47388f11822309c8db88770892498c60f91f11815092e00a801b17ed081600a801b0f3a2fda0cfc35f13b905060a08205033e29cc6118661049633f467f848f1e32308c7b48cff00760d241af814b02a2105409180390b1e29941938f3c849719840cf8a73040a050401d834906be052c1258415984610540fd8da713f9105600a801b17e2046c5888b0d16262c1c9c0840f15ca14449e88b0e849705440a5835f0282067c5398c230cc24a2c091803923c24b64748824b1a923f84728858f02b641241938b608497086c725815b14310506102819f14e6308c33083b502823e3c21183b5223a0d7c0a58ef1082a046c125928b226e4894582849d098d092e016824b2075108e1da8661033e29cc61181411b2636447c78205091e40ec1da911d06be052c778811b082a092c9459225160a2c541bd8b0684974e2c519828d0ea639c40ad824b169110560df81d903ae3f5c8958e290bf613520a0c015076a08140cf8a731846198400d803b0282052c2118ba90a765c7c20a8b10884700540cf814b02820ed41028a731846198400d87ab175214ec589971f082b4adc6d34205802a067c3308a73184610541da90df0282006c01d802d040a16245d490cd2e3e12f2102cffd1b4a2ea46088bdd0ebe08146c482b2828300ec0a044159846359c6b2848f22890fb63d58a74833f0d7c0cf43db8716213c3f3419f87b6067c9aa91fa833f108c1ed819f26aa0ed415b918d0b4e1cd499e895d243e1d2a0cfc01508460ed40a8814b07da061420a83db003600ec2db85b100220adc8c682990b4e3b4c349819e8b634e2c2d845b782461fe426a81ad053116c693983b50cc200ec2d8822327a62c9a2d8c98915fa2c0457f87ab1b26163a211c14b07da10543308bf105aa52da1f6c4150cc20fb48a283ed02a2052c1ed866100760ed46778f4d1cf23d4c65085891e9212f42c780392cbe048c2d843ed82a2052c1ed866107da16dc2118e8505b23e349aa918c8b6f048c01c858e8b530b64a00458f95e202c495e801f2dad108e00a803b194210540a5866100362c9c0b58313023e0c1c08d8d9f17e200e41da92d922ca02c451e86ab2da6286a1f6c4f30a0a33fc667812707d910561ed83e70b6a24fc00891e087db046c59343db8cc2163c211879d0076052c4b0814902a211d42d485bd24f216dc65084c50b123b0425e84b907b6597c404841507da4af479c88bf2abd16f67398e771cfa3a1419385bbaa2a31643278c5a8b6f1e74330803b24f232842c48ec1097a5acc2d8cb2701d6037a23ac47505920b5493c82231fd111d684882231d2a0af4749442388460ed423a44239e1a451415f8422861b1b3c0b5830c8ab733dc67c855a8b5333bc67582bf199d163e46b9183029205441f385a50b6a190c39294bf27aa4782259cba30ca22e62247c35f07a911e69d0828d13c5) (q (ReplayFast.packedGroup 6 0x480a413cc892c4d1e9601d8ad88e4f159c41346c9803603c229ec14b1d71105e0a58ef087d346f4364426984d200ec538426984d20d7c39383e912ae28621f4c269007605541af94f087c7122caf341038e52040c47c83e911f50f263d2849308da14f2134c3611056105c1e48a65106a09a43e083bf05261f045199381149614bca9d837d07c509a620b87c104d21f248cc874a906b25c420b482b882e1f041e4801b0d2a4e045138736882f29cc1f68a730792299420b813100364e0441a882b14ea292caf985631095105e102885f0036052c0a480af23c614140848105082d217e9c083c994321c9c4ab8a1907921e7434a920d2e1613840888a750f5629ccb17868b2799003632a800c879328641e4885e90ef1a3443b472792a653ba384c0fb098a03d438480670e4d255e9458b09117705bc53343c98a42006cb61889313fa0f245328a750a32489400d85631496298c1bb88bb0e521c149df895714650f2600d8893040a0f241efc0fb07bd217e50c8959251627f4912895314ce4a2c4ad8a6310be299445dc13314ee29d43db819f2732292c9cf917914da0ae4539485f90be4894531485f94ca254c00d926311f2299c4748a7528d254a4539885f117628cc0578705116e292a4adc5110a322c3a4acca1912a60d7c5334957890e22fa4a9d28b02de27f2320ca7714ce0dd450c42178c82085a3fcc9530ff241c410e901a8ff308ac3fc4953a1d2401410f905e92a341c47d382451fc1252e3208214928b237c0af46038c06170249dc6eb0dde1d2a1ffc5c907fe17b4af541cf8b92101c0e7478d81e208120a7d183029d13be06683cc87d313bc1f4878c926b2b5c942879385de2b5c20a8793027215bc4a38aa50076077417d81528f272b7c54a8935150e10543c98a0e926b24d45078415882a4cb249acaa502d248945154931800a42fa3bbc0390082381408c8eda8d0f001480945bb8f3a5af46184345aab20d1220ac41314e6006c491879d154a2474b548415150e470c07485bb15ba037c56f862b8ace1c6c1ba87571bb11056b5484148b770d6456e441595ba257c56f44138f6e248c20991e302460424009841506be4e6c0e285450072478443444158026478c08481050a0a048c01c86d9082a105c2a2820502a5105609191e3021200e408291c324de14bc24f802902a2026c53991fb091210dc343815b177502760a6809c8827105453980f3124616ec21b814b0f6e55a45988413199a2eea21bc35106ba318a209cb31076e14bc0858731188245b457c917304be468457882b7086e23dc8a7815b0826346c66445bb882a29cc00d87c312460d7c1db9569166208348a38c4103562be4b7682610dd2071405086612b1254741e6820702b639841ae8adc841b04e41af80f701e655a4598801b0a5e4b948f0820d038a21cc08496a300c213441a089690e7a5d42268d1dd056a169c2d7872b0c56074220ac7b70f8629cc00d80f901ee14bc0a58145029a13441db8a8705321f34374809f25ca1ddc20a96472ade1fbc40044158f9a0714330849f258e12f424b93b70b761052497c0390db1071605781c492474a2c515491d8076539ca0b80f90ef2222cb3f4919915a1d3a48bc2630121244e7dd8dfd21c6439ca2390e8921f01040a291d525791fe61128fde8a5b445c80c822521cd049e3fc81230a5a049a1d8c13b23f624ec1d88bb29217027c184938a9213072ca3148e1800a442a46cc14d238916c62d88b068cff4534a9f867f0429234e0c28f4c915f1cc43cc8300902f22bc1bf93450a6a205a457d5a92b99005600a88ae8feb00543fa48cd802a5aba3bcc0150ef1232600a952c81930054064443d802a10f2152c0150549071600a81c4918b00549f74617802a185a393c0150e4d1c2600a870891830054a8d45e1802a178245fc0151a3922b600a9214914f00545fb489f802a34822c9c0150b2514ee00a853a8e6f005439b4693802a1a4a2ccc0150b31227600a971e90f300549a34877802a56b2439c0152d39219e00a929c908700545674835802a5392416c0152665209600a91d6868b00541a24477802a11da404c0152c051f9e00a92208fbf005497747d9802a50a23d3c015250d03d600a80f48f330054464477b802a1dea3b5c01525fd1d8600a93d08e6b00548b24723802a4c12374c0151c391b7e00a88c4835f00540d746d9802a456a367c01522cd170600a85c080530054014444990e61122366c5ab2b9d1b2e6d48ef503963c3a361c22d0d8637e40df8dcc8d87075c0e08fb68d7b1af47c1822120611af611682251e2d1ac635881d9185d1ac677d81cd1e851aae85b88a71eb51a468908fd1039a43322dbc7d90b6e07640ed8dfa8b6f494c7a9455b80761f12267caf3060a0c3c1898b16893f00546af443797760b7616e82d3059e3db21b2c35d06ae2f0a193cde723b90c762ef962a846b57ec551421b843633b46b482cb1a9d086e10d8ce91a05086e15e82d71aa90746297874e806b00d41af80ee806b4f3c102845d08b2117c2bc801b064e4ab4900865d0b86052caa3803501e302b405785ac806b08142208391006a03c475690791e5241dc82982d50236076418e969081e303c473a8f230d7a3cc2078c03701e2074483d8eaf0b1a1ac20e8c0f103a23adc83e82d50d55074601b858d0d561ac475840f1806e) (ReplayFast.packedGroup 6 0x175c90f83f113334d5c4c9c05f038914060ad8a2887e3117422c845f02fa345427d850107e25d3405786d88323178c0238190930f261c4c9899782fa0a441da8661132b5a8c0e2499385222fa430c8991851a1416297842b02564be498a85051d89261e3e18986931f49fc0b28111036d261e4c3898d8e2a262e1ae85bc930f097cb25498386820f9a466d037220e08847c5447da92604e423e48c5823e381245dc6510c9e2b023b8d5db02721b3c45d47338ad643a235ec2fb04c511ee35e847a8153237cb2480a904211b1e29797268d2b076478282251de91a1e09c8d328cff078c6d5456b8ad608941108f688ad73c4c116901a8707292c5ed8b610706301a2aec0390082048a23bd1310b4e44ba113c22719c9119622e965286f3177c22e8442868709a45ee8c1118560d5434341b386f215dc39492631b0a119447f410da7660d0a006d42b14e215ac533800d143206cc5258269244a298c945810d14ee27f453a86950e0a4cd45194343a44a04cc23b854713ca19ba0d9c269137d0436099801b0f7648349d2810d119a544a006ca750ad6299c3e0856b14ce00341488269078100362b58a67001a3834538400d8ad6299c1348587001a29dc3dd81b3149609a453283550412524c34341b38f7604e43b194cd278e0d0c399801f0cfd00362b18a4b0ad6299c13487a10eae1574531816b246227f447c88e90f8200343638a3303660f040cb8ad31e1208b43b88fd70e2e24ea2aec58702aa15ac533855d2a7616f22aec56b14ce161c0aa85bd2476157245dc47d10d115ae1c8856b0997161c26594f08ad750ac53844cba51622ec4fe447d82a601048f041c9a93a15543d9868b2a3211f40e488c484ff15ac13f443f887e132a457d5c5115d246600d89188ce706fc33944238b4a108a446c7a111191fce18f87f280d3010c03441cf8062073a21fc275087d25be0e68b18902f1e7c40b44ad8e2625ba157d5db0d9e0d0425682af0b8126060c0870f0b810bae68c82ea90fb097c43e45e18a061782172c30305c90c6601d809f06323c2a4bfc01b05f51f1e3e3819a92fb36641128d9692f70e1c604497787ce460c2d293c492eb3edc86a8179219125ce6fc82251ba11a9635289731e1e08b47fe4973844208947a6496f86763a7a4b5c22719ca33f41158cf0844f25ac113822d1a8d25ae6ba82291a750026a6280091aea088c678496791be252cb2b496583f20a724b1c6330132571a4afc9ff142613ac508495d8e62074220ece9f0bfe10724adc6f712b9255e19b90bc857b255c16b82bd1aad255e68282c119d50b2e6b582cb19dd251646b8968872708c4167839305da481c18b478d94825342370d1dd26ee5ab2364c6c90dc2415c82482bf1d651b86370878d057e3ad43548eb08f1b415435490588dc3412c35490468d931b2435786c11dd6429c15f90d68d93555c36482bf1dd21ad477646c9a14a1ad485446758bce1ff2318c7130ed114c6134803b061e0c4c59044cb9b6e077c6d6449f8f661cda24aca150e1628e210dcaf1043511d607b86e91f5621ca1ffc2691d8259a41ff44438e1e594a1ffc3ff1d023dfc16c8f4887ff0ffc77282d71d990ffe16a82e121a107fe0ff8f4107fe42ba21fc1e11a550ffe1708ec6875f1254551437195461264552414182822a92155ca21093628aa137c03b02821c2c1a38493144905065518493153d00ae1378293040a050401583b5003602bc056895b113e048c9378019055509be0158141003609a401d864902a22e54091926f00fa020c04481f32386478c0e8943b0a12041424f91dd00521554644809f015a026c3e28475287a0a3c3708ec104de1c2c1b88a411e890d1e01d8a290e162a8a141c331235500ae01582070536006c45b804312ad081e00d878c8373096cb25402b85260d84015964a82bf0ebc56c402b81361b24058804300720114147938b1bce05440a0802b040206e42d185af2ca500ae14786c92aee118c04d80b1008600e4022802b02a24e2c09d8de70d4e05240a081bb04d214c44a2820702be0d1c21f8471056a16bc0dc828304460ffc22182e1207a257c7cf44439d42257c74643ff9bc20b846d0428392c60a0c6dd8db71b6636d422183fe850718c43248965048a19d47ba828309963e124b2cf031e023bfc265c4430995258e78d8da91dea257e31782530ce914c6134833327cd081e09d8de704d219240af8347087e11c415a82070b5e06e44af8f6d1ece3c4c6d88efd1ed6171c298495f84463a5c170901e92bb1be43a5414183f2048c4ad94a7003618944ab80f10281255e00d826900760d8414d85bb2e625cbc41580f10f8a255a4adc03b172a256c14987150c9e28aa4adc03b172a0a4c40e864f0e29207640e8ad692a729e41048a4c8ab71b9c2ad470b8e1608dc4a949598dde1bac9304957879a12e4773470b8e1600ec0b68a8492a705a40aa803b29b9217e1618a008e1705b438547a5a93a589c05a470b82aa0e4401d870b172a1e94143959f2c722b5a3d2c1550f4a0e4421d803b0e160d84134830306da0d2441a898515ad10ee1c8803b172a09a438b871b08751c2e1c887a506c204e4134830306da055400d803b172a2b6c19587a30eae13ac47c89010e1653cc474885b054203e4ace96a701ce2af4acf80ad0fbd212e290918e906b1eb4a85482b8e5a)))) (q (q (ReplayFast.packedGroup 6 0x5f6b2581b9019a0f3407881812bb62494366832481a3055449189470a0a03c427740a38092019c24380a280931f0c033828d05220ed40249441002619f44ca8a3b148a126c521404983c6012204bc6a50322097411690ba80930124033817d051a0a441da80d11882025c0c186ad0c9e2a2453a8185060a0646352825d1e9d060e1488412812f025c5398a87030a0c147a6409781a2025c7a68f691e0a060c1768a88812f0a9c0c2801b090e1b0c11081910d4a097412d83f12bee265404b4191830a006c0df8f9d07e25bb412e8995038a54d404b41839eba3d347b48f0506ba0bb453140d1903e1c542de864f15e90126024817d0522198436683b5132a068466f82910cc20ed43668995034215d40be8c4100ce0a34297841301a2060c956863b0c7218dc13996ed101103462ba848703a2141c97c926f08a65bb40a2847f25b625a404bc0970922126c6124097983e124c60e40498522198404b81a102fa0a3414883b52c224ca4900863b0c6e09cc43492810091025e0be83b5131a0362033c09701a216ac1da828d27ea019c0c8817d0522198407887c30e2a51044c580d881a30ed4146809727ea06440be829101a2070c32e81430c6e09cc434955b0f8601220e1c09705224612068c097052202bc33040498d9a198407894410e2a501c1aa804880cf070c04b81a1032205f414682910d9a198499480f12bca02b422c845d015e09cc3a380d12ab6019c21241c3812e0a441cc41a1851a0a445f4920883230a44146809717d20ed4009855d0cc22654904817d08b2310422e9417038a042400c8453015a15d48a79619056a1edc29791e30e9e21cc0a285072dda11fcb76819112d214bc330845d08b22fa43a784fd0a06586c8b485c30342070c0e590951f5a3cec84e81bf0725070e7a48fb3218e396486781c30431072e0e58f651e020ba40e68bb48397076451941a19ef2432c7e78673214506465f681910245025e0f18096817f161c1774097841a1f0c04b825b04ba05f4146829104620ed4b2581cb0a0a1c5432781a1012602fc01c808b04c255ea05fc0bf1e9a070c7db42618a56107c3a08d8d1b16109a0d0c39100921b0c1aa8f4d03423c120e5c7c3012e096c12e817f02fa0a3414883b507e2157457c852f082615d40e28995263200641eb80f90396134405f8aaf2afa118484c840b0d2108363e1809704b609740bf828d05220ed413085752c96510405781c515f214bc4ca931907ae03e44bb820d1465102e1168f78839742d4866822d1e9106860e58db11b7636540ad82ed0be2015c0d0884d07150fc62ae91e084c3096c14691e10aba175a05fc1cd03b23c143548f06812f1f0c1da885102fa0a3404b8261017e175c35281d70126107c23d86b1039a1a5205fc3b502fa214404b8261059e0f6c0ad86a500120a3414892fb0aba28ac1f8840b044a08b43278ce31dea2d1405f81cd0ad611ea205c17d076a1a9442883f10f3a0a3404b845504c20b3c1ed815b25f60a44515827504e6199c36888d5114a186405f806f10de232c8db855d089e0024a0b8013038a5a8c25d85810d32102c5c98607096611ea205d49b173a2e44b1085170c0e14cc20546199682505ca4d8b3e87e30ed42ae817d012e098497d82cf07b6056c3528009051a0fc47ae8fc3037e0bb46208b3687e30a44515817d051a0ed432783f119e62d1402486b10d5615ae20f84b38e820bfa1f8c2231f2e06fc5a243db8ad6231a167ce3d10f608b44424261851a0a4404d96ed03ae09842ae812301e6004c3d388c922b212ea0ebc1d70d490986a20891101e1025e1da86a502fa0a3414884b908c6025c96c96ed019a1574a2081d7809202fe36189870d96072c1128f04812f0ed49c586a502fa0a34b258097288249cc0eb8049044a08b43654097876a1a940be828d052208c42ae80b1012e02fc13082cf200a088c7aa42cfac960b3c71a815b04650b3e1118e471f2e056c0df8a2b0ca22cea130c7331c7a3d747e1815b037e0bb402b96bf033102fe08b83b50d4a05f411883910ad602fc1678221045a3e740df8978817f15ac1da855d0162025cb2586a502fa0a441188391110a056c1198f051e320bb402b832307b602fa0bec291076a0964130825f07e21f0c0be84b30c32157405880a12a3a56244c7c3cd10a321444c78225045a3c524c7d02b04423dea30cc4b3051a2cc2259c1e302fa1f0c1f8825f04b20a3414883b50d4a14149ab964b288222ec0ebc73303ae264411084b283af27a40eb8f5c8a0b592c40f417d82fa078e021828d231505f61f8825f04b205f414683b50d4a18642b5850508f6263c442815b03c626644c341e383c6264a4c7c25904be0a34110822d03b2392c0ad898f1bba264e08f89f925f628524c7c17d1331141612c83f10c3215ac1da86a50f86097c14685fb0a0a263c9ab94411322088411684b2932322140ad8987023e27da4c3cda9044a36e2442c8851c79186612c83b507e21a943e1825f051a186423d85fb131e14149ab944113d2075c08f8f551c6a24f60ad89f68a0b17ec1da828d0a0a05f44c94619876a1f0c12f817d051a181430c89930aba02b429788728c334d5c49e85d7ac9651021f8c2910cc20a445f483f104be0a349fa8987076a263c2eb893d0c321f0ca2046199322175e9ab89970c310fc60be8291076a) (ReplayFast.packedGroup 6 0x43404f804922d6003c2c088df292604e476e82c50f86259c37c80c915061d4caba95172716242c2ba842b01fa4e6a064d3952a39003e3db800e80ab12e44c7400f8f82003c3e1804700920ed414c80ed00aa14bc3e6801309720f341f8885080ab0564064964b015e02b435082990e2a193c02a8455097618a4295955d025a05fca4980290e460384b18412d87b60b3c466815b04ae51ea02ac0ad019215d43508299025a058c46680550cd9058e05780ad0aea05fca49935b2c624e6c09c85a501c2178401491810cdd04b64288d8d1b1604b20acd57709720f34b258851117611f40fd8e6d222a05344c4893c81db1f0c024841301da55dc28240ed81921412007c7c3008e01241da86ef1a52198436684590532032400784130a09003eb2586a1001e19b40768159145254e452d400f815a02bc0078799115e187c0d4872301c200a2007c6a102c6003c38890ea801f1a8402a8e6121ca003c0bb41638d42058c02a8175044238e47b2824f02ef056ca3d41758e22405a02ac493093601543358acc82c7058c11087112039058e3888f6a82b338fc1108e4c81db399c28090ea8193035491b80f08027004c0e240bf8dd214bc3e640a3988207b48a340a18276032439a40678aae11c40b14047848e0ed4051818b03e64f3c05f804712e637c2023c3b50092028c0c581f3008e4f3c0c180bf03ce05e40338ddd1baa374c0508a7314961afc354825101da377c2b2897c81430b4c3e88de080cf060c0f981e702f217bc0fa81bb014238146fe85c505da09140cd80431016203c420889b00ce1f3c3e885a71c120b64160860b1b4637b4354956d01c20ad47038825211d02860bc85ef0722089470782ed048a0c8c0cd880b109e0e2c0aa815b1b3a03542ba8435117a0bb419182450bde066c405884f0716056c6ce8159071a1df44078841100e218440a8cc5198e1104709846107861724ae88e250c6605d43c0878302ee000c1e9840307f60c6c18b87cb01420aec26141799b9a37141128dbe817f0ed4051818b008e11049e7818303ce07cc0fa81bb017e066411281a102f2047c45e93d71f9905e6112844100a622f40e18245032205e416987d1223d070e0e181e3222106461c88190834308942208fb72182091445e8974833302fc1da80a30316011c9e7818303ce066485c90b11f5e0914a2382a92166203c22a889b2cce42d20ccd3cf076a028c0c580470882060c0f381bb023e066445e93d71f79066608f844100a6078c45e839121c60bb40e6896e817f0ed4051818b008e11049e7818303ce02fc7f98f97200a014c4b78807117a2184ad79006817f4f3c05183b50316011c0c181e7037605ec0cc8ffd1f2a068408b81cb1ff21afc05f820b81e2207a0e5cff508aa3fdca238dcb04a23ffc2b28e448343014c22081cb1ff211540f18ff683334f3c05183b50316011c22081830376047c0d080530332406c0e5901708aa40540f1c4072b5e00c4b7041cbacce4eb4ba541a1a79e028c08f83b50316011c220818303ce06ec1c888bd0fa23e647cf95af05a64d920ccc3910bde014c176945b00b2201c16882d310c222f4ad78e99271e409a0c1c1e703e607d40dd83910a5a06840cc903120163e6c7fd811f05da072c0c1831504a2094c41f8e49206621842b290291e7e22f481241cb85a61f4481a41998722072c85b8fc1023e0bb402982450332073640588410635072e1c8822521aa3f4c122818305a61f4489441a19c42380c1128dda832309140c1c053023e0bb418a86a30331019e1c8831680b30bb402c896e808f4f3c0c581e703e607d40dd80a302f601241da806711064e3c02381910342089422381cb1f2a0bec96c81831c89072e1c8811f1bc236fc16992d905da0c5c6cb883d233e082a0d0c1a12162047c6fe41a1808e4e3c0bd81a11f5e42dc6f88ff3048a511c45e90b28343047c7018e091b8a374c2e382ed0bde09140cd880f05f64b6444d8d990b9e056c3288b528323070c0c888c5217106460c881a1023e389a0e1d0c1023e383a0d0c3910322047c0508ddd048a37320c8cfb71ffa435496c824b1cb5028608f82d31c42373417685ef0f8d019e0c581f3014605ec1da806702460284aaa917500864e2c96c86d90e6a054c2b781a081434d540c581e705f2019c05183b52aaa0adc2d387ce80cf062c0f381f3271e011c03382f92a56038498a88bd27c603f2033c0a3076a019c23b833c80cf1edc023817b00ce4b6439a40678092064403387c30e89019e0c5804703e64b64058801f0142019c2bf87cf195a55bc07e842b0139019e05183b50092019c0dfd08f0f9d019e0339589202e445411290e48323010c0c892d92c9506461da80430316079c0fa80a302f64e2c05886d9003e06442a3939b271e34cca9588f683230ed4021818b0162007c2c381f303ea028c3e887cf0b4e0adc0c881a1964e558a0c8d2f903a1060e128815b142d028e02480a2830344fc4f2886682fb52fc068c5e10e9d028e38e935a80cf121c1e68419092d01260338487052201240c080a301a202fc565848d09222b044678ab481a303441488067090e01240c083cd02fa2504078417d892624dc07840d180ce012414880d08147019c243804903020a4405183cd02fa251c078417d8146019c0248291076a193c0be4181819a4e7c0b285572551)) (q (ReplayFast.packedGroup 6 0x4cd40a5930e82c71e7499681750efa0ff436389d902c6188cb5181b70fee0034148941b0fb5058e3ce932d0efa27640ba83fd02c61cac97c926f225e45249e5800d030a0c1479a8ef90546065c3ed970f0d2e4e0a0b1c79d265a27641fe86c70a5e50ec3a6861d0f92058c07b800d258206141828cef05fe3b1477c8195032e3c8c14887da82eb2a143d08a8882c714bc2ae931882b314bc07c94172bc649bc987803f269e4c6207fc15902ea255407f87a1129d03fe0bb892d02ea25540b180ff02f2037c91d891b1242253c96e93e1124d05e60ba895502c603fc0ac8577078613041e3855f0a2205e449381310eba14fc44a888711f2134c93180e9238624820bcc177125a058c0ac84cd0a2205d44aa80ff09820f144a79321124232e4007922682ef03fc0b6815882eb03fc0ac817502da24b20bac16312061edca638a2710f1058e07f815902d6241a09ed0e106cd03fe48680ff2516241a07fc0ff02ea24b207fc94f01fe249c4868159027a24e4099816312aa59b43db8179120e0a2428c82b91291058e0ac9225124213041e287a102c6241c28c863e81ff24340ac9225124204f449c8577120613041e28da529b603c489f8955120e253c49980ff0e5214643d0889107c5058e912892129b6246c0138926827b2434099890302c624b49cf891502f225540bb813d120d05de0ac9225124213041e28519020205dc4a74179922a489449087b71b4a4f6c0b38927272e246a0bbc5770e520e143d0931d2601058e0ac890d02c6240c09ec107249e04f43748df482eb05bc0ac416382de241a0acc9031286056435e890c82b3253c0b1894912860564496856f0f5a05d44aa875706ea05e449c8177090e349a0bcc9430ade349c0ba895502c625240ac892d12860f0c1e38487094624cc2b4864d088a21d447793dd06b2246a0bbc3c5078e19a494f846882eb58cc4a14163a856250a0acce0d1285050e27e84f1091104b62c88b9481db07ac8cc40c9928a09a2061c06701c225a400640bf801e0002051c58915250276051800f013a0eda051c3bb013b08140a4814b02a202749c888dd0bbe108c8cd92e70a064d3a04ec35f279e05440a58149040a09a44b08af10f821a3c21088028113193c118829b013a022483f866b01461734841846b0f890226118829b0c9e027409f80890146173484187c50ec602fc4a891c727c902fe4f2894a814700ec833835b2d6e2aa2044c64f04620a6c04e877d0f3e420c3e2803b20ce0d6ca0a8aa50c9e04fc01d823105360274ab28aa90cd6028c0448f0b037e41fa044c03b0afe19842b680bf0bc6423c04440bfac36050c6a540a384620bcc32d8fe2813b09e413d8aa4811341a41108f2e80cf22ac0064047808e1f0401a4063a00251747a840478f6e003c785835f001e3c2c8a28e9104d200ec0a58bf105aa0b6415f94011e1a4634b3480e3003200443a180472682470c024c09d27f5011e0939273288210fc33f8f2a801f011c02483b50f86003c064806701121eec031964b226e13e428480a310a202fc96c84970072564a05fd1370a1204cc2ba8435252a1e3c5f040a38cc21b3407840638b02018c05186610d9a15d421a80af2bee11fc3c784fb07ea243c39140a387b62144167815b145628a424c82ab22a6288a031c2990b02026c3a995752a2e5b54031938b07ea08042ba8435252a4ca43c8800907ca1182044c06701da032400785810f86011c02483b5014602fc14980c301361d4caba95172daa018c04483f5040215d421a92950bea3c9c34e86a507b60024230915f27f60f940a292f90139030e0618661086a57dc31a815881870f6c167815b145e285c1bf8a1c817f01243e08298814703b4064800f008e01241da964b2516489406180a30532483c43e86ef07b6075c5d340a3a26e1424b258067001e0124149808901e24a542d985b90d390226149806701921f0c02383b525b2198401c80451bae125c4284067801e1f0c02486f90532028c044964b0266019c89b8be108e613e42ba943d0c964b62044c7b70146012437c829901da032400785810f86011c1da80890aea02b422c86a507b600249fd8411028a04d400d889f013b501c05f809d023628bc8288a16813b2bbc1bf8ae281131be4a1e938b0ea60a6433083db00120b3c0ad82330112501c2df900d0412285a044c55d011202c404e812281470ed42a2855902a625fc05140bf87024e22051c559076a15140a9804100921be414c80ed01921f0c02380bf0b4a16e42da863702ea332c051940d01c21cc48f8918102c650f2051c3b5008e03241ed8049053203b43e1812d01460e0a0bac5590a8a054c8d0812d232a1c9205fc01b00921be414c80ed0f86011c1da87b7017d04b640f87150796501a05fc5590a8a054cab786312abe22b44b491ef287a16f405680be81db032400785810f86011c02483b52bb6151c19e88690272559c9cd87130aa215543b3804105f6038409681590df203b4a8e953502c702b401440ed8df20a6424380e105f6010413a879d0cce423c34e8593028617f41ed82cf01da056c0b180ad287a08cc04491ef103e1c5438b86d107de16f20b1c029017e06bc213881f0e2a143ca4a88d5114a507c625415988fe12041f986e30d3904b604d95752daa03b437186f92cad03b614c876b0401032602483b52926) (q (ReplayFast.packedGroup 6 0x49c44ff416786b20dac1818834814f284405580bf2d6e28342b1872d2406199c05a8a03130a56dc50785bb0ec604cc4fe858313f6241426285730a423b7405389ff06d65a9c42b885911a222942539223140e28141ef82eb0872219c10140bf815649c405a8361140227f44ff80b51406284405587ff142228044fe83592cd247f41319737141a001406f87392cde1ecc9e193f0816b27f40558da50f6e059c91293db0b1d02ae4fd80ab04f209ec13b8a03141e27e43dd8176815702ac05a8a031c1a02d4501800f13ee27ec5088a0d017e0d7c500816706fa082481085890f56405c50786e509c102fe50880bf01ab0d744fe40bf816a02fc50140b587222e541c8829b14220d6c4fb870b0f72165425880b501aa281c32996590de23992055c9f713f628440c18a0106fa0a04424881b140227ec1048191141e02ac7ef4191942228041aa89fb0412193c11741838306369450141838ec627dc508870b06b6060c3ce80050f5a1e5cb2c8a0f246a1e94727418394220d6c385906d0f6a519a0bcc3bb027b003c1db412181aa02d44364101a4e22e52038c39100e20d6426540718722132c3ab816300e204044ff832b11f223a4b0286491202216c2b18e1f0e2e0dbc0b689f7120a009c3be895f2d4e150406f82752e6e533c090959d140d048609985730a421614056857109b6474438488ad0c863c2a080c07102da48944fb4071a51601c2047c05b005101c6038875702c60e442c394f106b205d2038c16d0ac60e442c3928b14360cac47c88e929e201ec4144027804e023c6f3802700e20d7c158408f804e0d7c038808f020229ec0b789fe820304f4038801b04d20d240b1817914062a9cb4680df0ec2058c0388a0304d20d24013808f154e5a3406f8757060e040409f801b01d203ec0908b29116e2942090c5630a3223e447d88ff11d21fc445296051a4a04843298aa500de2a743ec919d153e508c54d4179811e01c413483490efa05bc508895f0ac6387c0bc80de827b04f4038808f143e05bc4fb413d80e2023c385816b140501c6038813d251628b209ec08f04d20d240b1875702ea023c1a4826900f604f42b18e1f00e2009ca6d8a1a827b01c4013835f01534a2c50f4071804e0d7c04782690692058c3858aa700f6444c4738071236e48c453d407b8e2e1c6c1614071804e0d7c3858aa70eae023c134834902c605d2013c08f04d20d240b1857b00e2060c3ae8027070204c403d8a890ac605ac4ff813d11ce23c406b91b7114a4a6c3c484ed09ca13a4333815d283e14fc0598467090e10bc2408a80804f01c4013819113fe286c2c28183011e006c134834902c62a24b46816f01be29ec26285731126254c52680a9102e14843de84db0f8205dc78f818514690646038802714365b1c0478163004e01c4544818314361d7413483492c3a03a46fa4027830609a41a481632e7e498c03d88f90a6a23a401389f7145a04f61348349027a1dd2013c18304d20a8c1bd834902c6498c47c884706520824474973f0036009c4fd88931422438406f4027804e09a20c1c183140206449458a1c832301c453c8387152e060c0388a79011e09a41a48163260223e447491130e2e1c6c42f418380e229e4394808f003609a41a481630a3205bc0b58307151a287454b968d01be14844498a4f0e0a0e1451b9293111a09ec24388bf152905e638b884a80e301c41b04175a38648ec41d407180e2489401d82370e2901c6912803b02ea037c91d9407011e15cc29084db24764894134816302f214640b581830f824db429b8a210126285403883131bf5060e1348205145600d432782b90b1628941ec82aa82f3023c3ab9225069227dc1c0813102f227ec40b92a5141e21143e088e716ea48620bcd22504d200ec1a48971103e00d4a34864f11ce43047b48845177905d6047816304d21c6c1a4872711e22294a4d88e7236e21143ab961d01d25a34912803b238628044fb838102620a043c4935d13f64a4c4b886bb103d023e134803b0692058c56c8757011e037cb46871b0e4e28344738845236e05d45499263150a48940858a29070204c4a13832c82eb023c06f803b15b209a41af8aa3068e13ac6f38a84811f00ec56c875702c6006c134808f06be2a8c1a38de7150a0dbc19588f9120223a442d85212b3a5a9c55e827907be22dc52d408f829600ec0b1857304d205d45068a932e7e2a1429084db0e625cdc390817914860c4c0c28cef11c6023a0bcc73106c200ec5498ad902c61df429b962d0f26205c52d41758076058c56c82690a4603e40ba835f1b362a4c51492dd24762a120bad28b068d058e0b181750f5210ca0bac77d02b21a240b1c1590efa50ac06241599c1a1df41fe879d02c648fc706877d07fa0034706815902c600141a8835d03062a5a0b1ce0d0efa0ff40b184f726da05d439486230a5605643ad879d04d20d7c0bb89d9030a0c4c0c887db04ee0bdc41c8837102223ec0f2806f26e205e4340963d0eae2a5a0c8ce0d0efa25c41fe417785260efa0b1ce0d0efa0ff40ac879d07f205dc3be815902c638343be815907fa1e74002800d06a20d7454b970f0307043438a417995961e8456341778c4a031c14987d10ced058e13483f91c1a1d6c4ec809300e20614189818b1b5905663ce932d0efa0ff40ac8cb90f3a4cb43be83fd02c6) (ReplayFast.packedGroup 6 0x50ac06b8291111200141d4816700121a34034416782c6059c01c810b24c21cc43118c9e82cf058c8a3942b01ae035444480050522002434681a081ab059c12e80090f6603520b3caf902c750ac1488b9502c64894b86800882c70a44a158b95244a1ecc004411193d2261c11682211bb901a68a681ae8023058c5544009a8560044148828f030601a40b380090dea061c12c819502220034267836524e6378a0c3c6ef01ae0a44147800d099e1a92004c009226e0042004cb470011059e034818301ae0a44147800d099e24c437c818702cd060e00480110bba179c89b84f90a161d3a034d28b0023220400485a70b46035c14780110db6177c32c938b036e003403491e125b209ca06cc4d71921004600485a701ae0044060c0c30dba0032008d42b01ae0a4414780110df203040e186f904b2096c00485d901ae0a4414782310d4e003406c818306ca065c46940d9800a03640cc8f62818304340e580c0802300242f285ab0b4a035c14881d7025e078c1f381e5039a0064008872283cb4ddc0a2834083c70f6c434809083af4d540e68041028a4784972809107b5073600691dd0049072e0c1800c83872224352800d030600120dfc0090dde10820d7c0b5001906a622a8b4a8343453400683570169065e04b822d032e3d4a0cdc16f00e106660028e690eda1bec7e341978ede0e5c8e9419584b605920c8c07b154d04a61ae835705222a9a004c28f031a003400482910252061c1ab835d154d061e24380d71e8606140c381910d4a1bbcb2c89308323035c11886a704ba096c12c90bb1cae3ebc02b96432dba18bc85b86eb217104a6147818d001a035c14882310252097412c81670de21bdc37c810d032242fc85c90bb216e03643bf852483230a3c14880d7001a06340b3895b25821be437b812904b2006c1ab80b506ca083c66f8de3115a0fa20b3d0b51e9206141b241298d4a1bc485a8f4904423fe2071c5f9119900261478291001a133c297818d01ae06440048167099e02bc071814501f204a20b3c00904ba06441478291001a133c297818d0036059c06b880128ee10f437a891882534ddc39285b50e1a260a071c8ab004a58ac8ee88050032038ca6a400982ce0a3c148800d0306035c0c884b1000a063444486f50dc60f6c00d84cf10ee14bc945809128ee04e419e8869115a246469992e51302152c07180090251064600d828f052200342678877031a059c06b819107b64d549458687012106461478291001a0fc4267418386ae0d74202836480130024213820329ed059e00d86eb0dde0a44147800d099e1084297943b02ce1ff428585030c6e195c31c8edd232e4e2c4974167899e22b4a1d410da16243041168f4481af0a4406b810d02bb009c5544147804e28ba06bc291104e035c090816f004e4a2c5094121804e1c2c51740d7824200ec38580d717420436148882681af0a44385803b024209a4086830f030a0d2413a8b9f0f46035c5b796131065035e01d870b173e1e8c21d8b9504d20d240a382a105c620bc47680d72476037a0a3c03b22da2e52090c121024b00ec0138ada82430a441b0868d08d5043601d828f1486043408ec133251205bc053410d85220a3c24a40d5813e047205fc0430db25cf205ac35d2bf900960128eba815705a4053c0ab1426029c8bc8a11016a280c05f8a0d0f5e02ac50980a7120a283c5ca89291412224c24980df2936228c46880d5140220ac333962481ab124c50880b514061ebcb3789fc817f02acb198a12816b02d40558a131b4a28040558a13014e2844482872d0f6e5994b1787950d2628245078545057221941e840ab8156280c013817881572844013877d00e22834a15856f0afe283c05580bf13fe48944fb837513fa0d6408680d5140204e46b790e9049a282433490eb17d245a206aca1100e2283429380ab05ea24140558a1100e2283405f89ff02c650ac50789fd0e62043406a80df054a28141ac8a0924b619a426e83eb11f223f4474887f09b25852086ca1100e22834a15864f141d035e38d872681ab28441a7816300e22834a158a0f017e27fc91289f70156159c9ee88e70a4e46dca8682f5141102fe508832b11fa23440558071141a50ac507856f049a28243348d27090e4a62055c9fd1422058c0388a0d2856283c503864d0afe15bc0138359028e56ac4738a09236e538c1958a0513fe049491280df13ee14841ba80ab0272311c87440ab9422058c0388a0d2856283c503814711ce46dc3ab832b13fe48944fb83750f12199c94d84e909da1cc4ad58a09108a035c2b48a0102620cb42be815d054210bc05984850a120bf2053c0ab140628440538a13004e01c4506942b141e56dc4fd866b06b60a6c32790690cb6419a055c0ab016b383450640ab816a029c50989fb015627dc1c4802702c6284406a90ee816b029c509816314221d5c4fd80ab13ee158c00787c1141e19ac13d91df024223f447f88d1114a52541dc9223090e4fc43028a050a563864aba91528157029c509816313f62844482922513fe2ca447e88d101561f04507866b04f6525407893f0815702ac06f80a7142627ec5088163244a27fc59488f911d2009c4fe810d106102ae91289ff014e284c0138163142215cc4fe810d0f162802053c0ab13f628444fe80b5140602fc4c28a0f2b6e029c06f871b02ce))))) (q (q (q (ReplayFast.packedGroup 6 0x656134819505ce01920cac23714f504de09b821f1fe1063619891da83031ad488d41758e865ba40a5817512c209a20bac2690e8606341af8af102ea476c0a5819707a905d60c68175001e1d0cb748180831b06343a087470e860d84198882b265206640c683610f6620ac0ca97352c9506560c6819503f2052c09182b0832b1ecc14f418d807606542ad874300760d8419887c50c3a18940c68180833312240c04197832e35ac68282d519b1065e0cb82d705c233520cbcccf05b233ba00bc017003258fa0cac6f50f890606134814b030245120c3c21b04d104de09b94c0830316a45f841758dce00d20b1c2bd059635420abc00d14e505062ba839c826f04dc16c82bf209904de75b82c11d4d04d628e92ac824b05bc092412b8afe153a094c05b00be09b410b8270824304840ae4115852a002414f4109829600aa07bc287002103d607a82d30582410a07ac2c7209d038e0bd817f1e150356b54801101c6035429481090256017c03e856f22de1054996926b007615fc9c58b31050a116407a864f148e33043a08227084d03d601d801c81c703542948109025601f42b7916f053d03562ae80f501e6006c2b7916f082a00ec0e2802901c645bc330809f0a5200ec08a80d501ee1a9208ac66111760072084c55d01ea006c2b7916f0a525aa401d857f09fe142c0848475038a027c24486610d4a03ee00880f787360f6a07ac01b0ade00ec0a991e302121b62071d6a9002103562448fd925f102ce7b48e6b22364444a5a8fc8810f299c032c0112c6601945ca801101662a34032892b130a021c0c080a1116e1a0cb0340b394f601940538307002224ac18f82a3010e04ec2a491fb14a20ddc84440a9ae4e1702032ca7b00ca2a34553835303222a8c2b180a906c20012054c8b50151022645088e92c3d019629780110e5a06445518aa701122a942e695bf11e22294447806501d203e4ba280de80cb2a94008924702721d8c551858325d6037c288941f00ca08d40a094eb2b8656648a94089930a00460088aa901aa038c50f81630ade2a748b780b301122a9453d8aa701be0eb43268729070e1d5c91884bf11f2112454d94e3153e1e1c0ab915481c70354131892b05f5035606a922501ed03560ae892b172a03d406f8103232a038c07c9417034e04dc09a87df07ba11740c6940907b60a7c06a829481eb03d4551855f00222aa453d8aa70eae045447c88e901f6061c55240f7a516021c49588b7014203da08acaa90eae0044495917f24c62ca450f8a8d14a2536c04388b681f750ac53d80111552057450f8b9501f6037c0818a67154e4b7454640fb94f62aa450f838728562a8c394801102ba12fc2af8511154e03ec918888d151a23e409c8613022a03a4ba28a66822b2a8c0a985430aea2a7424583af153e53ac991875325a903d60088aa901664894553875728562a8c5ca8a6706ba05d2059c0b301be489407a40b3816603e49128a1f172a058c04440b38a4215cc398815d1256470c0a98129154e15340998115089a287c5ca8163016503d655384cd154a287c0088aa90eae159c07a8a9f07922a8c293856f02c6164454e8487089503d650f80f50ade058ca7180b281eb2e543e28cb881c7539ca0b87792cfd02ce54d8aa5153a48940598aa30f8a12f45ca8f810216537caa296192a6d02ce54e864d15521d5c008808901be02cc8e180a710aa299a059c51315521d5c00880e925c61c6c53340898ade45bc5528a9d154e19342b48aa90eae149c2bf801102ba24ac48e84b714ce029c54f94e301c629ecb9f92a1151a287c09f80b3188e022452840e3923a15bc2938591090e45bc2bf873101c609fc09480f5026e311c26d960f063223bc14f867b11a24d8a0b1c8cf153612c4552856f00222aa449585270b220bd45538487153e1d5c1f5846d10e221ac528819501be0f7c48e888b014e058c28d89b3002e29ec51c87992cb90656008856f0a4e164424382f5153e2aa455384b1154a11b4473856715522a9c3ab84b1154a00440c3d60f14cd040eada8b948167379c53d8011155249d4b9880b3153e4ea4914878481f72aa43ae801106f61ca447a848724c615dc0d98103153d03de5288a9f14f62a8c4958aa90022138c0788a9c819b03dc8e14087810e02bc54e4087814e2e54043810114f62a9c22080871546146406680fb030705440d8836081f704cc55181530a860ecc3298a8d0eb20d540029605081e165c4788aa5153622944549541153d03360438aa30a3203ec53380df25a63fb43098a8d11425af44c2879d27d22a92043caa3015e2a742b080110a322a9c329922514f6021c54f848b08624e14aa0408795521d5c55180af153a158400885190e52033404388f4819b0e14b2580cd14a1021e0088aa906e20ebc8a88a510e0a021c51c41678036299c48e823882c702b407a412982a64f5436c40e38e620454226956b085101a62c185df093e586a004c881001a01a437a81630a5e1ecc00487310e9e1bbc06b80d50d4a32c4085847b0df221443718291051e08c4353812901c617b40b3825f035a06ac16783db22da119c387928b22ee060c18f88690fea1554ba885c309020fdc1fc86091162204c44c89630cf218bc80641838da6491438c8c51061e2cf20b3c06902c61ecc620800880d3059c034895902c5059e0df806981aa) (ReplayFast.packedGroup 6 0x1d7c2a284e10c7a02043f680ba81031e742708ba90ebe01ac342801b2d7a1cdc36f874b0bca02045a3920d0e5a46f4134868b012a58cc0a5817727164d5425a8d5b056e0ffc3c685890e8902062aa854511821b941df406b80360204035879d175258cc29d809304160812049c79d1752024c03480970065024e04080690f3a024c05a803280d703bc03587b10e7d03be03587ab0f3a2ea4b1980dd040a006c29d80f10e2903763ce8069175200cc04b80b582f62ea43af84e10c7a02ea035c0690f3a2ea43af84e10c7a0204035803302f602d405dc8a7031502d60358ba9012f15642a282ac80d72ea43af854509c258cc39696bd04d2081400d853b01261c5c3f6814b01e20efc2cc889d261a04bc25d966505320424aa882b3021e01ac4c48aeb163a2cac5968b030262159c1be859e8127495c5d4875f09c218f400d88a7040a58cc29583bf0e961dec2ed812f21260a62040d6330b9901a63ce84e126522ea42ac85510a8a006c034874a80671e745d484e10c7a5af41f39633000a1e74b5e83db072e00cc02cc0b5181e0d5460c40338f3a2ea42ac8545006625fc0a94033ac6600143ce96bd175200cc252835d06a214ec58f4033ac6600143ce872d00b20034019934900a900ceb19879d2d7a003401983ed06850166b19879d17525af4002801b0a7602bc05685ad0b7d00ce21b8156804b011c049807d0072027c0fd857502a604e42a68553061205fc3918217046203bc2ac805b00be01349e18129022a07cc00481bb03f2020405d8455004a00cc76b8059012e51340ce85ef2205025e403880b0ff6210406e80971e865a3c85b40dd9eaa5a3c87340978736037202ccfbb1f863f047d78fc51c820e6c0924033801201640198f05025a3c1a019c22d00663edc7218e8f072a056c08d8ae880b308c404b822d00b25134403880b0ff62104019839501ba435486480b3806e5a3a019cee1006602ca02cd1272236436c02c8eec812f0024118813d021a025c7c28e8700b23daa09ecf691d0a3e0c02c8f4c804b0124012412d9df23bf47818e2f074a04960ad86a917150436a26880b1082043471b8e2b1c7638cc02cc39502360162086c1251e960434354839502b62e2a092c3a501ba39f47b3811b0d52283a06ec2ed062d02ee2ba8153027203bc9e1897711162e52049c1fb0072027c2ba817f00fa051404985ad01761bbca45845901ba13c409640dd81de11642ba807d008e037499d8d270f8902ee04f803902fe01f42d680bb1729032e8c191e48177027c0a281fb0afe233c05d9183217a3b7495c40bb807207ec467808d00c20174049807d09620a6c023809f028a04540fc81f303da50642ba817f041e02ec0658d270a4e1154ba888ad0e7a17aa065c8cf0afe57b433292b88177083c0bf84f109fa15442c89509024a079438140938072027c0fd817f00fa011c2d680cb012602ec04640cb813e34a410a9133017b33ec4b583088127016c030805f013e07ec023812904e2083c049845308b21b5c23f8be90d36160c044854111b1024e05e8039013e07ec0bf85ad00b604a402f8271041e01f40238cfb12d62e5425880cb027a07ec03e809f007205fc2d68b9500b6017c138809301021e4413e9276827b1a6c293872f084d02f601c809f03f605fc2d6807d172a055493b409380fa024c05dc8cf172901f6023813c800f02ec00380bc802701f40094181807a4e320bac64f103d053e37984ba824f053c093415da0ce440435a910682ab199422a896c824f40440939080829f4044115821d2071049e1128fe481bb03bc19d91d4814345dc0a980e12a2502263b190bc8093460c06e83e6808f052c04480a102aa01240c18035040a00ec0c0804708262072024c089030600d410280a102aa003c0ba826900761f440a581810aea010c3e7818b029202b42d185a50b4e54440938af122ea0adc0ae8019103a1c543278048826f0d7c0a74127826e0b32050c14b0076060c0ca80a11246207a050c183030206540448035040a003c134803b0142193c02387d1015a02bc3e7818b0e2a54442d3815d056604da023c089001e05d41348047024e10b436440a1830606040ca8089006a0814007817504d202840239551024f0a0c578801b007602b40579493091e1e649a08d45024e5102050c183030202241028575032a00d4007817504d200ec3e882cd02921f3c0c5818d15e245d42d185a50b4e057415b8019009301243db863080931044a25954905d611bc05080492aad0656103808883071f04044418186be02220aec12324de07a4ab94147823e029a050d06f01421b0435791188143060488b408981120284158412589f6132430140a1814204940ae402b80565542092c0a10112049405340a18f660282089c0650622029a050c0a124ea0d82050c03b014232243e240a1a26e044c01d87c50e5a1e6c00d94310306051c050418386c2581c00d868327ee051e05781828113065438581750f3a065c3e9814712460664297870b04d21c6c0d08089035623c40d341ab914a223ca4d95f504de0aac1e788ea834f587c134408984d200ec044851127d259f20d0c70b007628a20a3c7b30e161f4c0a34197ad8e065c01d94f300761f142c1852f00361314a738573282e578c1d388e50db232248e841998e1600eca7a8b9e832f5b1c38587b3028d)) (q (ReplayFast.packedGroup 6 0x11940ff40bb808e024400f8ea5016a3a2c1118ef104d2177c76940b5816a0244023814b03164f3c0848ef0816b052c05a8091003e011c75290a11d7102d6048801f008e052c75283731d71024609c801b008e09a40748091016a27d405d87d100ba0c74b0c85df11ba054422985e90b5e1f9a05dc0b50fa2024405a89f501d204e4023826901760c74b0c939111ba17a438691d481770d7c08a80b5007e011c134803b02123e3c5ca82c90276379c8ee90ac816b03a40238269017e3b4a04bc10922590246074803f06be006c01d8761172900d61498034805b025c016809100ba04540848097012202d402382691f1e0b5420b40918296025c016804704d23b4c5e68091187204aa05ac097005a007c02382691ada400c7a9822321be052c76980911799025e00f80471fb24f3c06793cf1fb21f44041826905b202d404b8fd9008e14f205ac269279e3f643e8808305b2011c20b409784d24f3c7ec87d101060b6400f8047043e052c75240918a3a177c0488134805b00b402393ca8107007c023903f225a087c842402d807202d402e802d040a4e2c1498082805b02d402e804704d2052c0a8835f1da62f348c69669003200b404b844324722014968402d8296011c2d185d909aa00b205ac04704d2027422f845d0126177c0a584431799024e02386b704d1017600f804725d201747f3408f8072026c0474091815258aa045c5790229020e01f808a80bb007c02392e923ee543a016c7312321007e048801f005a0d7c01a82912a8500b6048801f0c760d8405a805d2559007e00f80bb0122020c016803b0372034a041c8df003e0cdc19a80831dba024a041c02d0105024e4fa935a805b0d7c00fd49306c200b400f809108f209a401d80d7033e0374960803f01260a0c0a583d52aa21e340ba8b7c81bb16941f3402d8122011c016401f812203741418093042608442da801f127d03760488479030e011c134896102c604dc01f841d21790366134803b007e22cc07580c996422cbc3d187a9165902460648091016a0d82048c14b0122025606483608123037406c87d101920cc400d804704d200ec4fa815126b6173404a85e9012203c4b98922c81bb0364064801b007627d401f80dd0142237206ec047013e255c064836101b22ea401f83310076037437e94310479037601f87d104d200ec2ec8625012e55443c68f210d8a22cc11483a320ea2c8206cc14b0192006c3b0809481a700fc5ca40a98036011c2ff85210151032602383be817f011c24e40bb86be02d605a8331019102d6b748047012a1d2419a8160814303c45ca4097808e09a45e6962b1da5025601f82b08123011c1348d591a0e0b2466d406d8722132c53840438086149c2b7942b1da21642024c1470221010e01d8e0d00860124352963301f5010e2938cad2dd2010c3df86750e95010eb7487cf0bce4a5c293803b1c1a58cc0248cad279e1f3c38f873109fa142c2f385a72dd222f42bf80d50ade010c0508591231601b47ec81e7053608c404880952ade5cf40a28ff1059a245c1128912812b149c2b7859101aa58cc2bf8139227e5cf43aa80df0022029cbac80d28123010c70680d50ade149c2c896330e3e13f428585a70b4a01242bf80910ade383406a85270e3e1cc42f393cf117a32b4b19803b02a6220c09c8b0f0b62245ca7f406d80763834b198043195a03542b7852700924f3c3e785a701421c7c39884fd0a16179c2d2806d012a054c09c89170ff1025670680d50ade149c2c896330afe02460a2973d0ed244fc11c801080db00ec093858701ea03dc49a404980763834b19804929f60042024c06d012a386c12c8e0d022a149cb19803b0afe03542b785410b2202d40128091040225a4310861b095a03640244091812a06e470681670176025c293856f0b2200ec06a854100da0454b19857f017e208404f861701b20244024913a81b315bc01d857f027257b43b840bf8c4206a42f540bb8a4e15bc2c8809500123b4204bc095037200ec70680d500da386c12c8115016a025c11c96331c1a004205ac743004a080204bc2dd1eaa43b416b90b080db3834b1980950012386c3ce825b04b208c4293801b007615fc65688bd0326050c7ec94a701aa15bc0dc80430b221fbc9c685a70e3e23dc050850b0a0e01b405f8755012e244c008835b06ae29d204bc097016a0364320835b0176278206ccc4d174902ee32781dc816b025c06c8c1b016a2c9204bc09709ea036405a897b16c502d61ae89e10a2a193c640409786ea0dbc5b68ae716be5d645b840959c1a50ac14d408181020d82049c731008e096417c921d267902061af811480d300ec29886c480bb0024694403f80ba011c040931b021649843988069228e505c20d803f2a3e0c02040c08100ba59a402396bd0fa60d7c09040838b0a160c090405d8296011c041812323c65bbc02e84e681070ef40408069081a09a40418115050a230a041c2050036052c0a48039015a478c073805d00510206023874b04d201a48cc88d7008e5954395924b2a6e44bc8f1406b804e2b82034c047029617440a58123008e4f2c041814b25fa14bc00d826900d24c2446d91e30dc204145e6802900d602b4102406b80761732034c14b24dd00ce3ce96bd00660d8406e403380d601a43ce801b0e6e020401985e70169020600d879d1752) (q (ReplayFast.packedGroup 6 0x3d740e9802f009e3c2c04f8d751af2009408b803500e63f0c3eb87fb035243cc85c85d50c1e174c0c491012212585c16a85fb0bb23b6c01d8617004d009600c800901163812004c00b0066002400c80391e16027c05884b1004a2382004c0191eba002c833800900be3f0c0de804d009200cc35380391e16027c732824300fe0f8487985d50162115c258914b11c2053cb6e91008013006402480330072002c785802900120232014c4af03f5002600c80e300721b64785809f00521ba40738009028202c2024c0190066002c78580e30cce1bfc0fd80550092015e00c81c480ab0064732800b20ce43ec3338f5d1e1600cc0fd95f708ce0b6c380805f00c23f0c0de8a3f26960092024c039011a189c9394033803200e400590671cca199c01990fb08ce1aec5648419090657dc24b83f524d60232019c0190072002c3338049006607c402f815d21720064785809f01c635d46bc80b1017a1b642ba81a32bda032c8748a8706760ba484b40338032012401c800b1e16027c7ae80b1035243cc2ea8032809300e4024801900163c2c04f8667016209c405e40498032002c8338f5d0cce147c880815d03aa2912005c0190cce002c70280511cca3d7408a8049037607b40fc8c5f1f86440402b82550fd5014600c800f00d6238488581f90526161c880807505dd012600c800b1c0a39947ae8173291a045488081bb03da42e42e585ed1f86514c4038815006607ec9aa938b201a197c319896321e60c7c1e18037112e0b7c38382b72c2d00ce00c81bb1cca3f0ca29880710c242e401c8f5d088202b422a90f3006e0f4c7d282df07f21334a6982d52c2e006c76d80e123ba4ae4014952b0f99002e037801900ce381400c8f5d1cca199c0448083022a06ec005805100920a6c66186f50065012600c823104b243a40248fc280a30064017804f08c6119c87d86f9035212ec25c90f307f21104028400b803206ec7ae802f1cca013c80680550882002c231846721f61be422a84bb21e60fe4028c5d52bdd002e00c824f013206ec07f8f5d005e013c0b9805101723f0c3f287e303de461c0058815220242e4b4780db0121015600c8e65201a093c04c81bb1eba00bc027935500aa014405c8fc30fca1f8c0f79187102a440485c968f0123258cb0b94d3063e463202ac01908c6119c02a86f921f5022e04080a681130064470808381aa029c00c8081823e42e2035c019001e0e8447040678032019a034c11500cf003c70688e080c712c4470405d809e09440ad80b70551014602b8255293d0126a29815b101a1fa40034047950e1024aff861106163cca01fc09f0112236201dc5d9130100d60e38053047e1802019c019220e06ec87d910118be10242f685cb0c1a22e43ee8051217100b688081cf117a43ca015c0190765005e00c8152801300640048f0b013e00ac0338017005a010437f87b30f8250c4a0a8267042e49d466081fd115e5024a7d91ac801300640048067002e006c061802d00821efc3e08115006600d404f949326b6237c8b591e1027216940a6817c806b00643528b950092006c04785f72c820592019c019002e07444ae872b018100b600b874a8057256c00c8f0b035200aca67852f00ce030c9b9402b8032005c78581a90bd6027c4b58cfb01c600ac0208145029a02c406880ca80570064033401f80320ea200bc0190c4a006c8cc80670186007c3a087470dea33ec785896b002e006404f8145029a11d4a8940178032185430e809f0c2e18948cc80670082006c06180290c4600344b4801706723b74a6784512ded007e00c86252332007c40c85ff0e620302013c64511b1007e00c86252332019c020801f0032030c03380c12e5603f200fc01900ce0104061953701f9006600c87d1017d006600c80270129006601f835f004e006400f803b005645140a58bf1023600cc064402b8076153c0a5802702a2006400f804704d200ac01684df00c6163473c96bd01b100b600d803b01420da2015c1390036011c01584210caa00b496086cf23aa0da2016c019008e00ec06385cc80570064023826900d20cfc2674027804e00fc01640278056052c1b08019008e00ec2dd813b022a009c19380c6805b0ac4015c019006600ac1488207006900ae016805d244a0d7c015913709f204cc03580190076052c14c859d07fe028c2c487f280d709a40a5878c80bb0d7c015805c805b0d7c01583b1005a00d402ec03f003200eca2094070eb609a40c28019003e00ec1898f0f04121f6a01ac01900760a4401f830d0e2a207c3cf8ada805b011c9ed91b3176e1c4c6c4402b80320a4c019801900760ff2013c027005609a2013c02d006a0064023803b004e30c421084c6804f1bac36d893b00ba006401d8689004e4574035405d8bbe011c1c7402d8102011c210801b013a117c229808b0dd624ec32b9391115a02a43a8961909e61c34b734019803202fc04980198106025c0a5814902a20244016804704d20ef45e69669231a471c00c80b5019e017408480ba819f011c1348ef11f1e0b5486f40bb812e00b402382690076510438a81850b6e18b47c7946b23fe193c1488504816b0de404e40838e2e020a04bc09106c1020e02387d103164f3c04b80828123052c05a80910272007c02382691d4a336c66e8e8b04463bc40a8919b0176198c8ea83330eca) (ReplayFast.packedGroup 6 0xd40168a2d00ca002201ac94d0072536c35e8034807300b401c80a700c64a2c0044039805a05a451680e5005a045c01a942b15ba00e45708a97010a29d201cc06f014e01ac5449633005a00249238107152e29d401c83030546004c8fe91e280df00b4b19816f15b101ae938802d2c66002201cc03906960d6454b406982d6029a033c2e700b9019603180aa80b7016c023400b80160642031c00b01a90046005801080c3002c080405d8016021a02dc00b06e10166005823480ab002c0624053801659f2028c00b053d013e005829c809b002c53d404b80162a32024c00b1545011e0058a9c808b002c50f404180162a9201fc00b153d00f60058a668077002c52840198016006201cd5a314e900d6005815e806700cc01c8035007605bc9458a048077288401a816d006600e6b198ab0806700cc55b40378cc215d47688d26806700dc2b7852724ba00cc3be8d270b0e2ad401a8935001b193c1ad800d00050076327835b0039001e22c800680672ad401a942b006500de01a8033156900d60058a9a8067066c558401d88b60caa006c6ed1da10026a7a8ad880031cb43d98001260e002400d80010f661cb4981874d105a1b5434687c9282a0072004c7b300021cb400d88430ea1000600596330a5e2e540058001001a0d5cb19801f0a5e1ecc5628113001100064c2800b00b20002018c00b172900be00585cc805b002c55340198032040a014c0190689005600c8014804f0064ab3400580320012012c0191c29008e00c94fa803b006478540138032421a007c0192161002e00c81788013006485f40078c9e000a000c0192c661ecc00040038032000cb198e0d21d2001c00840038032238403e8019000643a4003c019073642e2001c01911c2000c8838d751af243a4003928b143e056c732801125161e44043810b001209acab940098f22282c297850c800f0044080808680070024003800303ce003a001c01920ce000c12090e88007006400e800321f6419c35d80090046001c3338013001500760048003000e199c07686fe8027006400190fb0d7600240118007148a07a40f581a31c0a42e402391008013006400190fb00463f0c00e90670d76004c0048e04802700647e1801d20ce001c01e81f7220242e400980271cc9004e00c86670006001c0fb86ff21f6419c35d801307562a9200ec01d001f003c08a401d8032001c0128e05000643ec0fa91390059002e518968714b9000e014800b0006006470290b9003a047c0538a67228e0192014c019000601f41e04013807a05ec04d82f1002657942d6944280270064a7c80132599002e00c80070006419c0fb91010bda002c0f490b91f8600a4884804b1162467c11d90e88053060400340278032001c338880f1136012c9c69108801746d400340038032001c001800b1c09000e0338019000e009c0c78fc300a6008c08a81f52172440408f80290462096c4848e6521d2203402e87dd000601ca014d60900320a6c6618062804f00648068019004e01a2007c0190046003c470910b02b258cc52440278032001c0128e05004607d40f390b902e23f0c08f80530492067440687dd014e01cc03c95e300620fe414b90f2804b001c005c1f30015008e00c80070046381400c81bb004a419c0338114804b00640dd81e123324402011c0190376002c833802500464402012c01903be42e2011d199000d002e0358114800f00647ae80070016008c0128e0500b600640dd86472202076485c40258032076c0e981c10049008e00c80070046026c785906701c6002c7ae8d751af2009c8798037005209947e190e9073e00bc7028035064204643bb86b91db602c4885844f00fa00fc07b402f8032016c04781fb007204ec0e2944b09424b32014c0191eba001c005802721e600dc04d8f0b20ce35d46bc966b22d6242c3a9813f1bce57b442e92d903f63f0c3bb80351c09008e011800b000e0064033829b1986238425884ab2aed008e00c8f5d00463814017800b000e05cc118825f04b63f0c80685f128c618cc04d88070ff6009c87983c30baa225c0c487070036019ca69811521720804b0b82d50bb23b6c020912f234245dc3cc873b055d009e22a804525b1008e00c80072172008c0ab8019000e016c0058027220207e432340278032001c85c80230cce01440058f5d00ea442cb7581ed21d23f0c89a809b007202c440384550ff602cc8794025a0ce44048ff8fc28017006485c800b1c0a199c0129101004e00640058e05000e008c87d86670052419c35d81568053014412d800d12c9009e785805103f20452012c019000e002c70290b9004643ec3598156804700647ae961705aa006c76d80e1011d002e00c90fb0016419c01180251af2001c12d8d752e5a199c05288df2dfa04fc25491d90b4a47fc7e180531eba07040178bfd21e6100485c811f00ee1f548cf913521d1009600c8f5d000e47fc7e181c1005e4034040824928c620343ee805300e5008e00c8f5d21f6199c8808c5f0b9617b40ed84090c1a22e43ee90b9023e5d2a005c019000e09d4785800b0b423f0a005c0191eba074c87d86bb0013008c190400780323d7400590670012381401781d3004a00648338e650102006487d86bb08ce013c12180730faa1f743f088991046001c2cd828b06ea43a2012c0191cca002c83380091c0a)))) (q (q (ReplayFast.packedGroup 4 0x28ba001c0070022000c025805d015a02bcad0802726be22ba001c00b007e003402080112c66002402480070aea0d5415c864f00ba000c2878511034a037a005c05d00221cb400385750016012cae180248017003402080112c6600bc00480490ac61cb40038005008a002c085801318ba0cbc01d4013808200bc024856300660164a1088a111d25732006c0010021001e0108011008e001c24396330092016c24581c9007d002e008963300c1001e0089633009200140228069000e019c8e1804c800f019c02680112c660124074803d000200bc00380f900161a7c06f400780c20042002c00705ce017400696330012001c08e8017000a0b9c549834f003a037cb6185f3270647f4009401d81d2159c538871b05c900161318a93069e00141738a7127060c0c6fa80a7005a037cb9b96690025005e015800d823a001c0998009007200344a0801d0ae60bec00b401d81be13ac036400d800e002401c8035285624d400680df0ace0072006c56f1a4e002400693f280732b6c2b7942b1a4e2b7c0048037801a386a01ac0090f461ebc02a942b15b500b6549877314e1001e912802d0012013453c834f2516029c0b78a85285615bc5438d27000e29fc3268037000500b60048de7009a00b40b7819b014e491c545402d9bce247c35e8a848013) (ReplayFast.packedGroup 3 0x14c0748014801f000c00280631452001c542836d001229c41818359001d002e031801f0005001e02180070016000c0028009145229c401883592386042c07480f901be18ac56d8001002256ec02880228023000c003800b000a00c48a391c301f229c40048359145203a406f862b15b6000456b852f0036310402f8057036a014c9b7864d0066125c29c400b800600243ce87ad006a386c0008ad6800f000c0b6800b0006001c004400d800a002450c961f1455002e00180090f5e161c398800500c205b400091c3228e033491d810b00da03a407980df06b2218cb0e8a1d0eaa00a4011830103da013a003c0050336)) (q (ReplayFast.packedGroup 2 0x2a144298ada801f029c0008003000a0024006c07102da28ba000c00b000e000c0028009001e158c000800d0022286c5158a19143a01ec181923d06c623cc42d834c8023000c0b6800e801b000c007816d0002006c004800f0ac6002c03180051456286400c80df0a22003447888a5111e488c9f497450066) (q (ReplayFast.packedGroup 1 0x4a42000c003000a00240538001001a002c053800100c6001c001800500122a1456d8a7109d6006406f400b814e00040058063000e0014004800f1452) (ReplayFast.packedGroup 0 0x3001200140008169022e00c4a158a2b006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33274 : (runProg 6 (evenMask 217) (s33274,get4 s33274 0) p33274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 53] [40] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h72 h78 h90 h92 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R Z7595 u92 92),(R u1 Z3 1)⟩,⟨(R Z1039 u92 92),(R (R Z4740 u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1850,Z5580,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z6850,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z177,Z3691,Z7683,Z177⟩,⟨Z1210,(R (R Z4842 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2046,Z5775,Z2046,Z2046⟩,⟨Z2816,Z7196,Z2816,Z2816⟩⟩,⟨⟨(R u43 Z522 43),Z3886,Z7787,(R u43 Z522 43)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z4950 u126 126),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u107 Z2235 107),Z6338,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2890,Z7405,Z2890,Z2890⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4232,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1588,Z5268,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6600,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3226,Z7478,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R Z7611 u95 95),(R u65 Z29 65)⟩,⟨(R u22 Z1100 22),(R (R Z4775 u8 8) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1883,(R Z5627 u90 90),Z1883,Z1883⟩,⟨(R u124 Z2669 124),Z6874,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3759,(R Z7711 u95 95),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1254,(R (R Z4862 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2076,Z5828,Z2076,Z2076⟩,⟨Z2837,Z7224,Z2837,Z2837⟩⟩,⟨⟨Z589,(R (R Z4003 u8 8) u72 72),Z7833,Z589⟩,⟨Z1467,Z5016,Z1467,Z1467⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6426,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2975 124),Z7423,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z962,(R Z4414 u126 126),Z962,Z962⟩,⟨Z1634,Z5306,Z1634,Z1634⟩,⟨(R u49 Z2505 49),Z6751,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3267,(R Z7502 u92 92),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3585,(R Z7633 u92 92),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1157,(R (R Z4793 u8 8) u72 72),Z1157,Z1157⟩,⟨Z1943,Z5667,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z7086,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z340,Z3820,(R (R Z7744 u92 92) u95 95),Z340⟩,⟨Z1311,(R (R (R Z4881 u8 8) u72 72) u126 126),Z1311,Z1311⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6006,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2853,Z7242,Z2853,Z2853⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4030 u8 8) u72 72),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1515 u95 95),Z5203,(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u109 Z2314 109),(R Z6462 u95 95),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3083 124),Z7443,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z992,Z4510,Z992,Z992⟩,⟨(R (R Z1677 u80 80) u92 92),Z5378,(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u113 Z2521 113),Z6794,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3308 124),Z7534,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,Z7653,(R u65 Z118 65)⟩,⟨Z1181,(R (R Z4825 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1990,Z5746,Z1990,Z1990⟩,⟨(R (R Z2784 u86 86) u126 126),Z7139,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R Z7768 u92 92),(R u65 Z440 65)⟩,⟨Z1327,(R (R (R Z4903 u8 8) u72 72) u126 126),Z1327,Z1327⟩,⟨Z2206,Z6298,Z2206,Z2206⟩,⟨Z2874,(R Z7268 u95 95),Z2874,Z2874⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z4088,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R Z5236 u90 90),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨(R u45 Z2331 45),(R (R Z6540 u92 92) u95 95),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3145 109),Z7459,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1008,(R Z4644 u126 126),Z1008,Z1008⟩,⟨Z1779,Z5521,Z1779,Z1779⟩,⟨(R u113 Z2554 113),Z6816,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3382,Z7574,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3501,Z7599,(R u1 Z9 1)⟩,⟨(R u22 Z1044 22),(R (R Z4744 u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1856,(R Z5588 u90 90),Z1856,Z1856⟩,⟨(R Z2649 u60 60),Z6854,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z187,Z3708,(R (R Z7689 u92 92) u95 95),Z187⟩,⟨Z1219,(R (R (R Z4847 u8 8) u72 72) u126 126),Z1219,Z1219⟩,⟨Z2050,(R Z5781 u126 126),Z2050,Z2050⟩,⟨Z2820,Z7200,Z2820,Z2820⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z3976 u8 8) u72 72),Z7792,(R u107 Z547 107)⟩,⟨Z1418,(R Z4981 u90 90),Z1418,Z1418⟩,⟨(R u107 Z2239 107),Z6348,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u49 Z2902 49),Z7410,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z907,(R Z4248 u126 126),Z907,Z907⟩,⟨Z1592,Z5272,Z1592,Z1592⟩,⟨(R u16 Z2455 16),(R Z6628 u95 95),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3235,Z7482,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,Z7618,(R u65 Z34 65)⟩,⟨(R u22 Z1108 22),(R (R Z4779 u8 8) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1887,(R Z5643 u90 90),Z1887,Z1887⟩,⟨(R u124 Z2674 124),Z6880,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7727,(R u65 Z237 65)⟩,⟨Z1278,(R (R Z4867 u8 8) u72 72),Z1278,Z1278⟩,⟨Z2081,Z5846,Z2081,Z2081⟩,⟨Z2841,(R Z7228 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4008 u8 8) u72 72),Z7844,(R Z615 u92 92)⟩,⟨Z1487,(R Z5034 u126 126),Z1487,Z1487⟩,⟨(R u107 Z2275 107),Z6436,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3018 43),Z7427,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z970,(R Z4432 u90 90),Z970,Z970⟩,⟨(R u16 Z1641 16),Z5329,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2509 113),Z6780,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3274,Z7511,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,Z7639,(R u65 Z70 65)⟩,⟨Z1161,(R (R Z4798 u8 8) u72 72),Z1161,Z1161⟩,⟨(R Z1966 u6 6),(R Z5700 u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2734,Z7102,Z2734,Z2734⟩⟩,⟨⟨Z344,Z3825,(R Z7750 u92 92),Z344⟩,⟨Z1315,(R (R Z4885 u8 8) u72 72),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6112,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2858,(R Z7248 u92 92),Z2858,Z2858⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4035 u8 8) u72 72),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1519,(R Z5222 u90 90),Z1519,Z1519⟩,⟨(R u109 Z2319 109),Z6480,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3099 124),(R Z7447 u92 92),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z996,Z4550,Z996,Z996⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5392,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),Z6800,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3320,(R Z7542 u95 95),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,Z7657,(R u65 Z128 65)⟩,⟨Z1190,(R (R (R Z4829 u8 8) u72 72) u90 90),Z1190,Z1190⟩,⟨Z2017,Z5756,Z2017,Z2017⟩,⟨Z2795,Z7144,Z2795,Z2795⟩⟩,⟨⟨Z459,Z3874,(R Z7772 u95 95),Z459⟩,⟨Z1361,Z4927,Z1361,Z1361⟩,⟨(R u43 Z2217 43),Z6306,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2878,Z7283,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z783 16),Z4104,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1576,Z5247,Z1576,Z1576⟩,⟨(R u45 Z2337 45),(R Z6562 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3153 u126 126),(R Z7464 u95 95),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1018,Z4696,Z1018,Z1018⟩,⟨Z1784,Z5532,Z1784,Z1784⟩,⟨(R u113 Z2558 113),Z6824,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3388,(R Z7578 u92 92),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,Z7603,(R u65 Z21 65)⟩,⟨(R Z1089 u86 86),(R (R (R Z4749 u8 8) u72 72) u126 126),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1870,(R Z5603 u90 90),Z1870,Z1870⟩,⟨(R Z2653 u60 60),Z6863,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z191,Z3716,(R Z7696 u92 92),Z191⟩,⟨Z1236,(R (R Z4853 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2055,(R Z5788 u126 126),Z2055,Z2055⟩,⟨Z2827,Z7215,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z3986 u8 8) u72 72),(R Z7799 u95 95),(R u107 Z556 107)⟩,⟨Z1425,(R Z4986 u90 90),Z1425,Z1425⟩,⟨(R u43 Z2243 43),Z6384,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2934 113),Z7414,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z933 u90 90),Z4294,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1625,Z5279,Z1625,Z1625⟩,⟨(R Z2483 u80 80),Z6698,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3242,Z7488,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3569,Z7623,(R u1 Z39 1)⟩,⟨Z1148,(R (R Z4785 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u45 Z1892 45),(R Z5649 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),Z7069,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z3793,(R (R Z7733 u92 92) u95 95),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨(R Z1301 u90 90),(R (R Z4871 u8 8) u72 72),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2089,(R Z5862 u126 126),Z2089,Z2089⟩,⟨Z2845,Z7233,Z2845,Z2845⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4016 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1497,(R Z5052 u126 126),Z1497,Z1497⟩,⟨(R u45 Z2299 45),Z6444,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7432,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z983,(R (R Z4462 u90 90) u126 126),Z983,Z983⟩,⟨(R u16 Z1645 16),(R Z5338 u126 126),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2513 113),(R Z6785 u95 95),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3284,(R (R Z7523 u92 92) u95 95),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R (R Z7644 u92 92) u95 95),(R u1 Z90 1)⟩,⟨Z1165,(R (R Z4816 u8 8) u72 72),Z1165,Z1165⟩,⟨(R u70 Z1976 70),Z5710,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u22 Z2750 22),Z7114,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R Z348 u72 72),Z3829,(R Z7757 u92 92),(R Z348 u72 72)⟩,⟨Z1319,(R (R Z4890 u8 8) u72 72),Z1319,Z1319⟩,⟨Z2176,Z6182,Z2176,Z2176⟩,⟨Z2864,(R Z7255 u92 92),Z2864,Z2864⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R (R Z4044 u8 8) u72 72) u126 126),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u22 Z1524 22),Z5226,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u109 Z2323 109),(R Z6496 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7451 u92 92),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z1000,Z4576,Z1000,Z1000⟩,⟨Z1742,(R Z5410 u126 126),Z1742,Z1742⟩,⟨(R u49 Z2530 49),(R Z6808 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3326,Z7553,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z161,Z3671,(R Z7663 u95 95),Z161⟩,⟨(R Z1199 u95 95),(R (R (R Z4833 u8 8) u72 72) u90 90),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2026,Z5763,Z2026,Z2026⟩,⟨Z2806,Z7169,Z2806,Z2806⟩⟩,⟨⟨(R Z485 u14 14),Z3878,Z7776,(R Z485 u14 14)⟩,⟨Z1377,(R Z4939 u90 90),Z1377,Z1377⟩,⟨(R u107 Z2226 107),Z6314,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2882,Z7289,Z2882,Z2882⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4116 u126 126),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1580,(R Z5256 u126 126),Z1580,Z1580⟩,⟨(R u109 Z2360 109),Z6580,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3179,Z7468,Z3179,Z3179⟩⟩,⟨⟨Z1025,(R Z4714 u126 126),Z1025,Z1025⟩,⟨(R u107 Z1819 107),Z5547,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R Z6839 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3434,Z7586,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R Z7607 u95 95),(R u65 Z25 65)⟩,⟨Z1094,(R (R (R Z4771 u8 8) u72 72) u90 90),Z1094,Z1094⟩,⟨Z1877,(R (R Z5615 u90 90) u126 126),Z1877,Z1877⟩,⟨(R u124 Z2662 124),Z6870,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,Z7703,(R u1 Z206 1)⟩,⟨(R (R Z1250 u72 72) u86 86),(R (R Z4858 u8 8) u72 72),(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨Z2063,Z5795,Z2063,Z2063⟩,⟨Z2833,Z7220,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z3998 u8 8) u72 72) u90 90),(R Z7809 u95 95),(R u16 Z576 16)⟩,⟨(R Z1437 u60 60),Z4997,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2249 43),Z6414,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2956,Z7419,Z2956,Z2956⟩⟩,⟨⟨Z957,(R Z4370 u90 90),Z957,Z957⟩,⟨Z1630,(R Z5290 u126 126),Z1630,Z1630⟩,⟨(R u49 Z2490 49),Z6739,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3262 u95 95),Z7494,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3577,Z7628,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1152,(R (R Z4789 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u109 Z1925 109),(R Z5661 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),Z7076,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3799,(R Z7737 u92 92),(R Z323 u8 8)⟩,⟨Z1306,(R (R Z4876 u8 8) u72 72),Z1306,Z1306⟩,⟨(R Z2099 u72 72),(R Z5871 u126 126),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2849,Z7237,Z2849,Z2849⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4023 u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1509,Z5198,Z1509,Z1509⟩,⟨(R u45 Z2309 45),Z6457,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3044 107),(R Z7436 u95 95),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z988,Z4474,Z988,Z988⟩,⟨(R (R Z1673 u92 92) u95 95),Z5353,(R (R Z1673 u92 92) u95 95),(R (R Z1673 u92 92) u95 95)⟩,⟨(R u113 Z2517 113),Z6789,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3298,(R Z7530 u92 92),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,(R Z7649 u92 92),(R u1 Z104 1)⟩,⟨Z1175,(R (R Z4820 u8 8) u72 72),Z1175,Z1175⟩,⟨(R u70 Z1985 70),Z5728,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2772,(R Z7131 u92 92),Z2772,Z2772⟩⟩,⟨⟨Z352,Z3842,(R Z7762 u92 92),Z352⟩,⟨Z1323,(R (R (R Z4896 u8 8) u72 72) u126 126),Z1323,Z1323⟩,⟨Z2201,Z6228,Z2201,Z2201⟩,⟨Z2869,Z7259,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z730 16),Z4056,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1532,Z5230,Z1532,Z1532⟩,⟨(R u109 Z2327 109),Z6530,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3115 45),Z7455,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1004,Z4588,Z1004,Z1004⟩,⟨Z1768,(R Z5417 u126 126),Z1768,Z1768⟩,⟨(R u113 Z2550 113),Z6812,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,Z7567,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3680,Z7671,(R Z166 u8 8)⟩,⟨(R u22 Z1203 22),(R (R Z4838 u8 8) u72 72),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2038,Z5769,Z2038,Z2038⟩,⟨Z2810,(R Z7192 u92 92),Z2810,Z2810⟩⟩,⟨⟨(R u78 Z498 78),Z3882,Z7782,(R u78 Z498 78)⟩,⟨(R (R Z1407 u92 92) u95 95),Z4944,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u107 Z2230 107),Z6328,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2886,(R Z7401 u92 92),Z2886,Z2886⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4206,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1584,Z5263,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6588,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3183,Z7474,Z3183,Z3183⟩⟩,⟨⟨Z1034,(R (R Z4735 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1837,Z5561,Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z6844 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3488,(R Z7591 u92 92),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R Z7596 u92 92),(R u1 Z4 1)⟩,⟨(R Z1040 u92 92),(R (R Z4741 u8 8) u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1851,(R Z5582 u126 126),Z1851,Z1851⟩,⟨Z2626,Z6851,Z2626,Z2626⟩⟩,⟨⟨Z181,Z3694,Z7684,Z181⟩,⟨(R u22 Z1212 22),(R (R Z4843 u8 8) u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2047,(R Z5777 u126 126),Z2047,Z2047⟩,⟨Z2817,Z7197,Z2817,Z2817⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z3895 u8 8) u72 72),Z7788,(R u43 Z531 43)⟩,⟨Z1414,Z4974,Z1414,Z1414⟩,⟨(R u107 Z2236 107),Z6342,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2891,Z7406,Z2891,Z2891⟩⟩,⟨⟨Z883,Z4236,Z883,Z883⟩,⟨Z1589,Z5269,Z1589,Z1589⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6614 u95 95),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3229,Z7479,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,Z7612,(R u65 Z30 65)⟩,⟨(R u22 Z1102 22),(R (R Z4776 u8 8) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1884,(R (R Z5630 u90 90) u126 126),Z1884,Z1884⟩,⟨(R u124 Z2671 124),Z6877,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z231 65),Z3761,Z7718,(R u65 Z231 65)⟩,⟨Z1255,(R (R Z4863 u8 8) u72 72),Z1255,Z1255⟩,⟨Z2077,(R Z5830 u126 126),Z2077,Z2077⟩,⟨Z2838,Z7225,Z2838,Z2838⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4004 u8 8) u72 72),Z7837,(R (R Z612 u80 80) u92 92)⟩,⟨Z1468,(R Z5019 u126 126),Z1468,Z1468⟩,⟨(R u107 Z2272 107),Z6428,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z2986 124),(R Z7424 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z967,(R Z4416 u126 126),Z967,Z967⟩,⟨(R u16 Z1635 16),(R Z5308 u126 126),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2506 113),Z6755,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3268,Z7503,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3586,Z7634,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1158,(R (R Z4794 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1955,(R Z5670 u126 126),Z1955,Z1955⟩,⟨(R u113 Z2725 113),Z7091,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,Z3821,(R (R Z7746 u92 92) u95 95),Z341⟩,⟨Z1312,(R (R Z4882 u8 8) u72 72),Z1312,Z1312⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6008,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2854,Z7244,Z2854,Z2854⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4031 u8 8) u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1516 u95 95),Z5204,(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u109 Z2315 109),Z6468,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3089 124),(R Z7444 u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z993,Z4514,Z993,Z993⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5380 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,(R Z6796 u92 92),Z2522,Z2522⟩,⟨(R u124 Z3309 124),Z7535,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,Z7654,(R u65 Z125 65)⟩,⟨Z1184,(R (R (R Z4826 u8 8) u72 72) u90 90),Z1184,Z1184⟩,⟨Z1996,(R Z5748 u126 126),Z1996,Z1996⟩,⟨(R (R Z2785 u86 86) u126 126),Z7140,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R Z7769 u95 95),(R u65 Z446 65)⟩,⟨Z1329,Z4923,Z1329,Z1329⟩,⟨(R u43 Z2212 43),Z6300,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2875,(R Z7269 u95 95),Z2875,Z2875⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z4092,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1573,(R Z5237 u90 90),Z1573,Z1573⟩,⟨(R u45 Z2332 45),(R Z6552 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3147 109),Z7460,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1009,Z4676,Z1009,Z1009⟩,⟨Z1780,Z5522,Z1780,Z1780⟩,⟨(R u113 Z2555 113),(R Z6819 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3384,Z7575,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z7600,(R u1 Z18 1)⟩,⟨Z1068,(R (R Z4745 u8 8) u72 72),Z1068,Z1068⟩,⟨Z1862,(R Z5593 u90 90),Z1862,Z1862⟩,⟨(R Z2650 u60 60),Z6855,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z188 u72 72),Z3710,(R Z7691 u92 92),(R Z188 u72 72)⟩,⟨(R Z1226 u8 8),(R (R Z4848 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2051,Z5782,Z2051,Z2051⟩,⟨Z2821,Z7201,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z3982 u8 8) u72 72),Z7793,(R u107 Z548 107)⟩,⟨Z1419,(R Z4982 u90 90),Z1419,Z1419⟩,⟨(R u107 Z2240 107),Z6350,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2916,Z7411,Z2916,Z2916⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z4250,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1593,Z5273,Z1593,Z1593⟩,⟨Z2456,Z6658,Z2456,Z2456⟩,⟨Z3236,Z7483,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z35,Z3559,Z7619,Z35⟩,⟨(R u22 Z1110 22),(R (R Z4780 u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1888,(R (R Z5645 u90 90) u126 126),Z1888,Z1888⟩,⟨Z2677,Z7038,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z239 65),Z3767,Z7728,(R u65 Z239 65)⟩,⟨Z1279,(R (R Z4868 u8 8) u72 72),Z1279,Z1279⟩,⟨Z2083,(R Z5852 u126 126),Z2083,Z2083⟩,⟨Z2842,Z7229,Z2842,Z2842⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4010 u8 8) u72 72),Z7845,(R (R Z616 u80 80) u92 92)⟩,⟨Z1488,Z5042,Z1488,Z1488⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6438,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7429,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z979,(R Z4434 u90 90),Z979,Z979⟩,⟨(R u16 Z1642 16),Z5330,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2510 113),Z6781,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3278,(R Z7512 u92 92),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z7640,(R u65 Z71 65)⟩,⟨Z1162,(R (R (R Z4813 u8 8) u72 72) u90 90),Z1162,Z1162⟩,⟨(R Z1967 u6 6),Z5701,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u22 Z2744 22),Z7103,(R u22 Z2744 22),(R u22 Z2744 22)⟩⟩,⟨⟨Z345,Z3826,(R Z7754 u92 92),Z345⟩,⟨Z1316,(R (R (R Z4887 u8 8) u72 72) u126 126),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6118,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,(R (R Z7249 u92 92) u95 95),Z2859,Z2859⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4036 u8 8) u72 72),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1520,Z5223,Z1520,Z1520⟩,⟨(R u109 Z2320 109),Z6482,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7448 u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z997,Z4570,Z997,Z997⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5401 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),Z6801,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3321,(R Z7545 u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,Z7658,(R u65 Z130 65)⟩,⟨Z1193,(R (R (R Z4830 u8 8) u72 72) u90 90),Z1193,Z1193⟩,⟨Z2018,Z5757,Z2018,Z2018⟩,⟨Z2796,(R Z7148 u95 95),Z2796,Z2796⟩⟩,⟨⟨Z475,Z3875,(R Z7773 u95 95),Z475⟩,⟨Z1362,Z4932,Z1362,Z1362⟩,⟨(R u43 Z2222 43),Z6308,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2879,Z7284,Z2879,Z2879⟩⟩,⟨⟨(R u16 Z784 16),Z4106,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1577,Z5248,Z1577,Z1577⟩,⟨(R u109 Z2356 109),(R Z6564 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3160,(R Z7465 u95 95),Z3160,Z3160⟩⟩,⟨⟨Z1019,(R Z4702 u126 126),Z1019,Z1019⟩,⟨(R u43 Z1789 43),Z5537,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2574,Z6828,Z2574,Z2574⟩,⟨Z3413,Z7579,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,Z7604,(R u65 Z22 65)⟩,⟨(R Z1090 u86 86),(R (R Z4750 u8 8) u72 72),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1873,(R Z5608 u90 90),Z1873,Z1873⟩,⟨(R Z2654 u60 60),Z6865,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z192 u72 72),Z3718,(R Z7697 u95 95),(R Z192 u72 72)⟩,⟨Z1245,(R (R Z4854 u8 8) u72 72),Z1245,Z1245⟩,⟨Z2057,Z5791,Z2057,Z2057⟩,⟨Z2828,Z7216,Z2828,Z2828⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z3988 u8 8) u72 72),(R Z7800 u95 95),(R u107 Z557 107)⟩,⟨Z1427,(R (R Z4989 u90 90) u126 126),Z1427,Z1427⟩,⟨(R u43 Z2244 43),Z6402,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2937 113),(R Z7415 u95 95),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z4298,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1626,Z5280,Z1626,Z1626⟩,⟨(R Z2484 u80 80),Z6700,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3258,Z7489,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,Z7624,(R u1 Z43 1)⟩,⟨Z1149,(R (R (R Z4786 u8 8) u72 72) u90 90),Z1149,Z1149⟩,⟨(R u45 Z1904 45),(R (R Z5652 u90 90) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2694 49),(R Z7072 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,Z3794,(R Z7734 u92 92),Z300⟩,⟨(R Z1302 u90 90),(R (R Z4872 u8 8) u72 72),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2092,(R Z5864 u126 126),Z2092,Z2092⟩,⟨Z2846,Z7234,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4019 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1499,Z5053,Z1499,Z1499⟩,⟨(R u45 Z2300 45),Z6446,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3037 107),Z7433,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z984,(R (R Z4464 u90 90) u126 126),Z984,Z984⟩,⟨Z1647,Z5339,Z1647,Z1647⟩,⟨(R u113 Z2514 113),Z6786,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u124 Z3295 124),(R Z7525 u92 92),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R Z7645 u92 92),(R u1 Z91 1)⟩,⟨Z1166,(R (R Z4817 u8 8) u72 72),Z1166,Z1166⟩,⟨(R u70 Z1979 70),Z5713,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u22 Z2754 22),Z7115,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R Z349 u72 72),Z3830,(R Z7758 u92 92),(R Z349 u72 72)⟩,⟨Z1320,(R (R (R Z4892 u8 8) u72 72) u126 126),Z1320,Z1320⟩,⟨Z2177,Z6188,Z2177,Z2177⟩,⟨Z2866,(R Z7256 u92 92),Z2866,Z2866⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4046 u8 8) u72 72),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1526,Z5227,Z1526,Z1526⟩,⟨(R u109 Z2324 109),(R Z6504 u95 95),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7452 u92 92),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z1001,(R Z4582 u126 126),Z1001,Z1001⟩,⟨Z1754,Z5411,Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z6809,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3328,Z7557,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3672,(R Z7664 u95 95),(R Z162 u8 8)⟩,⟨(R Z1200 u95 95),(R (R (R Z4834 u8 8) u72 72) u90 90),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2029,Z5764,Z2029,Z2029⟩,⟨Z2807,Z7189,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z486 78),Z3879,Z7778,(R u78 Z486 78)⟩,⟨Z1378,Z4940,Z1378,Z1378⟩,⟨(R u107 Z2227 107),Z6316,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2883,Z7292,Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4118,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1581,Z5257,Z1581,Z1581⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6585,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3180,Z7469,Z3180,Z3180⟩⟩,⟨⟨Z1027,(R Z4716 u126 126),Z1027,Z1027⟩,⟨(R u107 Z1827 107),(R Z5549 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2591 49),(R (R Z6840 u92 92) u95 95),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3460,(R Z7588 u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R Z7608 u95 95),(R u65 Z26 65)⟩,⟨(R u22 Z1096 22),(R (R Z4772 u8 8) u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1879,(R Z5616 u90 90),Z1879,Z1879⟩,⟨(R u124 Z2663 124),Z6871,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3735,Z7704,(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1251 u72 72) u86 86),(R (R Z4859 u8 8) u72 72),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2066,(R Z5809 u126 126),Z2066,Z2066⟩,⟨Z2834,Z7221,Z2834,Z2834⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z3999 u8 8) u72 72) u90 90),(R Z7812 u95 95),(R u16 Z577 16)⟩,⟨(R Z1438 u60 60),(R Z5000 u126 126),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u43 Z2251 43),Z6416,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2965,Z7420,Z2965,Z2965⟩⟩,⟨⟨Z958,Z4382,Z958,Z958⟩,⟨(R u16 Z1631 16),(R Z5296 u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2495 49),Z6742,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3263 u95 95),Z7496,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,Z7629,(R u65 Z63 65)⟩,⟨Z1153,(R (R Z4790 u8 8) u72 72),Z1153,Z1153⟩,⟨(R u109 Z1930 109),Z5662,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),Z7077,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3800,(R Z7738 u92 92),(R Z324 u8 8)⟩,⟨Z1308,(R (R Z4877 u8 8) u72 72),Z1308,Z1308⟩,⟨(R Z2100 u72 72),Z5978,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2850,(R Z7238 u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4024 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1510,Z5200,Z1510,Z1510⟩,⟨(R u45 Z2310 45),Z6458,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3045 107),Z7438,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z989,Z4496,Z989,Z989⟩,⟨(R (R (R Z1674 u80 80) u92 92) u95 95),Z5362,(R (R (R Z1674 u80 80) u92 92) u95 95),(R (R (R Z1674 u80 80) u92 92) u95 95)⟩,⟨(R u113 Z2518 113),Z6790,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3299,(R Z7531 u95 95),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R Z7650 u92 92),(R u65 Z115 65)⟩,⟨Z1177,(R (R Z4821 u8 8) u72 72),Z1177,Z1177⟩,⟨(R u70 Z1987 70),(R Z5730 u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2781 u126 126),(R Z7133 u92 92),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z406,Z3843,(R Z7763 u92 92),Z406⟩,⟨Z1324,(R (R Z4897 u8 8) u72 72),Z1324,Z1324⟩,⟨Z2202,Z6230,Z2202,Z2202⟩,⟨Z2870,Z7261,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z732 16),(R Z4070 u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u22 Z1534 22),Z5231,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2328 109),Z6532,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3117 45),Z7456,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1005,(R Z4616 u126 126),Z1005,Z1005⟩,⟨Z1772,(R Z5509 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2551 113),Z6813,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3355,(R Z7568 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3682,Z7676,(R Z167 u8 8)⟩,⟨(R u22 Z1205 22),(R (R Z4839 u8 8) u72 72),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2041,Z5770,Z2041,Z2041⟩,⟨Z2811,Z7193,Z2811,Z2811⟩⟩,⟨⟨(R u78 Z503 78),Z3883,Z7783,(R u78 Z503 78)⟩,⟨(R (R Z1408 u92 92) u95 95),Z4946,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u107 Z2232 107),Z6332,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2887,Z7402,Z2887,Z2887⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4208,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1585,Z5264,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6597,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3184,Z7475,Z3184,Z3184⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z4737 u8 8) u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1840,Z5567,Z1840,Z1840⟩,⟨(R u113 Z2605 113),(R Z6847 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3489,(R Z7592 u92 92),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R Z7597 u95 95),(R u1 Z5 1)⟩,⟨(R Z1041 u92 92),(R (R Z4742 u8 8) u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1852,Z5583,Z1852,Z1852⟩,⟨Z2628,Z6852,Z2628,Z2628⟩⟩,⟨⟨Z182,Z3696,Z7687,Z182⟩,⟨(R u22 Z1214 22),(R (R Z4844 u8 8) u72 72),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2048,Z5778,Z2048,Z2048⟩,⟨Z2818,Z7198,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z3974 u8 8) u72 72),Z7790,(R u107 Z542 107)⟩,⟨Z1415,(R Z4979 u90 90),Z1415,Z1415⟩,⟨(R u107 Z2237 107),Z6344,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2892,Z7407,Z2892,Z2892⟩⟩,⟨⟨(R u22 Z894 22),Z4240,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1590,Z5270,Z1590,Z1590⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6620 u95 95),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3232,Z7480,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3553,Z7613,(R u65 Z31 65)⟩,⟨(R u22 Z1104 22),(R (R Z4777 u8 8) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1885,(R Z5633 u90 90),Z1885,Z1885⟩,⟨(R u124 Z2672 124),Z6878,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,Z7723,(R u65 Z232 65)⟩,⟨Z1275,(R (R Z4864 u8 8) u72 72),Z1275,Z1275⟩,⟨Z2078,Z5831,Z2078,Z2078⟩,⟨Z2839,Z7226,Z2839,Z2839⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4006 u8 8) u72 72),Z7839,(R Z613 u80 80)⟩,⟨Z1471,Z5020,Z1471,Z1471⟩,⟨(R u107 Z2273 107),Z6430,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7425,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z968,(R Z4422 u90 90),Z968,Z968⟩,⟨(R u16 Z1637 16),(R Z5312 u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2507 113),Z6758,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3272,Z7507,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3589,(R Z7635 u95 95),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1159,(R (R Z4795 u8 8) u72 72),Z1159,Z1159⟩,⟨Z1964,Z5671,Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R Z7097 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z342,Z3823,(R (R Z7747 u92 92) u95 95),Z342⟩,⟨Z1313,(R (R Z4883 u8 8) u72 72),Z1313,Z1313⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6013,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2855,Z7246,Z2855,Z2855⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4032 u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1517,(R Z5206 u126 126),Z1517,Z1517⟩,⟨(R u109 Z2316 109),Z6476,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3092 124),(R (R Z7445 u92 92) u95 95),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z994,Z4538,Z994,Z994⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5381,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2523 49),Z6797,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3314 u126 126),Z7536,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,Z7655,(R u65 Z126 65)⟩,⟨Z1186,(R (R (R Z4827 u8 8) u72 72) u90 90),Z1186,Z1186⟩,⟨Z2003,(R Z5752 u126 126),Z2003,Z2003⟩,⟨(R (R Z2786 u86 86) u126 126),Z7141,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z3868,(R Z7770 u95 95),(R u65 Z449 65)⟩,⟨Z1330,(R Z4924 u90 90),Z1330,Z1330⟩,⟨(R u43 Z2213 43),Z6302,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2876,Z7281,Z2876,Z2876⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z4100,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1574,(R Z5241 u90 90),Z1574,Z1574⟩,⟨(R u45 Z2334 45),(R Z6554 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3150 109),(R Z7462 u95 95),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1010,(R Z4688 u126 126),Z1010,Z1010⟩,⟨Z1781,Z5527,Z1781,Z1781⟩,⟨(R u113 Z2556 113),Z6820,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3385,Z7576,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7601,(R u65 Z19 65)⟩,⟨Z1082,(R (R Z4746 u8 8) u72 72),Z1082,Z1082⟩,⟨Z1866,(R (R Z5596 u90 90) u126 126),Z1866,Z1866⟩,⟨Z2651,(R Z6857 u95 95),Z2651,Z2651⟩⟩,⟨⟨(R Z189 u72 72),Z3712,(R Z7693 u92 92),(R Z189 u72 72)⟩,⟨Z1232,(R (R Z4849 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2052,(R Z5784 u126 126),Z2052,Z2052⟩,⟨Z2822,Z7202,Z2822,Z2822⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z3983 u8 8) u72 72),Z7795,(R u107 Z551 107)⟩,⟨Z1421,(R Z4983 u90 90),Z1421,Z1421⟩,⟨(R u107 Z2241 107),(R Z6364 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2924 113),Z7412,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z4252,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1594,(R Z5275 u126 126),Z1594,Z1594⟩,⟨Z2478,Z6660,Z2478,Z2478⟩,⟨Z3237,Z7484,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,Z7620,(R u1 Z37 1)⟩,⟨(R u22 Z1113 22),(R (R (R Z4782 u8 8) u72 72) u126 126),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1889,(R Z5646 u90 90),Z1889,Z1889⟩,⟨Z2681,Z7044,Z2681,Z2681⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3769,Z7729,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1292,(R (R Z4869 u8 8) u72 72),Z1292,Z1292⟩,⟨Z2086,(R Z5855 u126 126),Z2086,Z2086⟩,⟨Z2843,Z7231,Z2843,Z2843⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4011 u8 8) u72 72),Z7851,(R (R Z617 u80 80) u92 92)⟩,⟨Z1489,(R Z5049 u126 126),Z1489,Z1489⟩,⟨(R u107 Z2277 107),Z6440,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7430,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z980,(R Z4450 u90 90),Z980,Z980⟩,⟨Z1643,Z5335,Z1643,Z1643⟩,⟨(R u113 Z2511 113),(R Z6783 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3279,Z7516,Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z88,Z3609,Z7641,Z88⟩,⟨Z1163,(R (R Z4814 u8 8) u72 72),Z1163,Z1163⟩,⟨(R Z1969 u6 6),(R Z5707 u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2748,Z7104,Z2748,Z2748⟩⟩,⟨⟨Z346,Z3827,(R Z7755 u92 92),Z346⟩,⟨Z1317,(R (R Z4888 u8 8) u72 72),Z1317,Z1317⟩,⟨Z2155,Z6160,Z2155,Z2155⟩,⟨Z2860,(R Z7251 u92 92),Z2860,Z2860⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R Z4042 u8 8) u72 72) u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u22 Z1521 22),Z5224,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2321 109),Z6488,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7449 u92 92),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z998,Z4572,Z998,Z998⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5402,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),Z6802,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3322,Z7548,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z139,Z3654,Z7659,Z139⟩,⟨(R Z1195 u95 95),(R (R (R Z4831 u8 8) u72 72) u90 90),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2020,(R Z5759 u126 126),Z2020,Z2020⟩,⟨Z2797,Z7159,Z2797,Z2797⟩⟩,⟨⟨Z483,Z3876,(R Z7774 u95 95),Z483⟩,⟨Z1365,Z4933,Z1365,Z1365⟩,⟨(R u43 Z2224 43),(R Z6310 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2880,Z7287,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z787 16),Z4108,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1578,Z5252,Z1578,Z1578⟩,⟨(R u109 Z2357 109),(R Z6568 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3169,(R Z7466 u95 95),Z3169,Z3169⟩⟩,⟨⟨Z1021,(R Z4704 u126 126),Z1021,Z1021⟩,⟨(R u107 Z1815 107),Z5541,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),Z6830,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3417,(R Z7580 u95 95),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R Z7605 u95 95),(R u65 Z23 65)⟩,⟨(R Z1091 u86 86),(R (R Z4768 u8 8) u72 72),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1875,(R Z5609 u90 90),Z1875,Z1875⟩,⟨(R u124 Z2659 124),Z6866,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z193 u72 72),Z3719,Z7699,(R Z193 u72 72)⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z4855 u8 8) u72 72),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2060,Z5792,Z2060,Z2060⟩,⟨Z2830,(R Z7217 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z3995 u8 8) u72 72),(R Z7804 u95 95),(R u107 Z558 107)⟩,⟨Z1434,(R Z4990 u90 90),Z1434,Z1434⟩,⟨(R u43 Z2246 43),Z6406,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2942,Z7417,Z2942,Z2942⟩⟩,⟨⟨Z936,(R Z4306 u126 126),Z936,Z936⟩,⟨(R u16 Z1628 16),Z5284,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2485 u80 80),Z6733,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R Z3260 u95 95),(R Z7491 u92 92),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,Z7625,(R u1 Z44 1)⟩,⟨Z1150,(R (R Z4787 u8 8) u72 72),Z1150,Z1150⟩,⟨(R u109 Z1918 109),Z5653,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),Z7073,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z320,Z3795,(R Z7735 u92 92),Z320⟩,⟨(R Z1304 u90 90),(R (R (R Z4874 u8 8) u72 72) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2097 u72 72),Z5865,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2847,Z7235,Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4020 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1500,(R Z5056 u126 126),Z1500,Z1500⟩,⟨(R u45 Z2301 45),Z6450,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3041 107),(R Z7434 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z985,(R Z4466 u90 90),Z985,Z985⟩,⟨Z1666,(R Z5340 u90 90),Z1666,Z1666⟩,⟨(R u113 Z2515 113),Z6787,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u124 Z3296 124),(R Z7526 u92 92),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R Z7647 u92 92),(R u1 Z92 1)⟩,⟨Z1167,(R (R Z4818 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u70 Z1982 70),(R Z5715 u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2755,Z7119,Z2755,Z2755⟩⟩,⟨⟨(R Z350 u72 72),Z3831,(R Z7759 u92 92),(R Z350 u72 72)⟩,⟨Z1321,(R (R Z4893 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2178,(R Z6196 u92 92),Z2178,Z2178⟩,⟨Z2867,(R Z7257 u95 95),Z2867,Z2867⟩⟩,⟨⟨Z724,(R (R Z4047 u8 8) u72 72),Z724,Z724⟩,⟨(R u22 Z1528 22),Z5228,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2325 109),Z6526,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,(R Z7453 u95 95),Z3105,Z3105⟩⟩,⟨⟨Z1002,(R Z4584 u126 126),Z1002,Z1002⟩,⟨Z1755,(R Z5413 u126 126),Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R Z6810 u95 95),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,Z7561,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3675,(R Z7665 u95 95),(R Z164 u8 8)⟩,⟨Z1201,(R (R (R (R Z4836 u8 8) u72 72) u90 90) u126 126),Z1201,Z1201⟩,⟨Z2032,(R Z5766 u126 126),Z2032,Z2032⟩,⟨Z2808,Z7190,Z2808,Z2808⟩⟩,⟨⟨(R u78 Z492 78),Z3880,Z7779,(R u78 Z492 78)⟩,⟨Z1383,Z4942,Z1383,Z1383⟩,⟨(R u107 Z2228 107),Z6324,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2884,Z7398,Z2884,Z2884⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4120,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1582,Z5258,Z1582,Z1582⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6586,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3181,Z7471,Z3181,Z3181⟩⟩,⟨⟨Z1028,(R Z4732 u126 126),Z1028,Z1028⟩,⟨(R u107 Z1828 107),Z5550,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),(R Z6842 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3465,(R (R Z7589 u92 92) u95 95),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R Z7609 u95 95),(R u65 Z27 65)⟩,⟨(R u22 Z1097 22),(R (R Z4773 u8 8) u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1880,(R Z5618 u90 90),Z1880,Z1880⟩,⟨(R u124 Z2665 124),Z6872,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3756,(R Z7706 u95 95),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1252 u72 72),(R (R Z4860 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2070,Z5810,Z2070,Z2070⟩,⟨Z2835,Z7222,Z2835,Z2835⟩⟩,⟨⟨Z579,(R (R (R Z4000 u8 8) u72 72) u90 90),(R Z7814 u95 95),Z579⟩,⟨(R Z1439 u60 60),Z5007,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2269 107),(R Z6418 u95 95),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2970 u60 60),Z7421,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z959,Z4402,Z959,Z959⟩,⟨Z1632,Z5302,Z1632,Z1632⟩,⟨(R u49 Z2496 49),Z6744,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3264,Z7497,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,Z7630,(R u65 Z64 65)⟩,⟨Z1154,(R (R Z4791 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u109 Z1931 109),Z5663,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),Z7078,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3811,(R Z7739 u92 92),(R Z325 u8 8)⟩,⟨Z1309,(R (R Z4878 u8 8) u72 72),Z1309,Z1309⟩,⟨(R Z2101 u72 72),Z5994,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2851,Z7239,Z2851,Z2851⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4026 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1513 u95 95),Z5201,(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u45 Z2311 45),Z6459,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3079 124),Z7440,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z990,(R Z4506 u126 126),Z990,Z990⟩,⟨(R (R Z1675 u80 80) u95 95),Z5372,(R (R Z1675 u80 80) u95 95),(R (R Z1675 u80 80) u95 95)⟩,⟨(R u113 Z2519 113),Z6792,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3300,Z7532,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R Z7651 u92 92),(R u65 Z116 65)⟩,⟨Z1178,(R (R Z4822 u8 8) u72 72),Z1178,Z1178⟩,⟨(R u70 Z1988 70),Z5737,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7137 u95 95),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z3847,(R Z7764 u92 92),(R u1 Z414 1)⟩,⟨Z1325,(R (R (R Z4899 u8 8) u72 72) u126 126),Z1325,Z1325⟩,⟨Z2203,Z6232,Z2203,Z2203⟩,⟨Z2872,Z7263,Z2872,Z2872⟩⟩,⟨⟨Z750,(R Z4072 u90 90),Z750,Z750⟩,⟨(R u22 Z1537 22),Z5234,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨Z2329,(R Z6536 u92 92),Z2329,Z2329⟩,⟨(R u45 Z3121 45),Z7457,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1006,Z4632,Z1006,Z1006⟩,⟨Z1774,(R Z5516 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2552 113),Z6814,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3357,Z7569,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z175,Z3683,Z7680,Z175⟩,⟨Z1206,(R (R Z4840 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2043,Z5773,Z2043,Z2043⟩,⟨Z2812,(R Z7194 u95 95),Z2812,Z2812⟩⟩,⟨⟨(R Z509 u90 90),Z3884,Z7784,(R Z509 u90 90)⟩,⟨(R (R Z1409 u92 92) u95 95),Z4947,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u107 Z2233 107),Z6334,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2888,(R Z7403 u95 95),Z2888,Z2888⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4210,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1586,(R Z5266 u126 126),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6598,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3211,Z7476,Z3211,Z3211⟩⟩,⟨⟨(R Z1037 u92 92),(R (R (R Z4738 u8 8) u72 72) u90 90),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1841,Z5577,Z1841,Z1841⟩,⟨(R u113 Z2614 113),(R Z6848 u95 95),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,(R Z7593 u92 92),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,Z7598,(R u1 Z8 1)⟩,⟨Z1042,(R (R Z4743 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1853,(R Z5587 u90 90),Z1853,Z1853⟩,⟨Z2647,Z6853,Z2647,Z2647⟩⟩,⟨⟨Z183,Z3707,(R Z7688 u92 92),Z183⟩,⟨(R u22 Z1216 22),(R (R Z4845 u8 8) u72 72),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2049,Z5779,Z2049,Z2049⟩,⟨Z2819,Z7199,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z3975 u8 8) u72 72),Z7791,(R u107 Z545 107)⟩,⟨Z1416,(R Z4980 u90 90),Z1416,Z1416⟩,⟨(R u107 Z2238 107),Z6346,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2893,Z7408,Z2893,Z2893⟩⟩,⟨⟨(R u22 Z901 22),(R Z4246 u126 126),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1591,Z5271,Z1591,Z1591⟩,⟨Z2435,(R Z6626 u95 95),Z2435,Z2435⟩,⟨Z3234,Z7481,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,Z7616,(R u65 Z32 65)⟩,⟨(R u22 Z1106 22),(R (R Z4778 u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1886,(R Z5638 u90 90),Z1886,Z1886⟩,⟨Z2673,Z6879,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z233 65),Z3763,Z7724,(R u65 Z233 65)⟩,⟨Z1276,(R (R (R Z4866 u8 8) u72 72) u126 126),Z1276,Z1276⟩,⟨Z2080,(R Z5837 u126 126),Z2080,Z2080⟩,⟨Z2840,Z7227,Z2840,Z2840⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4007 u8 8) u72 72),Z7843,(R (R Z614 u80 80) u92 92)⟩,⟨Z1477,Z5032,Z1477,Z1477⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6434,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u43 Z3011 43),(R Z7426 u95 95),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z969,(R Z4426 u90 90),Z969,Z969⟩,⟨(R u16 Z1639 16),Z5328,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2508 113),Z6760,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3273,Z7508,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7638,(R u65 Z69 65)⟩,⟨Z1160,(R (R (R Z4797 u8 8) u72 72) u126 126),Z1160,Z1160⟩,⟨(R Z1965 u6 6),Z5682,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2731,Z7098,Z2731,Z2731⟩⟩,⟨⟨Z343,Z3824,(R Z7748 u92 92),Z343⟩,⟨Z1314,(R (R Z4884 u8 8) u72 72),Z1314,Z1314⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6015,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2857,Z7247,Z2857,Z2857⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4034 u8 8) u72 72),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1518 u95 95),Z5207,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2317 109),Z6478,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3095 124),(R Z7446 u92 92),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z995,(R Z4546 u126 126),Z995,Z995⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5382,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6798 u95 95),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z7538,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z7656,(R u65 Z127 65)⟩,⟨Z1187,(R (R (R Z4828 u8 8) u72 72) u90 90),Z1187,Z1187⟩,⟨Z2006,Z5754,Z2006,Z2006⟩,⟨Z2787,Z7142,Z2787,Z2787⟩⟩,⟨⟨Z455,Z3873,(R Z7771 u95 95),Z455⟩,⟨Z1360,Z4925,Z1360,Z1360⟩,⟨(R u43 Z2214 43),Z6304,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2877,Z7282,Z2877,Z2877⟩⟩,⟨⟨(R Z776 u95 95),Z4102,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1575,(R Z5246 u90 90),Z1575,Z1575⟩,⟨(R u45 Z2335 45),(R Z6556 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3151 109),(R Z7463 u95 95),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1016,Z4694,Z1016,Z1016⟩,⟨Z1782,Z5531,Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z6823,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3386,Z7577,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7602,(R u65 Z20 65)⟩,⟨Z1083,(R (R Z4747 u8 8) u72 72),Z1083,Z1083⟩,⟨Z1869,(R Z5598 u90 90),Z1869,Z1869⟩,⟨(R Z2652 u60 60),(R Z6859 u95 95),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z190 u72 72),Z3713,(R Z7695 u92 92),(R Z190 u72 72)⟩,⟨Z1234,(R (R Z4851 u8 8) u72 72),Z1234,Z1234⟩,⟨Z2054,Z5785,Z2054,Z2054⟩,⟨Z2823,Z7211,Z2823,Z2823⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z3984 u8 8) u72 72),Z7796,(R u107 Z554 107)⟩,⟨Z1424,(R Z4985 u90 90),Z1424,Z1424⟩,⟨Z2242,Z6368,Z2242,Z2242⟩,⟨(R u113 Z2928 113),(R Z7413 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z932 u86 86),(R Z4262 u90 90),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1596,Z5276,Z1596,Z1596⟩,⟨Z2482,Z6696,Z2482,Z2482⟩,⟨Z3239,Z7485,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,Z7621,(R u1 Z38 1)⟩,⟨(R u22 (R Z1119 u6 6) 22),(R (R Z4783 u8 8) u72 72),(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨Z1890,(R (R Z5648 u90 90) u126 126),Z1890,Z1890⟩,⟨(R u49 Z2682 49),Z7068,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3774,Z7732,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1293,(R (R Z4870 u8 8) u72 72),Z1293,Z1293⟩,⟨Z2087,Z5856,Z2087,Z2087⟩,⟨Z2844,Z7232,Z2844,Z2844⟩⟩,⟨⟨Z618,(R (R Z4012 u8 8) u72 72),Z618,Z618⟩,⟨Z1490,Z5050,Z1490,Z1490⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6442,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7431,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z982,(R Z4452 u90 90),Z982,Z982⟩,⟨(R u16 Z1644 16),Z5336,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2512 113),Z6784,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3280,(R Z7522 u92 92),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3610,(R Z7643 u92 92),(R u1 Z89 1)⟩,⟨Z1164,(R (R Z4815 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u70 Z1973 70),Z5709,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u22 Z2749 22),Z7109,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R Z347 u72 72),Z3828,(R Z7756 u92 92),(R Z347 u72 72)⟩,⟨Z1318,(R (R Z4889 u8 8) u72 72),Z1318,Z1318⟩,⟨Z2175,Z6176,Z2175,Z2175⟩,⟨Z2862,(R Z7253 u92 92),Z2862,Z2862⟩⟩,⟨⟨(R u78 Z716 78),(R (R (R Z4043 u8 8) u72 72) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1523,Z5225,Z1523,Z1523⟩,⟨(R u109 Z2322 109),(R Z6494 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7450 u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z999,Z4574,Z999,Z999⟩,⟨Z1731,Z5408,Z1731,Z1731⟩,⟨(R u49 Z2529 49),Z6805,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3324,Z7552,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3658,(R Z7662 u95 95),Z141⟩,⟨Z1197,(R (R (R Z4832 u8 8) u72 72) u90 90),Z1197,Z1197⟩,⟨Z2021,Z5760,Z2021,Z2021⟩,⟨Z2801,Z7167,Z2801,Z2801⟩⟩,⟨⟨(R Z484 u14 14),Z3877,(R Z7775 u95 95),(R Z484 u14 14)⟩,⟨Z1371,Z4936,Z1371,Z1371⟩,⟨(R u43 Z2225 43),(R Z6312 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2881,Z7288,Z2881,Z2881⟩⟩,⟨⟨(R u16 Z796 16),(R Z4114 u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1579,Z5253,Z1579,Z1579⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6570 u95 95),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3173,(R Z7467 u95 95),Z3173,Z3173⟩⟩,⟨⟨Z1022,Z4708,Z1022,Z1022⟩,⟨(R u107 Z1818 107),Z5546,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),Z6833,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3418,Z7584,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R Z7606 u95 95),(R u65 Z24 65)⟩,⟨(R Z1093 u86 86),(R (R Z4770 u8 8) u72 72),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1876,(R Z5613 u90 90),Z1876,Z1876⟩,⟨Z2661,Z6869,Z2661,Z2661⟩⟩,⟨⟨Z194,Z3722,Z7701,Z194⟩,⟨(R Z1249 u86 86),(R (R (R Z4857 u8 8) u72 72) u126 126),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2061,(R Z5794 u126 126),Z2061,Z2061⟩,⟨Z2831,(R Z7219 u95 95),Z2831,Z2831⟩⟩,⟨⟨Z565,(R (R Z3996 u8 8) u72 72),(R Z7808 u95 95),Z565⟩,⟨(R Z1435 u60 60),Z4992,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2247 43),(R Z6410 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2946,Z7418,Z2946,Z2946⟩⟩,⟨⟨Z941,Z4310,Z941,Z941⟩,⟨Z1629,Z5288,Z1629,Z1629⟩,⟨(R Z2486 u80 80),Z6735,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R Z3261 u95 95),Z7492,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z7627,(R u1 Z45 1)⟩,⟨Z1151,(R (R Z4788 u8 8) u72 72),Z1151,Z1151⟩,⟨(R u109 Z1924 109),Z5658,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),(R Z7074 u95 95),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3797,(R Z7736 u92 92),(R Z321 u8 8)⟩,⟨(R Z1305 u90 90),(R (R Z4875 u8 8) u72 72),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2098 u72 72),(R Z5868 u126 126),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2848,Z7236,Z2848,Z2848⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4022 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1501,Z5196,Z1501,Z1501⟩,⟨(R u45 Z2306 45),(R Z6456 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3042 107),Z7435,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z986,Z4470,Z986,Z986⟩,⟨(R (R (R Z1672 u80 80) u92 92) u95 95),Z5352,(R (R (R Z1672 u80 80) u92 92) u95 95),(R (R (R Z1672 u80 80) u92 92) u95 95)⟩,⟨(R u113 Z2516 113),Z6788,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u124 Z3297 124),(R Z7527 u92 92),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,(R Z7648 u92 92),(R u1 Z100 1)⟩,⟨Z1168,(R (R Z4819 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u70 Z1984 70),Z5716,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2763,(R Z7128 u92 92),Z2763,Z2763⟩⟩,⟨⟨(R Z351 u72 72),Z3835,(R Z7760 u92 92),(R Z351 u72 72)⟩,⟨Z1322,(R (R Z4894 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2195,Z6220,Z2195,Z2195⟩,⟨Z2868,Z7258,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z4048 u8 8) u72 72),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u22 Z1530 22),Z5229,(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u109 Z2326 109),Z6528,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3108 45),Z7454,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1003,Z4586,Z1003,Z1003⟩,⟨Z1756,Z5414,Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6811,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,Z7563,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z165,Z3677,Z7668,Z165⟩,⟨(R u22 Z1202 22),(R (R (R Z4837 u8 8) u72 72) u90 90),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2035,Z5767,Z2035,Z2035⟩,⟨Z2809,Z7191,Z2809,Z2809⟩⟩,⟨⟨(R u78 Z496 78),Z3881,Z7781,(R u78 Z496 78)⟩,⟨Z1385,Z4943,Z1385,Z1385⟩,⟨(R u107 Z2229 107),Z6326,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2885,Z7399,Z2885,Z2885⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4204 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1583,Z5261,Z1583,Z1583⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6587,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3182,Z7472,Z3182,Z3182⟩⟩,⟨⟨Z1031,(R (R Z4734 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1833,Z5558,Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R Z6843 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3472,(R Z7590 u92 92),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,(R Z7610 u95 95),(R u65 Z28 65)⟩,⟨(R u22 Z1099 22),(R (R Z4774 u8 8) u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1882,(R Z5620 u90 90),Z1882,Z1882⟩,⟨(R u124 Z2668 124),Z6873,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3758,(R Z7708 u95 95),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z4861 u8 8) u72 72),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z2072 u8 8),(R Z5816 u126 126),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2836,Z7223,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4002 u8 8) u72 72),Z7828,(R u16 Z582 16)⟩,⟨Z1466,(R Z5010 u126 126),Z1466,Z1466⟩,⟨(R u107 Z2270 107),Z6422,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2972 u60 60),Z7422,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z960,Z4406,Z960,Z960⟩,⟨(R u16 Z1633 16),(R Z5305 u126 126),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2499 49),Z6749,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3266,Z7499,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3582,Z7632,(R u65 Z65 65)⟩,⟨Z1155,(R (R Z4792 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1939,Z5664,Z1939,Z1939⟩,⟨(R u113 Z2719 113),Z7079,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z326,Z3818,(R Z7740 u92 92),Z326⟩,⟨Z1310,(R (R Z4879 u8 8) u72 72),Z1310,Z1310⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5996,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,(R Z7240 u95 95),Z2852,Z2852⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4028 u8 8) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1514 u95 95),Z5202,(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u45 Z2312 45),Z6460,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3080 124),Z7442,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z991,(R Z4508 u126 126),Z991,Z991⟩,⟨(R (R (R Z1676 u80 80) u92 92) u95 95),Z5377,(R (R (R Z1676 u80 80) u92 92) u95 95),(R (R (R Z1676 u80 80) u92 92) u95 95)⟩,⟨(R u113 Z2520 113),Z6793,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u124 Z3307 124),Z7533,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R Z7652 u95 95),(R u65 Z117 65)⟩,⟨Z1180,(R (R (R Z4824 u8 8) u72 72) u126 126),Z1180,Z1180⟩,⟨(R u70 Z1989 70),(R Z5745 u126 126),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2783 u86 86),Z7138,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R Z7765 u92 92),(R u65 Z434 65)⟩,⟨Z1326,(R (R Z4900 u8 8) u72 72),Z1326,Z1326⟩,⟨Z2204,Z6296,Z2204,Z2204⟩,⟨Z2873,Z7264,Z2873,Z2873⟩⟩,⟨⟨Z761,Z4076,Z761,Z761⟩,⟨(R u78 Z1548 78),(R Z5235 u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2330 45),(R (R Z6538 u92 92) u95 95),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3143 109),Z7458,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1007,Z4636,Z1007,Z1007⟩,⟨Z1775,(R Z5520 u90 90),Z1775,Z1775⟩,⟨(R u113 Z2553 113),Z6815,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,(R Z7570 u95 95),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z176,Z3684,Z7682,Z176⟩,⟨Z1208,(R (R Z4841 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2044,Z5774,Z2044,Z2044⟩,⟨Z2815,Z7195,Z2815,Z2815⟩⟩,⟨⟨Z512,Z3885,Z7786,Z512⟩,⟨(R Z1410 u92 92),Z4948,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2234 107),Z6336,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2889,Z7404,Z2889,Z2889⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4214,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1587,Z5267,Z1587,Z1587⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6599,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3220,Z7477,Z3220,Z3220⟩⟩,⟨⟨Z1038,(R (R Z4739 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1849,(R Z5579 u126 126),Z1849,Z1849⟩,⟨(R u113 Z2616 113),Z6849,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3493,(R Z7594 u92 92),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33274 ok33274)
