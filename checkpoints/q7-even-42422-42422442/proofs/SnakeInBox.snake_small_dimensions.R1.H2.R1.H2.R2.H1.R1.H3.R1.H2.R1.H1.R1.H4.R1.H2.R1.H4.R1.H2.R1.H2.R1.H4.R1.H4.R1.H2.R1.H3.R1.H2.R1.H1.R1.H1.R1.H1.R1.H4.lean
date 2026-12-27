import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s17237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116985074618007580) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 116009483894820) (lf 57728185999397) (lf 57728185999397)) (lf 100948774286038799349235726) (lf 2039929)) (node (node (lf 7379454317793767399558) (lf 136350046027806) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 96218744414351) (lf 1098994319367241776) (lf 96218744414351) (lf 96218744414351)) (lf 2023575) (lf 3408159)) (node (node (lf 97316510998665) (lf 7822284278442500816950) (lf 97316510998665) (lf 97316510998665)) (node (lf 66524279136281) (lf 765688906628022284) (lf 66524279136281) (lf 66524279136281)) (lf 1013431976714764448) (lf 900827137522073616)) (node (node (lf 86441664369572064459407374) (lf 139653010145376) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953452704) (lf 8560081973902582349860) (lf 12953452704) (lf 12953452704)) (lf 1117020816129196200) (lf 9150341744470226436112))) (node (node (node (lf 1335443) (lf 12885426204) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 130856850292846) (lf 1400875) (lf 1400875)) (lf 53331750395921) (lf 16846315707)) (node (node (lf 5167620109) (lf 9150539916047970631720) (lf 5167620109) (lf 5167620109)) (node (lf 92484965266054652776169490) (lf 1071986468652433516) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 15101272217) (lf 3178809)) (node (node (lf 83418980840614172431630340) (lf 7600923351756606799930) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 137451504287898) (lf 9003074034455920082956) (lf 137451504287898) (lf 137451504287898)) (lf 1925283) (lf 13087522846)) (node (node (lf 1008911880453079184) (lf 1004399483054063624) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 8707664936990316838954) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130307833233612) (lf 9150503874056812068880))) (node (node (node (lf 11074117765) (lf 8264898036627138740254) (lf 11074117765) (lf 11074117765)) (node (lf 7315218445) (lf 1004399485067329574) (lf 7315218445) (lf 7315218445)) (lf 1745107) (lf 8523849825)) (node (node (lf 113809185431691) (lf 9371783754641110941742) (lf 113809185431691) (lf 113809185431691)) (node (lf 7852171315) (lf 720654015100207116) (lf 7852171315) (lf 7852171315)) (lf 2056403) (lf 3457359)) (node (node (lf 10268893331) (lf 139650460008506) (lf 10268893331) (lf 10268893331)) (node (lf 1024053) (lf 8707610881700160389140) (lf 1024053) (lf 1024053)) (lf 16443613413) (lf 954870336271843392)) (node (node (lf 810740302977712260) (lf 950357387305697292) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 128107132035209) (lf 1062963868517138488) (lf 128107132035209) (lf 128107132035209)) (lf 7852679219) (lf 837753097467166744))) (node (node (node (lf 22541666230281) (lf 9371765731446508404766) (lf 22541666230281) (lf 22541666230281)) (node (lf 25841409253391) (lf 1044957720505810986) (lf 25841409253391) (lf 25841409253391)) (lf 729111) (lf 3326217)) (node (node (lf 1187857) (lf 7084387492795500675124) (lf 1187857) (lf 1187857)) (node (lf 134152566636692) (lf 747685508469276684) (lf 134152566636692) (lf 134152566636692)) (lf 14832804045) (lf 3309929)) (node (node (lf 972861642219094152) (lf 13422788680) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705583) (lf 936842191719497770) (lf 69823216705583) (lf 69823216705583)) (lf 1908841) (lf 123158389555296)) (node (node (lf 127005875364007) (lf 950352989393338382) (lf 127005875364007) (lf 127005875364007)) (lf 100344827939109294114947084) (lf 134705544077493) (lf 864774699660869656)))) (node (node (node (node (lf 1106053) (lf 837768490630152220) (lf 1106053) (lf 1106053)) (node (lf 97318121824421) (lf 122606956314666) (lf 97318121824421) (lf 97318121824421)) (lf 8781650092566125297862) (lf 8121032761)) (node (node (lf 9597722763) (lf 6862972514117985091624) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 127558314950712) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 5973385241) (lf 3326245)) (node (node (lf 97317584773257) (lf 900819989354315830) (lf 97317584773257) (lf 97317584773257)) (node (lf 66524279021593) (lf 7231916387398939181068) (lf 66524279021593) (lf 66524279021593)) (lf 106994141370981130044981282) (lf 878307490654584856)) (node (node (lf 999887088878010510) (lf 139654620758136) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1630403) (lf 1044925280483213348) (lf 1630403) (lf 1630403)) (lf 16846266603) (lf 783705508321542160))) (node (node (node (lf 872488965) (lf 1117004865827602460) (lf 872488965) (lf 872488965)) (node (lf 837765199679471754) (lf 1004399484933111844) (lf 837765199679471754) (lf 837765199679471754)) (lf 114912858316945) (lf 1024109)) (node (node (lf 918813498284261508) (lf 11275305000) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602945179827) (lf 6051162634893771505672) (lf 133602945179827) (lf 133602945179827)) (lf 761931) (lf 3326265)) (node (node (lf 117110136316053) (lf 109963645616186) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362559517) (lf 8707601871202370748430) (lf 4362559517) (lf 4362559517)) (lf 7852597349) (lf 13087653934)) (node (node (lf 319523) (lf 1062965519663857672) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 1062942977796063274) (lf 13490512007) (lf 13490512007)) (lf 69826438094895) (lf 927820696397660176))) (node (node (node (lf 13221798021) (lf 6715398556030482104350) (lf 13221798021) (lf 13221798021)) (node (lf 7315267597) (lf 1071979318001647654) (lf 7315267597) (lf 7315267597)) (lf 1744981) (lf 8523620417)) (node (node (lf 113811198713999) (lf 927837189072076846) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339638464533) (lf 6493893502061884063756) (lf 31339638464533) (lf 31339638464533)) (lf 2056347) (lf 3539285)) (node (node (lf 10671546515) (lf 9371900858127027437632) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244527) (lf 1098959680723943444) (lf 35738356244527) (lf 35738356244527)) (lf 16443547813) (lf 107215269625920)) (node (node (lf 1026919682161262724) (lf 122604942245900) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560262138234951729288) (lf 1099008059235991614) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846315699) (lf 7084261376612771282968))) (node (node (node (lf 79791760605864921497911300) (lf 7822284265248361283614) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049810447) (lf 1071979318270083114) (lf 61026049810447) (lf 61026049810447)) (lf 1827033) (lf 3522833)) (node (node (lf 10035244958226898321416) (lf 109963242962996) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 34638441930791) (lf 882793497290637324) (lf 34638441930791) (lf 34638441930791)) (lf 778271) (lf 3178869)) (node (node (lf 3959676955) (lf 123158993305676) (lf 3959676955) (lf 3959676955)) (node (lf 69823216672799) (lf 1062946279820984368) (lf 69823216672799) (lf 69823216672799)) (lf 108807751456828358694338600) (lf 1597564)) (node (node (lf 8486322021408760414342) (lf 122605076414478) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 130306155323589) (lf 1103514964915290292) (lf 123155503644696)))) (node (node (node (node (lf 1597573) (lf 900819985864507420) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 116011631378500) (lf 128104984289447) (lf 128104984289447)) (lf 44535523156041) (lf 1121531563521933528)) (node (node (lf 11476787339) (lf 9371765736944066543656) (lf 11476787339) (lf 11476787339)) (node (lf 26941189333009) (lf 127558314950718) (lf 26941189333009) (lf 26941189333009)) (lf 5973286937) (lf 3326247)) (node (node (lf 12013707411) (lf 9371873831031705026614) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 1044912086343680012) (lf 1531963) (lf 1531963)) (lf 1876163) (lf 13087473688)) (node (node (lf 106113677910161) (lf 1004379691844468744) (lf 106113677910161) (lf 106113677910161)) (node (lf 97926681079912863791333380) (lf 8707908128071660404772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943819) (lf 7527109330774125920272))) (node (node (node (lf 4630618117) (lf 15033171996) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 1004417077119418404) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 123709085556937) (lf 115457101795695841518534718)) (node (node (lf 112159850864772) (lf 7084369475098456277038) (lf 112159850864772) (lf 112159850864772)) (node (lf 8929061901273753084066) (lf 666607515399782408) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1810643) (lf 3260741)) (node (node (lf 954862087250813074) (lf 9371873833230728282170) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8389091381) (lf 1062927584633225230) (lf 8389091381) (lf 8389091381)) (lf 7315693637) (lf 878307492936286266)) (node (node (lf 1368227) (lf 116009215295500) (lf 1368227) (lf 1368227)) (node (lf 57729796874309) (lf 9003074050948594499626) (lf 57729796874309) (lf 57729796874309)) (lf 140203773452463) (lf 9371954874934276915216))) (node (node (node (lf 4764852231) (lf 9150368773764572102686) (lf 4764852231) (lf 4764852231)) (node (lf 892941) (lf 116009885696042) (lf 892941) (lf 892941)) (lf 102762974726248130400632852) (lf 8120967233)) (node (node (lf 113810124955783) (lf 1008901982364893230) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852171285) (lf 9002650696090946486284) (lf 7852171285) (lf 7852171285)) (lf 6510321693) (lf 3375457)) (node (node (lf 1253401) (lf 12885917760) (lf 1253401) (lf 1253401)) (node (lf 69823350956087) (lf 765702107344224292) (lf 69823350956087) (lf 69823350956087)) (lf 7449927719) (lf 13423370312)) (node (node (lf 88859811120682653817520134) (lf 1062965519932293132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893214411) (lf 9003074085033454960744) (lf 13893214411) (lf 13893214411)) (lf 112434676557187077582389300) (lf 9150395792063801491480))) (node (node (node (lf 110512261111943) (lf 9371846796239801221150) (lf 110512261111943) (lf 110512261111943)) (node (lf 61027123585039) (lf 122607358115888) (lf 61027123585039) (lf 61027123585039)) (lf 1728711) (lf 3375385)) (node (node (lf 10035389090457605734408) (lf 12080611380) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135252212596902) (lf 6493992581253686394892) (lf 135252212596902) (lf 135252212596902)) (lf 1826975) (lf 3342709)) (node (node (lf 837756402512576650) (lf 9371954909019137376334) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 532543) (lf 1062957274937262148) (lf 532543) (lf 532543)) (lf 136904835899593) (lf 9150269686876188377104)) (node (node (lf 22542605918217) (lf 1062972117136277518) (lf 22542605918217) (lf 22542605918217)) (lf 130306960629901) (lf 17114800375) (lf 139648178307096)))) (node (node (node (node (lf 1597575) (lf 918836583665713180) (lf 1597575) (lf 1597575)) (node (lf 792726454291169416) (lf 127557510103144) (lf 792726454291169416) (lf 792726454291169416)) (lf 44535523123217) (lf 8523849851)) (node (node (lf 1155085) (lf 8265069178910537269288) (lf 1155085) (lf 1155085)) (node (lf 106114751733905) (lf 1062965523690389572) (lf 106114751733905) (lf 106114751733905)) (lf 16711885013) (lf 3277107)) (node (node (lf 29139004497941) (lf 12214829110) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576115755) (lf 8707745985290935238668) (lf 34638576115755) (lf 34638576115755)) (lf 1892547) (lf 1335324)) (node (node (lf 123708011454617) (lf 1004393985495842824) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167502018) (lf 1071947978161766438) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1941613) (lf 9371810759746200797200))) (node (node (node (lf 10000343173) (lf 17046683676) (lf 10000343173) (lf 10000343173)) (node (lf 352293) (lf 1071979317867429924) (lf 352293) (lf 352293)) (lf 1008921229322191048) (lf 140204511707358)) (node (node (lf 43433863553039) (lf 7084387489496965791790) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 8560054936911655288840) (lf 1482805) (lf 1482805)) (lf 1827027) (lf 3375437)) (node (node (lf 1237015) (lf 1008908579434659898) (lf 1237015) (lf 1237015)) (node (lf 532509) (lf 1098966279941685268) (lf 532509) (lf 532509)) (lf 15906709733) (lf 107214866972730)) (node (node (lf 88255274414891845003001860) (lf 1004393985764278284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135754527527676485877768) (lf 1062947375842525234) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1076488969238724782) (lf 1116971880747565072))) (node (node (node (lf 11208417415) (lf 7084369466302363254814) (lf 11208417415) (lf 11208417415)) (node (lf 34637904994319) (lf 950367284923760682) (lf 34637904994319) (lf 34637904994319)) (lf 9003002018649834406036) (lf 3318163)) (node (node (lf 7600842263877932630150) (lf 139649654702126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322458773) (lf 666609714423037964) (lf 134702322458773) (lf 134702322458773)) (lf 6241755165) (lf 3162467)) (node (node (lf 10330573028832560988168) (lf 112163608428616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638576148527) (lf 792727003643379754) (lf 34638576148527) (lf 34638576148527)) (lf 16040911015) (lf 13826023502)) (node (node (lf 127005338443943) (lf 116009215311886) (lf 127005338443943) (lf 127005338443943)) (lf 59928820162629) (lf 134706483601589) (lf 7379535382582227583000))) (node (node (node (lf 110512261243017) (lf 9150539910550412492830) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221931) (lf 1062965522348212272) (lf 131403519221931) (lf 131403519221931)) (lf 2023647) (lf 3391773)) (node (node (lf 114908697059465) (lf 102266795671606) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772813337) (lf 8707601870102859120652) (lf 31339772813337) (lf 31339772813337)) (lf 123709890896033) (lf 3416479)) (node (node (lf 10551960965571011592206) (lf 1117005965608026190) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362543153) (lf 765702100364902436) (lf 4362543153) (lf 4362543153)) (lf 1117020816129425608) (lf 79173158928400)) (node (node (lf 57727112241161) (lf 950356288330924052) (lf 57727112241161) (lf 57727112241161)) (lf 8707854107422429315212) (lf 16577880247) (lf 10603446300))))) (node (node (node (node (node (lf 155653) (lf 11677319196) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 122606553661476) (lf 57727112224777) (lf 57727112224777)) (lf 100949364644900102929465358) (lf 8121131113)) (node (node (lf 7379454317793767399556) (lf 10604216350) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403384971431) (lf 1062965522482430002) (lf 131403384971431) (lf 131403384971431)) (lf 9076798002143725928598) (lf 3440927)) (node (node (lf 114908697043081) (lf 105565330604086) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638497305) (lf 8560054939110678544396) (lf 31339638497305) (lf 31339638497305)) (lf 1013431976714698912) (lf 918841536031588368)) (node (node (lf 8191075032088930599054) (lf 1117015861212676192) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953452704) (lf 8707655926492527198244) (lf 12953452704) (lf 12953452704)) (lf 1117020815994978472) (lf 9371702673355143708688))) (node (node (node (lf 1597587) (lf 105561438289948) (lf 1597587) (lf 1597587)) (node (lf 102816082649227) (lf 134155385176180) (lf 102816082649227) (lf 102816082649227)) (lf 53331750363153) (lf 16846250171)) (node (node (lf 112709673787531) (lf 123156577386536) (lf 112709673787531) (lf 112709673787531)) (node (lf 92487031319406406334308386) (lf 1099008065611399276) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 16711885001) (lf 3211577)) (node (node (lf 99516071190675) (lf 105565599039546) (lf 99516071190675) (lf 99516071190675)) (node (lf 137451504222362) (lf 8707529813608332689422) (lf 137451504222362) (lf 137451504222362)) (lf 1990851) (lf 1008913530189774888)) (node (node (lf 8265006124671624741008) (lf 122604673761288) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5302198343) (lf 1044928579018096682) (lf 5302198343) (lf 5302198343)) (lf 15906717900) (lf 918813497142902800))) (node (node (node (lf 13221601413) (lf 92369580261406) (lf 13221601413) (lf 13221601413)) (node (lf 401445) (lf 122606687076390) (lf 401445) (lf 401445)) (lf 1728707) (lf 8523849793)) (node (node (lf 113809185431687) (lf 9371810776238875213870) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825639461) (lf 6051171644292049518604) (lf 3825639461) (lf 3825639461)) (lf 1728667) (lf 3375445)) (node (node (lf 10671562903) (lf 1116994970491748410) (lf 10671562903) (lf 10671562903)) (node (lf 8389042205) (lf 8707628896098669903892) (lf 8389042205) (lf 8389042205)) (lf 15906676933) (lf 1008913531800387648)) (node (node (lf 1026919682362613922) (lf 116007872430092) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8560262142083443769540) (lf 1062977062656868408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16443662515) (lf 900803493189877784))) (node (node (node (lf 40133852274697) (lf 7084387480700872769566) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049810471) (lf 1062965521945559082) (lf 61026049810471) (lf 61026049810471)) (lf 581655) (lf 3211535)) (node (node (lf 9346855575561) (lf 102266661453876) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 765699906978791436) (lf 1499191) (lf 1499191)) (lf 794719) (lf 3342697)) (node (node (lf 972865490711134344) (lf 139651399532616) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 69823216705567) (lf 1044928582776586282) (lf 69823216705567) (lf 69823216705567)) (lf 66527500509225) (lf 1144037463741677664)) (node (node (lf 6715398561535624495238) (lf 1004396184921784334) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 100344827939109294114897932) (lf 1117027414004498644) (lf 9150485864056349065240)))) (node (node (node (node (lf 1138821) (lf 864790088797028380) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 116010289201200) (lf 92919941079177) (lf 92919941079177)) (lf 8191291231262545068174) (lf 1121531563521933528)) (node (node (lf 10403029131) (lf 9371729708147047514152) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 129756532932664) (lf 1450033) (lf 1450033)) (lf 6510288969) (lf 3162407)) (node (node (lf 114910844690577) (lf 9371846809433940754486) (lf 114910844690577) (lf 114910844690577)) (node (lf 94298575369917379513745432) (lf 8707655913298387664908) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 1892581) (lf 900827138058944536)) (node (node (lf 999886538786652302) (lf 17046683772) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663171) (lf 1062939679261130788) (lf 1663171) (lf 1663171)) (lf 15906726091) (lf 9371729694952907980816))) (node (node (node (lf 1409359877) (lf 112158508154908) (lf 1409359877) (lf 1409359877)) (node (lf 1053944579064422562) (lf 122606552809508) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 123709085573321) (lf 8389566573)) (node (node (lf 918813498284261508) (lf 139649252048936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816485367955) (lf 5460875831733246869512) (lf 102816485367955) (lf 102816485367955)) (lf 680011) (lf 3350935)) (node (node (lf 117110136283269) (lf 9371846811632964010042) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389140539) (lf 765690005736996878) (lf 8389140539) (lf 8389140539)) (lf 7047258181) (lf 878307492667850806)) (node (node (lf 352291) (lf 950337596096102412) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 8707800044979138199594) (lf 13893165191) (lf 13893165191)) (lf 140203773485263) (lf 116557896908816))) (node (node (node (lf 1006706695) (lf 6862972508620426952734) (lf 1006706695) (lf 1006706695)) (node (lf 303117) (lf 950356289807319082) (lf 303117) (lf 303117)) (lf 64327135043605) (lf 8389599329)) (node (node (lf 96217938911371) (lf 9371873826633658515502) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 6567680478356856487948) (lf 64325255864357) (lf 64325255864357)) (lf 9224371956932425629850) (lf 3359063)) (node (node (lf 12282159251) (lf 123158187999296) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244511) (lf 1062930883168157716) (lf 35738356244511) (lf 35738356244511)) (lf 15369543845) (lf 1144021520621748288)) (node (node (lf 1368103) (lf 950367282910494732) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 8707800059272789360708) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9224480056519836713138) (lf 9150341748868272947224))) (node (node (node (lf 79791760605869319544422404) (lf 105563719991326) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34637770711055) (lf 1098994318964588586) (lf 34637770711055) (lf 34637770711055)) (lf 1777863) (lf 3178773)) (node (node (lf 10035389073414974177288) (lf 9150485879449511854132) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34638307680295) (lf 1044923083876270092) (lf 34638307680295) (lf 34638307680295)) (lf 1843423) (lf 3195253)) (node (node (lf 12550660251) (lf 13691224140) (lf 12550660251) (lf 12550660251)) (node (lf 69823216607263) (lf 1062947379332612146) (lf 69823216607263) (lf 69823216607263)) (lf 136904835915977) (lf 17047249022)) (node (node (lf 8486322024707295297670) (lf 122605076463630) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 114912724033677) (lf 8121147447) (lf 1008889887736987672)))) (node (node (node (node (lf 1138823) (lf 918834384642424860) (lf 1138823) (lf 1138823)) (node (lf 97318121808009) (lf 122608701145156) (lf 97318121808009) (lf 97318121808009)) (lf 53331750412365) (lf 136905708339416)) (node (node (lf 11476885643) (lf 105564391079976) (lf 11476885643) (lf 11476885643)) (node (lf 3288670225) (lf 129756532932670) (lf 3288670225) (lf 3288670225)) (lf 8120901657) (lf 3457327)) (node (node (lf 12013756563) (lf 123157516910646) (lf 12013756563) (lf 12013756563)) (node (lf 4228341811) (lf 1062926485121597452) (lf 4228341811) (lf 4228341811)) (lf 1876131) (lf 107212585271320)) (node (node (lf 123705863954577) (lf 1004380791356112904) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681115941660810297348) (lf 9003056033251550101540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040943787) (lf 102264245534736))) (node (node (node (lf 4630683653) (lf 123153624596508) (lf 4630683653) (lf 4630683653)) (node (lf 401451) (lf 1044957720103157796) (lf 401451) (lf 401451)) (lf 114912724066449) (lf 140204578889967)) (node (node (lf 1171471) (lf 9150404811357684154414) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 765699906710355976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1810635) (lf 3293509)) (node (node (lf 7822230218758660702340) (lf 116560715481146) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 483357) (lf 765699907515662356) (lf 483357) (lf 483357)) (lf 7852564549) (lf 1008913531397734458)) (node (node (lf 1400995) (lf 122606285062156) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 1062946276330897456) (lf 44535120437257) (lf 44535120437257)) (lf 140203773255855) (lf 136349106503696))) (node (node (node (lf 9597689991) (lf 783713204902936606) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 122606955462698) (lf 1433647) (lf 1433647)) (lf 134704470204565) (lf 3162371)) (node (node (lf 113811198828687) (lf 9371954891426951331886) (lf 113811198828687) (lf 113811198828687)) (node (lf 99517816152213) (lf 720657313635139596) (lf 99517816152213) (lf 99517816152213)) (lf 6241820749) (lf 3408225)) (node (node (lf 31337759285257) (lf 139650862661696) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356146207) (lf 1062939682751217700) (lf 35738356146207) (lf 35738356146207)) (lf 16040927463) (lf 109964250021960)) (node (node (lf 88859811120685952352403462) (lf 1062972117002059788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15772262603) (lf 112434676557187076642734132) (lf 7379517368183718068248))) (node (node (node (lf 92918464454789) (lf 9150512888952648220702) (lf 92918464454789) (lf 92918464454789)) (node (lf 91277957943850287122137102) (lf 116010288398384) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 2023635) (lf 3408153)) (node (node (lf 97316511015053) (lf 139650057355316) (lf 97316511015053) (lf 97316511015053)) (node (lf 135252212596886) (lf 738667308461096972) (lf 135252212596886) (lf 135252212596886)) (lf 1843297) (lf 3449251)) (node (node (lf 1946329101) (lf 136353267253326) (lf 1946329101) (lf 1946329101)) (node (lf 4362592305) (lf 1062977066146562152) (lf 4362592305) (lf 4362592305)) (lf 136904835899561) (lf 837748699420655632)) (node (node (lf 57727649128487) (lf 1071979316391034894) (lf 57727649128487) (lf 57727649128487)) (lf 8707854109071898132676) (lf 16712130791) (lf 1116976278794076184)))) (node (node (node (node (lf 1204363) (lf 12482723868) (lf 1204363) (lf 1204363)) (node (lf 1044931881915957412) (lf 129756533358700) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 53331750412305) (lf 17114816755)) (node (node (lf 1946296333) (lf 113260972589096) (lf 1946296333) (lf 1946296333)) (node (lf 105564995961000) (lf 1062977069569114216) (lf 105564995961000) (lf 105564995961000)) (lf 14564368537) (lf 3326259)) (node (node (lf 46731190542357) (lf 139650191573046) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 8707800028486463782924) (lf 138001260109995) (lf 138001260109995)) (lf 1892515) (lf 1597468)) (node (node (lf 123708011454609) (lf 950352988990685192) (lf 123708011454609) (lf 123708011454609)) (node (lf 7822338331541218279556) (lf 9003074048749571244070) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8389501005) (lf 109960827043856))) (node (node (node (lf 11074084997) (lf 136347764326428) (lf 11074084997) (lf 11074084997)) (node (lf 2885984269) (lf 950352991003951142) (lf 2885984269) (lf 2885984269)) (lf 941365585509941392) (lf 140204243271902)) (node (node (lf 43433863667727) (lf 102266258800686) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639475) (lf 1098953083654176776) (lf 3825639475) (lf 3825639475)) (lf 2056415) (lf 3457357)) (node (node (lf 2080579607) (lf 9371954898024021098554) (lf 2080579607) (lf 2080579607)) (node (lf 1024065) (lf 738671706507608084) (lf 1024065) (lf 1024065)) (lf 16443580645) (lf 1144021520219095098)) (node (node (lf 99517145063557) (lf 950352989259120652) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035269) (lf 1098976173398360114) (lf 128107132035269) (lf 128107132035269)) (lf 1144045712696787118) (lf 711652306021744664))) (node (node (node (lf 13356032135) (lf 7600878300367170224158) (lf 13356032135) (lf 13356032135)) (node (lf 61027123601455) (lf 950373881993625642) (lf 61027123601455) (lf 61027123601455)) (lf 9002984002601856041108) (lf 3350935)) (node (node (lf 7600842271574581174410) (lf 1116988373421981742) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 99517749035156) (lf 8707529812508821061644) (lf 99517749035156) (lf 99517749035156)) (lf 8389369885) (lf 3342691)) (node (node (lf 88520954912905) (lf 113263120072776) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576148511) (lf 801734202898137130) (lf 34638576148511) (lf 34638576148511)) (lf 16577781927) (lf 14228676692)) (node (node (lf 100616656707719) (lf 122606285078542) (lf 100616656707719) (lf 100616656707719)) (lf 44535388872717) (lf 136905641205973) (lf 9150422813661565763608))) (node (node (node (lf 6198790635083801870468) (lf 123155906297886) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318524477583) (lf 1062972119417978928) (lf 97318524477583) (lf 97318524477583)) (lf 1826967) (lf 3440925)) (node (node (lf 97317584773263) (lf 9150422830154240180278) (lf 97317584773263) (lf 97317584773263)) (node (lf 66524816023607) (lf 6494019602851450667020) (lf 66524816023607) (lf 66524816023607)) (lf 123709622460577) (lf 3383707)) (node (node (lf 10551960982613777399830) (lf 14228095060) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953452704) (lf 7674611236765148987428) (lf 12953452704) (lf 12953452704)) (lf 1117020816129425576) (lf 9150296708473952649232)) (node (node (lf 31339370061861) (lf 116008409301012) (lf 31339370061861) (lf 31339370061861)) (lf 44535523106831) (lf 17114783975) (lf 1116979577059786780))))) (node (node (node (node (node (lf 155655) (lf 1144009971319816220) (lf 155655) (lf 155655)) (node (lf 31339370061833) (lf 116009618112550) (lf 31339370061833) (lf 31339370061833)) (lf 100949364644900102929432590) (lf 8121131065)) (node (node (lf 1006739467) (lf 139648580960286) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971407) (lf 14965784632) (lf 131403384971407) (lf 131403384971407)) (lf 6510288981) (lf 3473695)) (node (node (lf 97317584773261) (lf 864791192335286326) (lf 97317584773261) (lf 97317584773261)) (node (lf 66524279119897) (lf 8707628891700623392780) (lf 66524279119897) (lf 66524279119897)) (lf 1013431976446263456) (lf 13087408144)) (node (node (lf 999887088878043286) (lf 1144037459111149664) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 565315) (lf 801730897383931940) (lf 565315) (lf 565315)) (lf 1925227) (lf 95667175669776))) (node (node (node (lf 7158066364012550996100) (lf 13422362652) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 950352990869733412) (lf 129205167055019) (lf 129205167055019)) (lf 114912858317001) (lf 8389566573)) (node (node (lf 112709673787525) (lf 1008898683830009896) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 1099008066416705644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 14564270233) (lf 3277113)) (node (node (lf 117110136283283) (lf 864793391358541882) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126002723126591642) (lf 1098966279539032078) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 8929278100447367282850) (lf 13087604776)) (node (node (lf 1008911880453030032) (lf 122604673810440) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13893181639) (lf 1062942977796014122) (lf 13893181639) (lf 13893181639)) (lf 15906668748) (lf 113259361976336))) (node (node (node (lf 11074183301) (lf 756691607138664478) (lf 11074183301) (lf 11074183301)) (node (lf 401421) (lf 1062965521677123622) (lf 401421) (lf 401421)) (lf 1990867) (lf 8523817057)) (node (node (lf 96217938927759) (lf 113261375242286) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825639445) (lf 6124958620587021942796) (lf 3825639445) (lf 3825639445)) (lf 2056395) (lf 3391829)) (node (node (lf 10268893319) (lf 1144016568390221882) (lf 10268893319) (lf 10268893319)) (node (lf 1024029) (lf 8707655917696434176020) (lf 1024029) (lf 1024029)) (lf 15906676901) (lf 12886237248)) (node (node (lf 1026913085091496068) (lf 122604942196748) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7969930299079227113608) (lf 1099008059235991608) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846348531) (lf 927825091356753944))) (node (node (node (lf 40134926016521) (lf 102265185058846) (lf 40134926016521) (lf 40134926016521)) (node (lf 34637770743823) (lf 1062972119015325738) (lf 34637770743823) (lf 34637770743823)) (lf 103367511432038938879508502) (lf 3375377)) (node (node (lf 44531361898509) (lf 837768495059386420) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638441930803) (lf 792721504743063564) (lf 34638441930803) (lf 34638441930803)) (lf 778319) (lf 3285391)) (node (node (lf 972865490711117960) (lf 113263388508236) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638307647519) (lf 1062942981286101034) (lf 34638307647519) (lf 34638307647519)) (lf 13282196222757368004648) (lf 16644595832)) (node (node (lf 8486322024707362447522) (lf 950356287928270862) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 114912724082829) (lf 1117027414004498612) (lf 112160387203096)))) (node (node (node (node (lf 1204357) (lf 12080021532) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 122607358967856) (lf 128104447402149) (lf 128104447402149)) (lf 8781650092016033906830) (lf 136905708437736)) (node (node (lf 11476770955) (lf 98967321215016) (lf 11476770955) (lf 11476770955)) (node (lf 3288719377) (lf 130856849883192) (lf 3288719377) (lf 3288719377)) (lf 6510288921) (lf 3211559)) (node (node (lf 7674638247921714299016) (lf 918834387863830582) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 94300641436780481776877608) (lf 9002803818478277361676) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 1925349) (lf 918841536568459288)) (node (node (lf 106113677910169) (lf 1144050653250683000) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 1098968476816965668) (lf 1613893) (lf 1613893)) (lf 15906726059) (lf 100065222246416))) (node (node (node (lf 2483101701) (lf 13825064988) (lf 2483101701) (lf 2483101701)) (node (lf 1053937981793255562) (lf 116009483092004) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 114912858284177) (lf 2089087)) (node (node (lf 112159850864778) (lf 9372062974519473537064) (lf 112159850864778) (lf 112159850864778)) (node (lf 133603213615283) (lf 7231763262812585050120) (lf 133603213615283) (lf 133603213615283)) (lf 614427) (lf 3547567)) (node (node (lf 810731505810817156) (lf 112162668904506) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 483381) (lf 8560054940210190172174) (lf 483381) (lf 483381)) (lf 7047258149) (lf 1008913531129298998)) (node (node (lf 417827) (lf 1004380791624548364) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 8707908131370195288106) (lf 1646665) (lf 1646665)) (lf 140203773485231) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 7084333437505344225310) (lf 2617319431) (lf 2617319431)) (node (lf 892965) (lf 1004399485335765034) (lf 892965) (lf 892965)) (lf 102762974726248130400632900) (lf 8389599297)) (node (node (lf 113810124955787) (lf 123156980039726) (lf 113810124955787) (lf 113810124955787)) (node (lf 3557072917) (lf 7674485122781442850828) (lf 3557072917) (lf 3557072917)) (lf 6510321749) (lf 3424599)) (node (node (lf 12282224791) (lf 1008911877969543232) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956091) (lf 9002893894868871446548) (lf 69823350956091) (lf 69823350956091)) (lf 7449944167) (lf 918844288233209928)) (node (node (lf 30239724216359) (lf 1044951121422778380) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443753096) (lf 9002947964452679057476) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2007157) (lf 756688308603781144))) (node (node (node (lf 92918464454791) (lf 9371810767442782191646) (lf 92918464454791) (lf 92918464454791)) (node (lf 61027123585063) (lf 950357389721616432) (lf 61027123585063) (lf 61027123585063)) (lf 2023641) (lf 3195157)) (node (node (lf 10035389090457605750796) (lf 123157382692916) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93696104730989123407757334) (lf 1062937482385784844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1827023) (lf 3277173)) (node (node (lf 12550627475) (lf 9150539936938691559502) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 129753110380600) (lf 1581121) (lf 1581121)) (lf 136904835915945) (lf 139651063988348)) (node (node (lf 1384489) (lf 1044957718626762766) (lf 1384489) (lf 1384489)) (lf 130306155323533) (lf 8523800631) (lf 136349643374616)))) (node (node (node (node (lf 1204359) (lf 12214255644) (lf 1204359) (lf 1204359)) (node (lf 128104984289445) (lf 116012436684880) (lf 128104984289445) (lf 128104984289445)) (lf 44535523155985) (lf 136905574121688)) (node (node (lf 13624500363) (lf 9150485872852442087464) (lf 13624500363) (lf 13624500363)) (node (lf 106114751783081) (lf 129757338239038) (lf 106114751783081) (lf 106114751783081)) (lf 15101272277) (lf 3162419)) (node (node (lf 7748434236364146507923) (lf 1008906380411404342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341803) (lf 1098955282677432332) (lf 4228341803) (lf 4228341803)) (lf 1925351) (lf 107214866432028)) (node (node (lf 123708011454623) (lf 116009215262728) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840344261) (lf 8781442903887011250214) (lf 125907840344261) (lf 125907840344261)) (lf 16846250155) (lf 9150422809263519252496))) (node (node (node (lf 4630814725) (lf 16643981340) (lf 4630814725) (lf 4630814725)) (node (lf 3288686605) (lf 1062965521542905892) (lf 3288686605) (lf 3288686605)) (lf 123709085556881) (lf 1148555360443678942)) (node (node (lf 25840603766799) (lf 819750798014988334) (lf 25840603766799) (lf 25840603766799)) (node (lf 8929061900174174208146) (lf 1062937482117349384) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 2056413) (lf 3342661)) (node (node (lf 954862087049461892) (lf 123157785346106) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1024059) (lf 1062937482922655764) (lf 1024059) (lf 1024059)) (lf 7852564517) (lf 13087752250)) (node (node (lf 1466531) (lf 1004392886252634124) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 8707746005082144538672) (lf 57729259970569) (lf 57729259970569)) (lf 1144045712696983758) (lf 9664692240))) (node (node (node (lf 11208302727) (lf 9371729702649489375262) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 116009885745194) (lf 26941189316623) (lf 26941189316623)) (lf 9003002018649834406084) (lf 3187075)) (node (node (lf 6420178585566483398790) (lf 136351119769646) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322573477) (lf 6493920523659648335884) (lf 134702322573477) (lf 134702322573477)) (lf 6241820701) (lf 3440993)) (node (node (lf 10330573011789929414664) (lf 1116998269026631744) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956079) (lf 765703206855852070) (lf 69823350956079) (lf 69823350956079)) (lf 15638257831) (lf 13691805772)) (node (node (lf 100617059377319) (lf 1071979316256817164) (lf 100617059377319) (lf 100617059377319)) (lf 13893197963) (lf 136905641320661) (lf 7527091320773662916632))) (node (node (node (lf 92919001391241) (lf 927828392979054622) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318524510375) (lf 122607358165040) (lf 97318524510375) (lf 97318524510375)) (lf 1728663) (lf 3424537)) (node (node (lf 114908697059469) (lf 1116991671956865076) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107986125593821334) (lf 738667308863750156) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 12986944728738600517712) (lf 3187075)) (node (node (lf 10478164980977407000588) (lf 13825441870) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362543153) (lf 1071984265401319528) (lf 4362543153) (lf 4362543153)) (lf 128108474212521) (lf 9663905808)) (node (node (lf 31338833174537) (lf 122606285127700) (lf 31338833174537) (lf 31338833174537)) (lf 8117504253868195217548) (lf 16712130743) (lf 1143997876692549656)))) (node (node (node (node (lf 1335435) (lf 1116994970222805020) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 129757338665068) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 53331750395977) (lf 17114816747)) (node (node (lf 42333143965709) (lf 927833890537193512) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318457376912) (lf 1099005866588143720) (lf 97318457376912) (lf 97318457376912)) (lf 15101272265) (lf 3359031)) (node (node (lf 46732801155093) (lf 9372062982216054931510) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816283967642) (lf 8707908114877520871436) (lf 102816283967642) (lf 102816283967642)) (lf 1990891) (lf 13087244316)) (node (node (lf 1008894837821472912) (lf 1004396184519131144) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412634141899923931268) (lf 8560081977201117233194) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307833233612) (lf 9150485859658302554128))) (node (node (node (lf 13221568645) (lf 6420223629252828135454) (lf 13221568645) (lf 13221568645)) (node (lf 352269) (lf 1004396186532397094) (lf 352269) (lf 352269)) (lf 1008921229322158224) (lf 1148555360443678942)) (node (node (lf 81605370723237347941498886) (lf 9150422825756193669166) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64325255864371) (lf 8707908112678497615880) (lf 64325255864371) (lf 64325255864371)) (lf 1826971) (lf 3359055)) (node (node (lf 3691192343) (lf 136351925076026) (lf 3691192343) (lf 3691192343)) (node (lf 8389140509) (lf 9002749779680795328532) (lf 8389140509) (lf 8389140509)) (lf 15638241477) (lf 900827140743299136)) (node (node (lf 125906229469349) (lf 950356287794053132) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455598217) (lf 1062947375842574386) (lf 114912455598217) (lf 114912455598217)) (lf 1144045712428351662) (lf 810731499300290584))) (node (node (node (lf 7305658333200028598407) (lf 100066161770526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 1004417077522071594) (lf 61026184060943) (lf 61026184060943)) (lf 9003002017000365523092) (lf 3178761)) (node (node (lf 7600842271574581174406) (lf 9372062977818008420398) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 134152566751396) (lf 9002677717688710758412) (lf 134152566751396) (lf 134152566751396)) (lf 15101305045) (lf 3178857)) (node (node (lf 720660063086346376) (lf 123158724870216) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216705591) (lf 93469226237994) (lf 69823216705591) (lf 69823216705591)) (lf 15503777959) (lf 116561319788628)) (node (node (lf 127005875314855) (lf 1004392886386851854) (lf 127005875314855) (lf 127005875314855)) (lf 59928551661581) (lf 136905641205941) (lf 7379562404179991855128))) (node (node (node (lf 7379382255801213173892) (lf 1008893186271871006) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403519221927) (lf 1071972721602969648) (lf 131403519221927) (lf 131403519221927)) (lf 2023623) (lf 3522845)) (node (node (lf 114910844559503) (lf 837769594571014198) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339772715033) (lf 6567806579146423091212) (lf 31339772715033) (lf 31339772715033)) (lf 1013431976714764496) (lf 3473791)) (node (node (lf 10551960982613777399822) (lf 136354475212896) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581232) (lf 8560054952304818077732) (lf 1581232) (lf 1581232)) (lf 1049465172316979368) (lf 711647914283483152)) (node (node (lf 26940786647049) (lf 1062965520469164052) (lf 26940786647049) (lf 26940786647049)) (lf 61028331806735) (lf 17114783927) (lf 1144001175226662940))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819754091852234780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 116009886548010) (lf 57728185999369) (lf 57728185999369)) (lf 131405666967695) (lf 66528306077753)) (node (node (lf 2885787659) (lf 6715398561528040243240) (lf 2885787659) (lf 2885787659)) (node (lf 8781442908838841073806) (lf 127557509644344) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 5973385289) (lf 3260709)) (node (node (lf 114910844559501) (lf 9371810780636921724982) (lf 114910844559501) (lf 114910844559501)) (node (lf 66524816023577) (lf 792710504392294412) (lf 66524816023577) (lf 66524816023577)) (lf 942183) (lf 878301993096364056)) (node (node (lf 999887088878043278) (lf 16644014200) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1614019) (lf 9002812838871671652388) (lf 1614019) (lf 1614019)) (lf 16040960235) (lf 9150368766067990708240))) (node (node (node (lf 1089541) (lf 13690830876) (lf 1089541) (lf 1089541)) (node (lf 129205167022219) (lf 1004396186398179364) (lf 129205167022219) (lf 129205167022219)) (lf 123709085573325) (lf 1024117)) (node (node (lf 79174300680324) (lf 136350717116456) (lf 79174300680324) (lf 79174300680324)) (node (lf 102816619602099) (lf 720652915320127496) (lf 102816619602099) (lf 102816619602099)) (lf 16711884953) (lf 3309881)) (node (node (lf 99516071190661) (lf 9371810782835944980538) (lf 99516071190661) (lf 99516071190661)) (node (lf 532539) (lf 6272631653468280750094) (lf 532539) (lf 532539)) (lf 7315726437) (lf 1008913530592428078)) (node (node (lf 303139) (lf 1044957718224109576) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 1098971775351849002) (lf 15503794375) (lf 15503794375)) (lf 1957999) (lf 9150512881256066826256))) (node (node (node (lf 13221666949) (lf 9371702681051725103134) (lf 13221666949) (lf 13221666949)) (node (lf 892977) (lf 1062972118746890278) (lf 892977) (lf 892977)) (lf 1728659) (lf 8523817025)) (node (node (lf 113810124972175) (lf 9150512897748741242926) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852204085) (lf 6272532573176966791180) (lf 7852204085) (lf 7852204085)) (lf 1663131) (lf 3473749)) (node (node (lf 12282175639) (lf 9371873836529263165504) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244535) (lf 81368021663764) (lf 35738356244535) (lf 35738356244535)) (lf 16443547845) (lf 13087801408)) (node (node (lf 8412526037914533249156) (lf 116007872479244) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560226109437932765320) (lf 1071964470836232254) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577880243) (lf 10200776728))) (node (node (node (lf 40134926082057) (lf 9371783745845017919518) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585067) (lf 1071972721200316458) (lf 61027123585067) (lf 61027123585067)) (lf 1777875) (lf 3457297)) (node (node (lf 44533509398543) (lf 864790092823658548) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339772796967) (lf 87970325921804) (lf 31339772796967) (lf 31339772796967)) (lf 1040479) (lf 3482023)) (node (node (lf 2080612379) (lf 9150539935839179931724) (lf 2080612379) (lf 2080612379)) (node (lf 69823216672815) (lf 1098971778305130538) (lf 69823216672815) (lf 69823216672815)) (lf 13282128667113555558440) (lf 1335420)) (node (node (lf 8486285992611741450374) (lf 1004399483456716814) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 130305886871693) (lf 9150688575524852891828) (lf 116558433779736)))) (node (node (node (node (lf 1335429) (lf 98964368424988) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 14966587454) (lf 97318121824393) (lf 97318121824393)) (lf 1712209) (lf 136905708437720)) (node (node (lf 13624254603) (lf 9150404808059149271080) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622121) (lf 134154579509304) (lf 35737416622121) (lf 35737416622121)) (lf 8120901705) (lf 3260711)) (node (node (lf 3422724115) (lf 113261912113206) (lf 3422724115) (lf 3422724115)) (node (lf 94300641436780481642561560) (lf 76969975152652) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 1990885) (lf 954870333587488792)) (node (node (lf 123705863954585) (lf 950336496316022792) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734412161093) (lf 8707800041680603316260) (lf 46734412161093) (lf 46734412161093)) (lf 16846282987) (lf 9371765723749927010320))) (node (node (node (lf 4630585349) (lf 14227767324) (lf 4630585349) (lf 4630585349)) (node (lf 1053944578863022218) (lf 122606552858660) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 123709085573265) (lf 8523735103)) (node (node (lf 112159649513604) (lf 6863008546213539004462) (lf 112159649513604) (lf 112159649513604)) (node (lf 6863008549520194945170) (lf 9002650693891923230728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1827037) (lf 3195205)) (node (node (lf 954846693886673028) (lf 113262180548666) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959857181) (lf 8707628892800135020558) (lf 3959857181) (lf 3959857181)) (lf 7852630117) (lf 13087719478)) (node (node (lf 1351843) (lf 950340894631034892) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 9003056036550084984874) (lf 44535120453701) (lf 44535120453701)) (lf 140203773452495) (lf 1008885489690476560))) (node (node (node (lf 2617368583) (lf 95668115193886) (lf 2617368583) (lf 2617368583)) (node (lf 7315169293) (lf 950357389318963242) (lf 7315169293) (lf 7315169293)) (lf 102762089264516544363790356) (lf 8389402689)) (node (node (lf 96217938911367) (lf 9150593962542034059310) (lf 96217938911367) (lf 96217938911367)) (node (lf 7852171301) (lf 8707502790911056789516) (lf 7852171301) (lf 7852171301)) (lf 6510321741) (lf 3318163)) (node (node (lf 12282159239) (lf 136352327729216) (lf 12282159239) (lf 12282159239)) (node (lf 35738356211743) (lf 9003056024455457079316) (lf 35738356211743) (lf 35738356211743)) (lf 7047274535) (lf 954873085252239432)) (node (node (lf 88859811084653856798556166) (lf 1044957718492545036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 8781713142954398154832) (lf 5302231115) (lf 5302231115)) (lf 68727597867093) (lf 98966247473176))) (node (node (node (lf 110511187370119) (lf 9150485867354883948574) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 116010288349232) (lf 61026049777679) (lf 61026049777679)) (lf 1777815) (lf 3293461)) (node (node (lf 10035389090457605750792) (lf 136351522422836) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 100617260679318) (lf 6272631652368769122316) (lf 100617260679318) (lf 100617260679318)) (lf 2089183) (lf 3309941)) (node (node (lf 12550627467) (lf 123159127523406) (lf 12550627467) (lf 12550627467)) (node (lf 4362592313) (lf 129753110380606) (lf 4362592313) (lf 4362592313)) (lf 128108608430249) (lf 83572547584016)) (node (node (lf 31338833174565) (lf 1062965520066510862) (lf 31338833174565) (lf 31338833174565)) (lf 130305886822541) (lf 16712130803) (lf 10201563160)))) (node (node (node (node (lf 1335431) (lf 864793387331960860) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 122609506451536) (lf 128104447385737) (lf 128104447385737)) (lf 53331750412361) (lf 2056315)) (node (node (lf 7453250302387237781643) (lf 900812292772921384) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106114751783057) (lf 130856849883198) (lf 106114751783057) (lf 106114751783057)) (lf 14564368585) (lf 3195187)) (node (node (lf 1220629) (lf 9371954895824997842998) (lf 1220629) (lf 1220629)) (node (lf 3959840811) (lf 1062926485121646604) (lf 3959840811) (lf 3959840811)) (lf 1990887) (lf 107215269134364)) (node (node (lf 106113677861009) (lf 1004392885984198664) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377247941) (lf 1062940778772758566) (lf 125908377247941) (lf 125908377247941)) (lf 15772246187) (lf 9371783738148436525072))) (node (node (node (lf 9463472261) (lf 1015836) (lf 9463472261) (lf 9463472261)) (node (lf 7315267627) (lf 1062972118612672548) (lf 7315267627) (lf 7315267627)) (lf 123709085524113) (lf 140204511772894)) (node (node (lf 43432789811215) (lf 9371765740242601426990) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929061901273685835922) (lf 6272631650169745866760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1810587) (lf 3424585)) (node (node (lf 954862087250813060) (lf 9150593969139103825978) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8389091357) (lf 1071944682177413140) (lf 8389091357) (lf 8389091357)) (lf 6778560549) (lf 102265521143866)) (node (node (lf 1351717) (lf 950350790235832332) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 9003074054247129382960) (lf 57729796874249) (lf 57729796874249)) (lf 1144045712696983726) (lf 139647641436176))) (node (node (node (lf 11208351879) (lf 6863008537417445982238) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 122606955511850) (lf 61026184060967) (lf 61026184060967)) (lf 8117540287063797563540) (lf 3285391)) (node (node (lf 7600770206283894702214) (lf 11677958190) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702322573461) (lf 6567707499954620760076) (lf 134702322573461) (lf 134702322573461)) (lf 8389369933) (lf 3539297)) (node (node (lf 10330573028832560988180) (lf 1144019866925105216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823350956063) (lf 1062940782262845478) (lf 69823350956063) (lf 69823350956063)) (lf 16040911047) (lf 112163273277516)) (node (node (lf 96218610196615) (lf 1098994316951322636) (lf 96218610196615) (lf 96218610196615)) (lf 1679437) (lf 136905641320629) (lf 7084387477402337886232))) (node (node (node (lf 110512261177481) (lf 9371873817837565493278) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524510351) (lf 950367285326413872) (lf 97318524510351) (lf 97318524510351)) (lf 1827015) (lf 3375389)) (node (node (lf 97316511015049) (lf 7084387493895012302902) (lf 97316511015049) (lf 97316511015049)) (node (lf 135252212498582) (lf 8560027917512914272268) (lf 135252212498582) (lf 135252212498582)) (lf 123709890961569) (lf 3219847)) (node (node (lf 1302559) (lf 139651802185806) (lf 1302559) (lf 1302559)) (node (lf 532537) (lf 6494019616045590200356) (lf 532537) (lf 532537)) (lf 136904835670185) (lf 1116971880478375952)) (node (node (lf 57728185999399) (lf 950352989795991572) (lf 57728185999399) (lf 57728185999399)) (lf 8707854109071898132620) (lf 17114783987) (lf 864777994168942620)))) (node (node (node (node (lf 1597579) (lf 102262903357468) (lf 1597579) (lf 1597579)) (node (lf 1044931881915941000) (lf 130856044986478) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 44535388905489) (lf 17114816699)) (node (node (lf 5167521805) (lf 9371873823335123632168) (lf 5167521805) (lf 5167521805)) (node (lf 105564995960976) (lf 1071986467847127148) (lf 105564995960976) (lf 105564995960976)) (lf 16711950553) (lf 3424567)) (node (node (lf 83417800140907063963435012) (lf 7379562422871689527354) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 137451504287914) (lf 9003056020057410568204) (lf 137451504287914) (lf 137451504287914)) (lf 1925315) (lf 878307491057238046)) (node (node (lf 1008911880453079192) (lf 950356287525617672) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670170696942895236) (lf 8707655929791062081578) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906717924) (lf 112159850332176))) (node (node (node (lf 10000375941) (lf 6715371534432717832222) (lf 10000375941) (lf 10000375941)) (node (lf 892971) (lf 950356289538883622) (lf 892971) (lf 892971)) (lf 696403) (lf 8523849849)) (node (node (lf 87420906365067) (lf 837765196524503086) (lf 87420906365067) (lf 87420906365067)) (node (lf 3557187621) (lf 9003074032256896827400) (lf 3557187621) (lf 3557187621)) (lf 1728715) (lf 3440975)) (node (node (lf 3691241495) (lf 12483264570) (lf 3691241495) (lf 3691241495)) (node (lf 434205) (lf 747678905762365460) (lf 434205) (lf 434205)) (lf 15638241445) (lf 918841539252813888)) (node (node (lf 125906229436549) (lf 1004399483322499084) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595131529) (lf 129749620342840) (lf 128106595131529) (lf 128106595131529)) (lf 9372022478413690945710) (lf 819738698689249304))) (node (node (node (lf 1122313) (lf 9150404802561591132190) (lf 1122313) (lf 1122313)) (node (lf 34637770743847) (lf 1044951123436044330) (lf 34637770743847) (lf 34637770743847)) (lf 729159) (lf 3293449)) (node (node (lf 7600842271574514024582) (lf 1144009971320455214) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134152566751380) (lf 738678309214519308) (lf 134152566751380) (lf 134152566751380)) (lf 15101305037) (lf 3211625)) (node (node (lf 972865490711134356) (lf 136352864600136) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638576082975) (lf 882798996190953514) (lf 34638576082975) (lf 34638576082975)) (lf 9076870068535266164902) (lf 15033983072)) (node (node (lf 100617059360903) (lf 1004393985898496014) (lf 100617059360903) (lf 100617059360903)) (lf 100344827939109294114947140) (lf 136905641074869) (lf 7822284261949826400280))) (node (node (node (lf 7379454313395251101828) (lf 9371954882630858309662) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403519221903) (lf 1071979318672736304) (lf 131403519221903) (lf 131403519221903)) (lf 1630359) (lf 3359007)) (node (node (lf 88520417976457) (lf 9371783759039157452854) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279136297) (lf 765688906225369100) (lf 66524279136297) (lf 66524279136297)) (lf 8302034753247350751392) (lf 878307490117713936)) (node (node (lf 10551960982613777367054) (lf 15033401440) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581216) (lf 8707628904894762926116) (lf 1581216) (lf 1581216)) (lf 9150634525732254580904) (lf 92368640737296)) (node (node (lf 31338833158153) (lf 1098994317488193556) (lf 31338833158153) (lf 31338833158153)) (lf 100949364644900102929465414) (lf 9372063017957968363702) (lf 11274616860))))))
set_option maxRecDepth 524288 in
private def p17237 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x199e373866688cb1bcc23246ab8d561b8a35ac6ab0d69197e367865e8d4b1b9435245098dea1422003c6f5000d142636c850888cb1b342324cab8a9e07460d481d0995304fc0bdc4e902f5329e24684f589c613d2635c4eb18d532662538c98855f06d41574c1d83663072602c1b118092fe60d98bf897ff0b545ff4be383662f8a5ecc4ef17b108c60d98230839306bc0e441c7835e071a1ccc38707310e7e1c3839e8b9711142e54115888e04520e1c1af038507160d781c4838306bc0e041e9836207a20f5c1b103d508a60d982288a0713ac281450189d6140227fc4eb09fd13f627584fc83cf06c40f341e5836207920f1c1b103c51176220845c88af110422b445b8882116a1cdc38707350e761c3839c881713b4205450589d61412115c1b3045508be0d9822e845b06cc116440989da1022206c4ed081918d627786348c7313bc31c42b5836a0ad215bc1b5056d0ace0da82b2856306d4158418989e206220c1c4f1030506162788184830f13c40c3463b89de18ea64dc49d1935305e0d98c16984306c46104bfb83662fea2dec49d0b79329600580d6831713c40c54ca382f212b42004c69827a30de24684e302b231a461b4ca187a20fda64fc03700f51be617e813d0df132762258a80993713ac26f843109fd31fe24984db18fd30fe275818f187d31b6274813b02f51ade0d78c6c8d5b1bcc35b467d8d5a19f264cc5f50c2530c62788c30814b0294012444f887e113a64bc4d5192b046c37c40f180ca03c2641c4d91905324e0d782dc992317c43074c8f85ba323c16f4bd389d20da45e94c3389de30ca647c04503891bee274836517a519a635686688d7b1bec35e4c8d806e029a629c1b318a5322e1b382ec9913027420a80ec990f11bc240860e98830a9c6204c75891231d2176c1cd05d91a4e373869288b3110422c4c7f887e046c63f4125825604940124c8589e205340b5818a990702740ba42f187a2132a177c2ef09020bc2640c4b5096e0c8263fc5cf08a1313e2788c4e98fb13ac63e4407880e036a34ec6fb0d3931f625085008b5b16b463d46cb8df61b2c2324c7b8bee17ec29246fd8dfa1b0637386c098f3046c2e786f898ef018c0ac4c758236055a22cc12908b131ce2fa860e98e30a5c1be4c6f80c60552636c53f03852f562788bd48917122c21184f498d7137c21a84fe8d3f1bcc34f4c698daa19d6379867498af17cc2f785248c6f13bc0c284c90c6d19fe62b867e98cf187430d85248c7b13bc30f863c98cb1104270845898c7110422c4c618a72167a22ac44108a90abe08882ae98bf19e43394083863e055a040c0810012020a2d8c5ad0b6214922ebc5d70bba149262ec2a70639316e153832098b3129c0af4c578df61b4262ac4f1029a0612626c4eb18991be6244843f0df1314e2c6822c81c7038c0ba4c51854e0bca627c14d17a9313624c84dd0a01312e1d283ca98930a5c1c046f988a2055c362c6c50df219ca623c61f188b17c4621c4ef0c6d19e637c86789883051c2fe82f2987f050c5ea4c3d8be230ee2ef8c398932183a61bc48d09e92fe6046828317f115762ae855b090530d62c985b69867187c618c5fd0c6d30be290851500aa079a616c53b0af530ae2a0859e8acb03cc05340b18c121592049c093099502b6056800b016130a628a859e984f04bc0a8830e984b128c2414c23894e0582600c50f1801308613d85550422301260fc4a30aee184260ec09118391ace36786b2983b09dc1164c1b822200fc0964c198a9e15a260bc08d0b1a08ba378c38508960e4a32dc53b0af9185632d86f08c1b18342368614982b161c2cf465382de05b401240078ca6001a151c1a905ce0a8a609c5450b3d304602083ef015d0e861c383ef07411a5637a8694981f13141fb4c0d870e0e82605c5530af930262a9857a980f1ac4376c6e50dd9301602b81e68b4b06bc2d2468b8dea1a2a36dc5090cb61b6a2c5c5890b16132a5ffc1af0a92170c0e4800d05651a6610481af04ea1a640e2850b0a1a2ffa34cc0090016079c28a822c8543043c15046578cae1a62601c3870092152c1ce4c018a3a167a337c3870092152c1cf46598cb219ba34bc58d0b41195637b8696800b06b40fb82e700090f3634586550dba1592002c3cd000a0a925ffc1e7002608b25fec1af0092152c0e24bfb8b2e02541174bf98b2608b22d2c2af0562003428781c88b47168c28685a497ef1bec33f4bf38aa615e206ec4650d061bcc36640db81b6004c06e47a591021ecc05b89728f371e6c5f9879f08221e923cdc79b12b210544ad4bf58c7e19344a94bf3883e10644b246258c0618925f8c04d0a9e073a312c625130d2fbe04a84ca97db170c29d85e2957718243018aba8b0713ac24e843709fd16062c1850b0b012fae2758441092a120a5f4c4eb093e14025f3c08d014d2f962c985b8938f271c4e4848297c7165411645c58906132c2e285250c3a17fa311c3250c43188c310852497c30dd415d830a879b153c0e843c7879a11ac1e345918b22163c26544a5894a05825efc4a502c52f7637c86c497b713b41d283d1084a102a5ecc61f0c7116f6275843109be13f2118c593046116ee2de85150b750c7e33f86fb0ce10596253816282bb0594237815c863b0c7c264831c97af14ec2bc4bd582d606125e9c13f02f5023e045808f0995) (q (ReplayFast.packedGroup 6 0x22406b4d4f8c8a25fa6a6c4ed09de164c2ac85be9a9713b427785930aa616fa118c091046133f60b384d102e922760b0819e908b1b442428cfc908313c4275884109de211c320884491332264320889c8d231aac348489b89da13c4048805701bd210e27684ef09e222ac421889b06d616a454b4d49894e184a6a3c091050208b26a2c58d1839350e142822c996712840cc815e92cb0644659495b81a63212209c5c305650efe1df8959082e25921dfc413083a256a01ec3bf0a7a00f41cf43e3890e0f8a1e9c53907a512ae02b84aa85471704151439d807a14f41df839c8b4316342a285a09a8301040574d3f84f208b264ac72f0e220c043ad872f0e22325438d4b9d801e00740534b81970208cc1218b7c97032e0411c8b9c9a0f164c6834d3d881616e269dc2e102220ada69ccd39047a092c5bf4d39960a08e457c4d3784a208f45d04d3581e6041c2054d338016006c0974d31801200540974b0196022ea411e8b16960308fc1288b009a5f056c03d4d2d8a8a0712695c6690dad06160c681849033109c27e47918a92070a3b9c7730142026c3c847738ee6027c40c481d808207023fdc79506b61fec04d877a8f2b207404d879499ab023c6624cd184f230de2c9822a8953084c0e04405811e101405341b9837212a427a40d18c7218ec2fd8c66819b034406680248d97011402484568ce7146428f85b889d314342dc44ab83d617ec2ac863488cb0c74190816f0459100634286c10d0613a405b83a308ca12ac200467199aa1a022e3c5b317b10ac615885c90b8e310a331c16b033916b625a84b706450ffe1b383fe880b00fc021845687ff16a41d183cf07fe1012271cc7b0c750fee0208d0881cb310c2d68638817b108c61b4085898a0fca028c16b030d00c609e85eb099a10fc24684e3023633440b380830ce219cc33a836517ee1b2c33c8bdd0daa05e40ba844f19fa0fec0288085006203941d783db017a0e44357866287570eac061840a829305245ea4d298cbe1b82693c16d056534962e482b2996703140c3450389be140a041c11b0912059c041463799661404236846f0c6d258e4b1863f12c1348e69187b6996712dc25a8cb31885348e31f87b49953127421b8504992b135409e8c9498db059c6364503886a140a1f1c4d3071e0f8a041c13f010632a2667c3a3199d348630e8634928b34844a286451271348631f864b1275345668a893a9a3f347c121823904962bea68fcd1f15e208f45bb4d1f846609145774d1d808a346e2a481c89a3323ec48ec91d06d60d8442b491d90920d8c45748fb9a2e0d741b4884a917b22f447d891d06c222ca45ecd17117a0d6c4284d1786ca0d641b388669a2b0d6c43f4c3780c630da667c063199d34262a281c89a070e3c2274be386422f8c18e46c99a060f0a356c1191a1104de1538c80826304dc00681308cfb127c63940e38276059c244811b09aa1ab422886c30d922fdc33e80e302f10c7e18f844c9a2701040534d1181220092687c29906f934362c68c129a1717d467982a70c220bbc16f82dd008a14fc10681c49a130be40ab4d07811a08b234ec69d0ce1341602a8c9e9a0700f46064d018716132a67fc5490bc533f626684f48ae715cc3064cfb8b6618ea67ccc430c763244309861d0c36154c29d852499ef0d9405a817e99eb319c31a4cf388de11b46284cf180820722677c5870a4915d614a837c872b15d41ca83c2895b02dc25681b88db315dc30946bb816e05e22d7c0610db116ae2d785ab0a4911360b38bd282f7059c0bd43e3889a1aec1f14ced871e2ba266cccd902f132960048ca499d702240534409874a1022674c0430735328e240815e87ef0e8c65140cf873e150c1fb40cb8316032c06780248cff19fc27a4ce78be218d2672c5730a492f2e1c78bca99c7152c6064ce1884213d266fc2db17da0b8266ec14302c5336e2278bdd0da613d266cc463080112b6256817899af161c2d046e3892a1b8a10dc0550435335633c817499a7137c5f44cd1827a0c0463a4ccf827602dc0aa84e58cea1392659c48103090ee61d180b707721392356ccb308a10ee635683b8999b13141fc4ccb8c3e310a664c3ed0155331e1f98043073d331601f80a6998705ac0c546bf8a2e178a272c6830d7e1392660c0370156004c03e4cbf874a102a65ec13d0602056237ec03d07350f4e2a08610829f0f4c265414b829e052a363c49f09f90ffe37e83fe8d771aec3634cbb87a2102265cc49f0a0932de2568400996b16442dc445d88ba300c1704c7f8926046c63f8cb38d8a0552658c1d505ed32be26e849509f932b6024854b0391328e1e783fe99170b4c10682f498d313446534bf1854e0bba37ac4990c1a115463185730de91bde23e86128deb011c1ce46f3894615dc1e4847d0c211bae26f84fc8dcf15dc1e346e58bea1842371c4dd0a011b6617e8c688d9f0e5c22a414b829600921efc3df07fe1af435c44e589ca328a318c5ed1915122e271848a854306b415041f983f22fc20bec4e902f90a960d682a4839f06a40e741d38352074a1c8c38507210e4e1c28392880313942004451887e1142226c43f08990606274818082f313a40bc417f89d205fa202c4e70c61100e272840487ff13941ff41b989ca100a0d3c1a703711b3637b86ea8d5f1bdc357466d8dee19b235dc6e70d75) (ReplayFast.packedGroup 6 0x42412d8323069209a442580df00d20a6410485bb04b2078c3c2823913b9078e27684ef0b7609643c289e280d3096c25e84bb02120c8c1a482691096037c0d8847908f60bcc154884300d220f40f18a53144e07fc4c68201133a29846178539110d078e25e84bb0646099418a88ba80d3096c25e84bb02120c8c421834904d2212c06f847908f60bcc0f181fd05aa096410281c50a8a01a44274205808200ec102826b04da081c11e89c484db08f44c8426b847a273a102c99d14c2081c52940df89da13c41a980db0532210c06f8c051842142c0e2820484d313bc2788d19116e268c68b835f11fd037e27684f10012002c06f425b84b613b427889eb01b603ec507425b8212096c6a9826914d2098411e8239047e29244ea8a39154208244ab425b909a235a0fec555041214fc0e2800903cd078e27684ef0ab2079c2df80091299042625d81fd0b1a354c1158465045a0ab4005801f011a09ac0848a2f04962722084c1fd1aa6163411584bb08ca0ab4116800b003e09ac0468d450212277412589ac821307f46a9858d045a023411584bb08ca0ab4005801f04d6078c138810883c727541258a38821307f46a9858d045612ec23282ad045a002c00f826b011a004c44d829b09da13bc317878b1196343c1fe88c304b6078c084810b119e2374518426b8a8a11dc10a81c483fb07f442a826d13e22014138826b15423534523480588f213bc234884f068a22e43098d4b154218bc402426d83fa2154128824d04da18a442741fd853613b42788091183a036c06f89a10a1a343c00481c503f909b645f89dd135a1a6468389df04da27ca45fc27104d622fc6838d4d137122fe51c86991491213e27784f1109e214c46f889b06c622fa42ac4bb097a11e42348a950c52269c126808d1a0e26845178229152e27ac34c832114860b541378854934f269c4e449a389de13c445b8d171a32218214dc9a30536341c4d08371141e28844ed8271109111de2c681b308ee11e434c85450abe149214dc9a3097612f44da8321137e354c2c6822d003e0ab40d9847708f20a6c4618545042a149434c855e937f11e423481fd05aa0dae034860f06d5268e5208105134626d61a4822b139216344d3c2511529268e14d8a410212041425e84bb11360c8444582d303fa163411680131346318410e49a383d6142c2cf4875817221d20fec1fd136a09344e949a189da13c46ac498992fa261c320898893330dc46ab4997811a314a4c9c2750645263611c824d14c907e65068243140506a60d481f8930b0404682495592aa2a5460b8a57047228bc4abc0411a59255611f824d14ae28bc046822f0082253628681c491b7091c11988da924f023411449118a7e23de02081c491bb07fc0f7899891b72a5460b8a56919f27141258a2a918b091453a48c39366092c501489d8aaa07920d0c1a1137e090c4da41a184960914514419f89d613c40d08075033d21a629f8868911713ac23d84f108d22272434c21706ef00ec0e241fd849607f2102c88b040a28aa1b8c37106ee2a12102c9a304062a220fec251146d03e627684eb078203e421e41fb83fa07ec51481ff134107ee10281fb132d07f65388a2b03fa268a041c2fd01051fde2aa81e88f9313c43fb88690f92046c4fa48b589de13c46af88b506ba23064f3886c916b357c27784f110b2241c458c36311ed222602a81e890ab183c42a4649907220c4322883486d713bc275836b130a2634324898286d713bc2758957129a19144aa43618b5225d21a4c4ef09e20d241b583611091218e2ac81e490ab13bc27588df11a2191446d484f89de13c446f885306d222d2134c26914ad20f60f689e913ba08040ff89ed107a264a425c47908f60bda1b5c36b06930d24425436b89de13c4424886306d6249a424c4ef09e2230c444889b1091213627784eb109a23623c2c4ed09e21e1442780b71189213632088cc909321544268351109121561ab83691161212e27784f110aa23041ab884a90ab13bc278834b069a215245bc4ef09e2346442a8911116d22e627784eb1172234c32588dc9173190431f88ce913712f425d8c5a9117222c10381ff1465222e4d38201132d221e2aa88b8907f01540f3483d80aa099e2aa81e680d318a43138aa48097012c034425d913602446ad821884b713c412e825b107a0da4443425d89de13c4423888b06ca224212dc36b06ce20fa12cc25913c609c4534425984ce09944f9425784b2095c12d825c84af095c53a425993e62a5c12c8a7e9ac317042e84d5f89e2357c42bc35706a20d3442b4d5f89de13c46af88ff069621826afc4ef09e20d1c1a78866948313ac27881a09173079c00c852486bb0da41ae8862911313bc27888b9109a0d8c461484389da13bc2dd88431111226e140889a93cf0d6c493425d84a609c413689e71136290212bc25304ba095c4f5889b14850d861af836110d90d562ac81e686a713b427880f701b50d2627784f106aa0d4c1a488669abb01340e8498589de13ac32386510c9a26126adc4ed09e2014c06f491186b6230242dc4ed09de13c4488887706ba216a488c4ed09de0d8c1ad8910911313bc278888911160d8c41e4d5981e6036a6abc4ef09d6254c4a88641129535562a881ce9aa713b427785ba8f1713b427784f110aa232c05b878a9a3313bc2788d189aa3))) (q (q (ReplayFast.packedGroup 6 0x44415a43a98c3e0c8a038c3a900e20f223cbc79716d91f26286851d0bc51ec62a488f68f2f2cd40a98ab48d7704ec35d47938bfa18ea3c2c5c30f091e3e2c6822a81570234055421b843e086c03e45cb8b962eb23c6c797016e24c23c5c59b013e0f823c2c5490bc9125e277861f17de0c8a182c309060a223222ecc63092e11723c1c1af05b50d3e1a7834b11fd0d1e42b834710cd1dfe24e842b18951c7e5c18239173d1ab65948239165d18de31b8ba9062e2ef231bc31506262e822e5cba50c0e2ec22c4c3890886120a2b6c8250ac61ffa155c27d0c690456155811489ff2c342258ad4822b050408a415f88ce11d40af44db88da328a1a3c34b068d13361e583c50a7a303225ec03700fd10b617082db0b860ada064c0c9085a32fa25dc46b09fd12be21784ff08d611bc20584c703050d362698d02868f0d1c1a6886086bb04f4356435186a20d72254c0391a5d0a8e15e82a2894f04fc67b4493923a18b447d447b892632f2084c547021111de107898488cb137c40c41858286061220fc5931a7d0f8e0468d4087bf00ec25443d5890a133466d42ad82860ab20cfc495033d0e860ca863687070b6468e43718aae16e21b5c4db18f10d4e0a38cb283af0a9c0de81bb03ad0d260cc86e2855b06345ea429b879e0f7a138c2e105b6170c2f1426d85320e0a135c7690b361d52134c49509ba1152132c38707121464288849d086e0f0c1e280770af509762f88d4884b70e1c29185110936115c22a81290bc9096610981c484af1dac110c5a90e5106de0db824d1a71086620f83e2840b085464741fd842a24420fdc49908ad07e60a682f683eb128c36c41ef894e32420f1c2150c190766046822e83af0bbc0ed81dd0ca6068e3108320818303041ea840a8343335c2ce85890c69067e26e84568213114c1cf40f98ada339206fc5530b1e1492036c49f0be233e2034c0910b26350a02bc05700d20df202bc06901be068402b81e303f203fc0fd405780d20dc406f81a100da015c44940738086150c1d0406d80d2037c0d08073145208e41268a4d00da29ea039c06901be06841218233048e289c51b806d9136305a02bc06901be07e403480df00da015c039819f08f611a4520816280e713ac27881a303f101b645a80f880af01b408482ad0556015c0da80df06e201a425e84bb01f20c8c046822503de00940eb807303b208620f7c4ef09e21d2c38f83690e55075e0128525007e01cc170853b043d01b606f837100d212f425d80f906462124683825d04ad015e06f837100d212f425d806d0432075c02b80f9069221241918bf904ad078e06f8069148207e207cca2f048629d206fc0df01f2078c0cf888a83c70b4c0f184bd097611e423d832502120bcc45a81fc821301a408441e385b20b4c06f81bd035e01a40f781f5045e16340f141f588f212ec2e5847b003e02340f1858d045614940ec82f5116a23144e441ef89760b4c25e832083c711e4234836a81f301a407c81e305a604220f1c069141a091c50e80f9046628240468c11142612bc234845703c60b5408441e386e211a423d815f0f9227d40348a0d0466282407c8247143a305c27782df14460a9c2258a0f12920da44804109897a12ec190847908f60bcc45a88db14e9037e03480df038a0104022803b111603e650682451365037e23c84690a8a15241b540699332037c034829501f22a144208109148609d40f140f980d20a5414b80df01f2078c13b827513d6290c0f784ed09d61dfc05b889883c712f425d8a57064625540fa40f981be01a425e84bb01f20a540f18a85044208141918954840b0a5c13b820513d5088625e84bb09de13c4423810912aa264c52141e380d203e406f81e303fb295c0fac23d139107be0848a8483c70a5414b84ed09de13c413b827513d6290c54281090f06227c05b8846821307dc0f781f5152228bc43489a481f30dc408440df86e203e406f810989de254a06fc0df00d2042407c837109e221ac07c837108f211ec17b8369120503e606f806904b203e4084884b03c60d8c1b488f883c7042442581e304f208820f1c84b09e228f452982e910b9042613e82750c5e29a207cc259021201a414b80df09de13c407c827b04ea278c102886706661ff207cc29709de212c0fe825b04ca106c0f1829509de09dc52e8a53147a0ba444881f503ee267407c8a6084cb1e5c1ad878e84b713b4277885b1261096627784f104b2221412c8069097a12ec191827504ee226c14b81e389de246c10281e284b301a425e84bb064609d413b827911360a5c110836909da18bc4f9890f016e1e32110c4f110ba18bc12d410980d20a5c06f84bd097613ac278810911360c8c13b82750442096443d425b94920ba4546425989d60da4489422189da13bc27584f110fe1ec44b88917016e078e4ef82e913d1042614b84ed09de13ac278810910fe1ec468a8971122e02dc425827b04ea278a084c4eb09e221ec27583631269037e25e84bb04420c8c18a84ef128201a425e84bb04420c8c0f18297062a096406f825b02121e4c27680b7125d096e1b4827b109623e212cc4f110c908162778205016e1eda102c4ed09de25da0fec4ef09e222120f1c371097a12ec1108323062a248a084c239047e08f44ee89f112ae26b206fc47908f60a5465888b480d313b425e84bb09de) (ReplayFast.packedGroup 6 0x59411a821516c62acc1da8b5d000e2d9c16386070c1a23aa11ac02916a2166411a8b6312220c6211ac07f156600a45a88bfd16be0ed411a838316ce2d743158207112d08d603f8ab300522d445fe8b5f076a00bc2cc8b33063206ae5fe8b5f0a6201043d881c116ce0ae422586f10d621bb431589710ba501fe03f8165848e2d6203fc02916a200ec2cc82130632040403f407d80fa021e00980a680ff01fc05340298b322632013c0890ac9001e3c883830a92346c67881ed004e012401d8165046a261444f820900522d9459a8b7113022dcc3cb8b570356021c1c2854f009a01ac32e868b000e357408782e317fe2daa014c24116662d7c5b18b5d16aa0ed40148153009a1ad4330806a82cb07b4569816515da2ba4553889f041214c45758ae115ce0ed42a7804d02a601ac33086ab0acd0c663d08ae3047e2bb2101c535076a080c18c86870d121bb435585d10a0e15a24c6c24d04722d924c2cab504822aca12cc03b04b11e7e3cf80a10ee920a62b48d2900d51a4634885688eef1ddc04d809f105126065b983b516e125c63038b5c8f43094411e8b648eef1e8405087768493168c11a80ad02c908d611a824904822d6211acb65046a2da20b2cae515da08dc571407580ea059236ccbfd08b50fde25185f50db10d361fb834c8f170f3c3c546c394de29b41738a3e889f046c22746bd83360dfa1fbc6c30d7a0fda4aac19b17d1114626a8450929b177c45b491985160dea40ac8151231252631483e0902b0d1440a417589aa046c0ba43cd8aee0f324a3c49f032a141226dc15d09b60f046a440f1852603c2209c31d064605b420945eb911619da295c19906fd01460628050879b128c1e543a98a9214aa157c2d3055d0a460b583a8839f0f340e7427380f22f7a0a0c29104e5048e0a0812318b110064a7864b12a106061538bf1063a0b7434c837a82d317ac09f835b091e02dc0b484010301216e2858c28863314d442d425f8632097c17588ae86e3120c2c88370926315f42bd85f5184915c600682b6859b15c416882cc859f0b3c5c242c185820afa44fc2150d6d07be6a4853b03dd0e4e0158529076a112c1c9889f0ad124be0ca81868347079c0a38bf10bea0a9c6798c7306fe184c2ee86630aaa068a490c14f0a49079e2fa8c50828b016c0f3406f828a01bc5ef491d88ea119c0b0491b8a721832489c5f10c75240e2998902921f1284282490388961bc460385d29203041c056407f8026002c03f48ff9a72094411f8aee8243043c09048fb8b820a920d3c52d034d22c617388b091f3124463b48f3899e1084653477f816e100c3bf48e9833231f2445c6bd17ee059c4454183885e060a08fc10f023d0e9e1d383c891bb229c32588a891b7192c41b40ed9a5603b2468c16b19962f642408069031522c634586951aba141c15248938c9618fc4c041c7807614fc0e34091812208a2446c447088204d240cca870c0a2a722ecc88d0ac623a2295c2d9103106a629581a908b30e44357868c83bb22c444941db893611620ebc1d7054e0c7417782db05ba07740ed81250bc2176411385248b2b165411742bf857e2e1c1618bba857f0aec15f8b8c919f285450b84ca8bd317d46584273839a09ca0fdc5e903f61792463c04f04aa073a458c243049a092c58548939126091c1288af091272e0c1228af88d9f165411546c1888211142f444878846224a23fc4210cfe129a176c5eb05fe0bb20c1c0c7090e064c25984b7081611fc0c145db8286063c0c4459786ce07345cc40298052149c1ee83b5072115c65a482cf167515ae2cb822c895b22c416f445f8ae215ac633434b88be0d8c1a5894688bf24841ab893088071af45fb84ac83731a140dc86c108be100a00bc017003a0352257c0f90c250d3e2ed84990d9d0d1e1a78346890f064c257434d890e0d320ebc1af03ad1016220840480630c040184401883210021ffc5ed07fd219643283f48b870b542e185e88def11ac37b48c3816e02d446348458836211420d817c8feb230c3fa48cb8ad6184a3c0c78100c62252464c9530c822542462c8f30c8223c2461c6410fdd18c617e8630917f1fbc32087f091772f6c13f8898917325dc320897482b301840ac48b789323192231c2a7063a0bbc13a837c82b30bf40ac417f8032007c1c480d5081505f635e8bf7016e05fc0be8463196d02ae02080aa916b110c68048b199fe0b6a3c1c1df17e113b60da878285e313b417847a981761ea244fc6af0dbd12b605b84ad08c6100a44cc3d1084a1022449c06301dd22462678ce091170f3c05b8cd883731a145fb86c10da206e2228c11b08a1221e02281348213011c0844813871e204a08ac12302290d3e1ab834e90ff06d40d9831c87570eac32942ed827e0d94176487b8a86150422a486b807e04ba432c5430b3d2186290859e90bb014c012485b805a069a08ac16d0229033e06783f490af0fac6744789919202dc3c443f788220fda25dc4df084e12ec65d4397872e09a242ac3691161213e0e688d0909b1274426477f8cca03b20eac1d517e11b2621583a5093a1b243bf484d885613f22bcc5390af109c6170854104e10b361668b8c9097144429185e48bff146429185ff0b11212628885190af1210e10987b090830124671483d8a1a14542bd4819808a071a402c0451a111ff669d82dc8223)) (q (ReplayFast.packedGroup 6 0x4b61c38011004604b4425845a84431b343a741cd8d9601d20dcc2a70959057628f851917b20c741be82790b7101d603a87210de207340dc87650eb2147c28c85110c5a057426e84df046a0ffc1ec85890b2e066427c85b5044215f430685cd0e361d6c2cec70501c61c42110c5110a3e16742ba822104d62f3a2cbc1b902ba137c2c483d90eca10ec65c458987b206e411a815d09be13740cd85110a3e16741c3875b0eaa1d441c7826b16e10f660dc823507b211e60cd8ca887b306e40ae84df0eca08d403a87590022007c00c80d7015211e438d875507b21c1223cc49f070e00441c48019033213e423c43ff893e0e1c00883890032103c65c819b03320ffc23cc3c308f20f121ffc3ff0d0e10643a643ff882a1044380415d82ba08d60e6874682bb1d940dc88e9046a1d6c38d81b90eca2554382816703721d94474849f09fa103c3ac83ff0b12222c04e867702ea057438945898e1a038c313875687ff1d640dc87110912046c66785e8851f1a4438a83450e7101d603a81cd8eca1a4439a85eb188e1daa03ac0750eca06e43828011003e1d1c0ca8be909be02a4626869100461cd43aa871b0eb60ab404e8711025e046c56941b983721d7a03ac1b90eca1a443ac851f0a32006403a81cd0e661d0c0b58c47032231544b287630e5a1c9c2df81eb0b52165c1368722839b1a440e6828f0e96311c398428f87421daa0e6c49f032631ac34887590a3e146431685b50eaa064c0e680510e69073614782210e52073439a428f881e0a3a0e6c49f0b12073421b828f928e1d1a0e6c72f070e0d9c3a883ff0c2e18641a984dd0eba0e3c5e340758eca1a443ac851f0a321bc431686f30cd616d424f85890e6a0144110872f0e5200440118075046a04bc3888631166e046c3ad40758032146424f858903d6176c03a8725051e07345ca80fd197119ae0dc866b0de11bce0dc86f1032619aa378c6910ed61cd4623876488f315dc03d41b98eca1a4439a8c4708f105e62688167083602dc0dc840302f11b8e0cd86e28a07066c28146ef870e1c3438587130e1e10442e7838f17991bb63a885630e491b7e3ad85cf0ed11b362e787528d97192c3b446b38c9a1da2323c6470c9a1db2358c19f070609a233fc191189111e6358876a836f06dc47f42cf88f2183a15fc2bf059e0b1c15f417b8cfe05ea358c6410ed10f6605b83d88d231c6c19b87688d0f1cfc0cd87028cd7190c3b046318c861c722f5c6430ed117a62de8750846b0e1c0088023033e08d413445c38bbe14ba24dc49b08ad0d4e278816b116906060cc801100460d4c0c081348b33137412d452f893614ba0e3c217038d16262fa84f1029a162227ac7b7110a02dc4bb40ed81da13d2243cd2b090d159e59686091655159658a8609163d14f62a485c28a6314c44664535808a0712298c8d70c82236228ecc93191d050e5f1822d0a3a0aca03ac14300e911fe33a847e8a5f04a422d4461825225321f0c6b907c10ee6031848f02760ee430484608a4f05342f4451782ce17ac64144e585160df223fc49118dd118605b8419074604ec27288f882bb135c1e784151116027435c8948808f011c37e815c8893137c47443d9813a2b021c0c19b07010eee3658d1a873f32bc134853d077615f2048c27701210e6e09e8630840b081416e4391899e11fa1aac4d102ce19fc37d424198be31d211ac5df025907962f884a308be184a0bcc1790da2118427a4047808e0e6a0acc13d02b106ae0f288630ab618ea0c4c189030e12042648c428213145c2bf407f884216ba014c195189d001e2c38c2a800708fc001400584fa0d52001cb5d0b3200a45a8807f075a04245af8531000e08d45b3831900822444163862b038a07045b1850b0c0e06ac59982d316b617042e886e90dde1a2c34a86b3000a2d541208391000600bc47d8ab305c62222120c59902122d7c18c824716b20f5c1ec890116c106ae4888b63006606aa11ac549038a010418c400782122d7c03f83ad00522d442cc81ed048e2d64109820915662d54017804d046a001c1c182d50572159a11ac02916a2091c5ac821516c608245aa854f02122d7c1098ab300fe07b45b386f3058e14d4315860711e9059601986f0821300a45a8854b02122acc12c816482132d740148b510092152c0e482b917fa07b403f83ad02122d9c1c182d516662d6c0158153048e043c5ac820916aa01342b2410980522d445fe810916aa08240b241098a5e00a45a88bfd03da01fc1d6804d02122ccc015815300d61984355824716b208545b186071831048608788b0821314bc0148b5117fa07b4024854b039201fc1d682d316b6091c1738b59042a2d8c303854f0d2232aa03fc02916a2166403f8ab302ca08d40f6821504122d8c5aa8b5d0a4e153c1208b5f0a9601241cf81c908920ae40848b670c0e04841698b5b0c560b9c2e98d5d03b71a2c37441218092152c0e4810916ce181c1cf8c0309c2076c59988b702a61f8c1db8b6107d60c62084c2b90092152c1cf844902120b545998b5b0056054c0878121116219aa120c16500522d4411a821516c608245aa854f00fe2acc0268b5d03da00bc1da8241057214d45b3838305aa159e5998b5b02a6043c2b2c06b1162197229ac2b9076a149c303862b072615a459986df05a61b346b08b5a848316640148b5100fe) (ReplayFast.packedGroup 6 0x11cc2338bfd038a2964528853f14be18441e48607040e0b22029ca51000a266c4fb802b005a2894220847508ce054c0b0805303da082410a8a3b14be01342a785290c0e0e4c52c866f075a20a2029c0051336054c0168a2508822ff452c844b0fcd00160168a25035e12fc22084730962119c1098a51000a0b0c4dd805313ee09644348bfd0a8a152452f861114b20fe45318a6b0c0e112c1ee896680a700b4512800500a6084c07b84a9140d0016528802d144a084c26184c108e6119c00283a914d609641ef88690a8a0b4c52f861114c6293c19286070c56250c0afc31314a900164fb89e114a200b4512803b042606bc26184bf08861104223847108e611d4233825910d22ff42a48a5f14b229ac308844b0c0e22840fb8a3b00aa00140d88025081a057c04b896d01fe062c3d580b710f107fe2a788c68397154c0e541df88820b2a0d8c443088e06c402a8025098612fc23b807b01ee025a0d4c3b5035100b6528802d0486292a0e5c445088614e467740d582a2069a016c0d5039628ec0d88445088600b45338559000a266c15f85870a4a14e42a0854314be29ac52c86070c4e080a058c5870b7100b6175802d0b4e077c0e58a3b098211cc2338635016220fc2aa8a5f0c26080430488ac8163169c26084730c6a266c0ff88aa805b03540e58a3b03da083c108899b14be00b429680b083bf072c51d84c3098212fc238847308ea09f4155827b14ce10344f08a5503160c8c16b829703be0d2c1838866869718bc3c641df85ae0a5c26184c1039628ec23a827b031629544f08471097e09f420684730556077c1b184f4861f0fb42d141df839628ec22284c309820c8c2238a550626293c15b81df08ea09ec0c58471097e09f42068a6708e60aac187862f10ed0c3e16b8297052a11d40e58a3b04f6130c0c589e104fa299c23984c105560ff452d8307108e08040ff824b14be266c4dd83c109790c1e0e58a3b04fa299c175c62f14a90b5e0e58a3b14aa0dbc26184c1064611d413d818b13c211c425f827d081a299c23982ab12460b5c317886c85af0d2c1b18a0707fa02dc52d810b0f310b2e1d683b5076e296442b8a5a85930ed444a41a78c120de418740b1834e153434486ab0161035615c82c9059627dc53582d701aa26ea16bc03f1119035606a824f14c500e601c888c82b71104223803902b5072e0e5847308ea0bdc52a82cd85d22052161c0370886111c044885c82b7056c09742c1857e28d411f8a24857f093411c8a62857b1104223886a8243048432e428f851e094411f8afa851f2c2c11e8b9e850b0e0c0db40d58a821b0200fc50b0a1a16da00cc019003e0352140c2c1057d09b616682c505860b1c59e4005841e0012135c4ff161109963c480b50f51096e019890284af187c07241a9805e06a206bc4d701ad036624880d880ff133c03f42358912113a0f7c5f103dd08c62c38c608443122422841658a6605920bfc38b02fd025604a856a839b13841a741c38502301428a8d46833f05bc24b417f82fe008a0c9c35710a906162f985551a9105ee268817a8303054c035400580aa00120bbcb890c062e320aecbb905d62efa09cc2e71029002e0e181c10a1a002c117412d95b22b7415e8ad681af10543c54075850a08c2014cb6f16d62d9412f8b56804701d401186b30e8d0046008851f0a46007c2888137054e096c18e85e305ba07140ea822c8047008c03a86cb0ebd008e03a86010a46144401185e30dc6148c28880750c02008c2f283870bc6067c16b8117051e166426e849502ba13f401480750eb2035c2188d230e221d4424780d881af103c38d802900ea1d6469185170ea9008e3b4875900ea00a4011812d003205dc00f860104ca035c1c382690b9e04e438280b7164a066464a413980ea00a4147871b004604b43008265070e09a40c085cf0b39008e03a80290e3614ac1c382690022008c09781390e1608843a7811b01c62ce40cd870082730e1c13486df025a1da4008838704d2008c097860110921c4409d811b18fe2d341da8b4e825b0e1c134875a81b31064667402980521a4403a8721039a1ccc06c873b0c7e1ce206cc3a106f500a60e6875f0e420364014812d0c3e30c2096c07517ea1da206cc0750e4206140c9826b027211bc0b58601003e006412b826d125e036409688150dbe1c6c3ad87110602325a096c38704d208d4096426d860e1d1a12bc3070eb201d43908185032609ac240860104ca0144339863d04ae1d1c300884904da1bb45ba430780ea191c0c982fb8902332a135c481027209ac665864684d7065438487490e561c5c180836b0e8213741a9861f096d064e390818500ea00441c4801f0a2200641ec83a10c3e2f5466183530326137426f84f709f203645ec827f19ae09ac22b84cd00be0bec38487490e561d041ff871685f70dcc18382fb0e0d0dce5df83731765115e29180750c0214442f18721032606143ac84570dde1e6c1838bc087b31c840c284f100ea18042ff849d092a0f6422b8bd4896f18fc3a544578326065437f87090e921cac3a0873d0e2e018c1ffc13d18fd0f663238074830b1c840c282ad039a01d461f87430c9a1d820c2c721039a01d43488733030a0dee398864d0e7106160c284b711d109de22a82d908ad08d61c3827708ae0b5c11a831c84ef16b411ac27706f5)))) (q (q (q (ReplayFast.packedGroup 6 0x1c7a152cb0704862bd2150c605048100860078021025e13b2120c167027609040ba428f851e08cc1238245160909f61dd8454801b006c00680a684f71524678425d8a161afa12ac13b091a05ea127c01f181216ec00f86c884770c7469283228423228c10888a8842f17c40d88c428423190445540f1813603c20b7c49f08c903ee1168095045605bc26540f7974e180c5d140058906084410b8483088203f407b80050cde2ff410a83ca800b03ec500823b049e00146a28a1a842f03ec07e8483142a120c10880f301fa12fc25883f501ee0f1407d899514220ecc1ed8958842303cc07d89b0841f14fc10a857a8407192c3f441ff8c3618742d884e283df06441bf41df91de0c143e7411184da044414041db8c9623ba0d8c1db03620cdc0ef81db068606c20efc61f11c5076e30f881b101a0cc40d841cf8c36244c12e81ef01bd06c60d8883683830cbc49241b191e2187c197893e834f106c4ba4181890e057e268848a82a3013c2a78255039d048619b893c823f193c326897c821f21942d140ff867a0cac40440e7884e0f446638ca080d701ac54d40d593fa2a8c2258a9880d72a8c3038a8a807b3434000403983661114221858d0a8a1492017c47308ea0bca016c5490057184c2f34001805a2894017800105b229ac5288605007200f40158333066a20ea01cc03d00560cd40168a25005e000416c8a6b0242110401c807314b214cc1c282d3149e17040d682b9035e1114221847308ce180430880f90ba208340e585850dd228ec53385510a1100e60028039149500f60168a25024200145258957007100ae015802d144a00bc00082d3149e294426084c3064a11cc23a803d041a322c51d82e711f900f60f68005149600b4512802f000229441ba82d914d60b4c52785c10242010415c8441088e297c29486070ba218543548c26805700b4512802f00020b640154001800a292c035803d000200b4512802f066a27dc26184c108ea119c52880d514be21a44cd816102a6189c08787d681ab29440908441000a292c000824714c601cc23884670ac203fc06a830f0785035607381ed000a292c0168a25035e048416189e1041628ec0ff868f0d4a1a343578441005e091c531807314b20ae408f83b114b6040c1f680d51981047e0908441000a292c000802d144a00bc1238a6300e6296401e833513ee130c260891f02ca043e19282d514d503fe2b08a5113ee00b4512847508ce266c0b0815f02a6077c3ee40e7838200f60028a4b007204840168a2512ae00040178005149611cc23a8a5106ea00f416a8a4f01ce082c51d82f505ce2412073c9f7000200145258a5106ea11d4233899b02c2054c3f0403d800a292c5288375024211040398a59005a28944ab800113ee11d42338a6b007a112c29987df02c207b4090802f05720014525802d144a06bc16188690416278452f8a3b0c0e07fc0ed85d2800327dc0168a25005e000416a8a6b0056039c52c844b088225ea073c121000a292c2208073007100f65358a5102420014525802d144a06bc220847308ce054c4cd8a07058603fc4f0810f14b219bc01e83bd14be184452d860701ce1ee2087ca6b000a292c01c8005149600b451281af0242054c4cd82c313c2281c07f844108961eac0738a5b02a200bc15c83ed10d2330452f83ad0c0e096a015c62714d500064fb8a4f030200040f68a5106da048401782b9000a292c0168a25035e054c4cd82c30416085c4f08a3b14be0b9c0ff868f0d4a18241864001830207b40d889f7149e043c528836d005e0ae40158a3b05ce0c2c35086a30d161a5433682a5023e141c00081d0805706040f681b1149e27dc528802f05720014525802d144a082c106899b14be00ac08f86590d4e069a0c0c181038300b451281c1024106c6090802d144a06040d881c192ae18a453141b1805a28944fb84c109860c945278a51024211d4233833303620b9c51d820b041a266c0b08a5f02be054c0ef87d8836300b4512802f03da29441b682b9000a292c15086950d420c345f0860902a6297c434899a830313042618325149e2944239847514aa0bcc172831311f904860028a4b048a26ea035c37514a100be26084c30646111422382b5005e048452889bb149e00b4512847308ea0aec17a806b133600ec10581c0805f00bc09089ba82bf1104238846707920f2c1f5884082430014525802d144a0fec01cc24714c500be2228447056a293c0168a25005e266c01d81c1041628ec52882e7057600e44fb8173100d00be2228447056a293c017806b80be00b4512847508ce294402989f702c205cc0a987bc80a711042238886805f0aec5284005800a266c0168a250986130423a8467005e0e0c4fb80530f621e444dd82d502e6293c1928a5102c2054c0af87c080a700144cd802d144a00bc1c189f7005607b410482151476294452f804d0a9e014c52c83b50302197434581d105c60b9c5ff8a4e80a701340168a25070627dc01584410cde32b41d682b905aa06040908a4e805f00140168a25088211c4239846714d6014c0d881ed0412085451d8a5114be18442948607005e210433783cb07d20fac5318251137500be52f854f133601340168a2508e2119c52c83c9005e0ed42b486dd0dc21a2c32f81d100d60be417388eb05a6293a0d8c02d144a0114535899b08e2) (ReplayFast.packedGroup 6 0x106c4b582eb1171018627983a9023212342688815027a0d7417c836702b219d405e82110daa258465384a30aee2d1c20786f70c1a04c422983c280ab00a427983c100a20a442468055190a02cc27983a909a2256c29388b90422106c04d829301d9015627983a9052205342fa82f7190a02cc01483c100a2031408c807500fe13c402a83f712c213940c0405587820ea4108814500aa0c0c03081311561031603f88c480eb01fc1a188c480a322fc03f8217024100a627980510052113c07f802980fe01440d881910286310c0c482c90c720ac42fd80c5018e12ac03a85b90b0e00a20a1c07f060a014207fc07f017f0ce407f83430381014619c88c9032201fc148816b071601440a48187017e050a148c07f118a0cbc11dc9410c8224fa0a1c143047501fe148807f09e6047a148c29100fe0ce42798c4705f60cdc4a8429180fe0a3619c88c883470ce41a28333124901fe03f848302e32344148412189e6080a074c64b024101fe0b880e109e603a445f84d1075215d4108837d06660d1449f87690ece068c40a85af00fe108c20d896b12c222ec45c417189e603a4279867f0781016e106805a8117022c0b8422188220a6a044c0f5011107ce2f783aa83df1094172415183e605420afc9410c8a24f20a7c15f1122258444c896a81d303a40a78191068a1ed414688d6829f2464074c3a903de13c4243848302d611ac1a287b50fde026c0a786d30dae2f7433480e90166330c2408c871876173411040e9891a1344076818101d2103c4b0805f079b15dc1e6414f891a1da443f815f18d222444b0841b12d607d44ba8473029e315c44c85930b59121e0f7829d06f9120e1a2847b866624fa1a7c34f1315063e2fc818e88ef19044a0446b8bba15ca20acb45176a112c5db4145888212640a243618bbe0d821e9c5df09321b920bcc17912e90eee04683d284430884171433186621f6a1d1c41510590a6e1c784d305350db661b83da82fb0db432683ba81af05f435c80d685370e8c14d4047808e33b44b044038c7e25aa133c26712a10d1e1ff87ec85e70bcc44040ef816e05f40774193868e064a077c66501dd05f6201862f02f9118619c895087ff1fbc31f87f086a325d431f897685e7221431f888284cf0ce441b41938326230448341938326099a154c86f00c61dea133c35110b1063e15482f280cf063c2508cdc80cb019c03080650fc5019e3ce80670ee106163c087ca80ab20fc2ad805504ce06141ff426192a60ce441c41a984c206a21dfc3bf12ba25a4208896e82e300340b8445989da175a044c0891991115e2a0891a879f0ce41e7405b8a7e016c44e440592be2584325895c850715641418c3480b71554133805b0809016613385f500b2051222ac60d0751061664c818503d5021e004808688a3023468943bb87760ce44a743cb87962082227cc47023d110e24c84a30cdd106625a8c0e880f12d4666440580b224c21ffc613094602021c4c15307110ff629f8c0a87a701341e942038fda080c3f743e1917e1fa21eec8c511d90f4e5ec83d2879b1bdc1e643db97b21b3c31c43d984ca214a1e9c5950c710bee49a82fb12450f3e41b88210c9e20c21d5c5d518710de641a88370c7e20e218dc5530a7e15fa10fc31b0b920ada10dc21b043d047e1d58379023d0f2e327883686570cac23584648093010402483f887831edc3da86410f590ef6235846d0abe33d208ec11d05c50eee41088350c9a20da1d9c3b310710ee641a88db10610ede41c88310767190441b43b191aa233432588d6875710044a543a99312224c6a7898a83e31ed43d6864b0f6503ee2c382790f1e03ec30f801f0b3d013613c8d06806b14dc01a81f1009a0ecc22c8d54873b151412c439b813e209a1acc93b122e0d644694395904e166c41b4029800600a21c9c09b01421e8a03ec03700f9086e01b821a8717064462742f188520f441d582f087131fbc2cd87e4870f077468f887b0d2d0de6328837886f702b4270840486f319344bf437598ca300a1b9c7d3071e1f521b7c41511150dae16a8784846b135411a40fd84fe03f42034363995a1ac205cc8c310a202e443941ff8bc20e5a052c38907160292072c1ff01c9073632981cc86c31264305434b8bbe0d2a1abc31d1a4e0c8a1a5cc8706950d4e19b8940869f0d8446b434b8bbe118409485c318460e7430641cd8882073427086211241053e2f98c570c42053a0aec15d172d0cf62c5859e81cf137c073432b884e32ea0f3c14703cd0516241855d02890ca6307865b0c2503762f684e7089a04fc06e411f823e261a18fc4df084e3282186c4d518ea1b1411a41f98bfa07e204ec4150139008e2d980230b610c2e6338ce6860f16ac06d4305836230c217dc64f127d03be031841901dd0bae0698bda85cb22641d283950b55065e0cb837e85c70b8c417409d813a13641e7888b07c10b8e1a2897a81d71a1433380ea834317c41e981a082b3056434e839a85af01e41e642cb8a7e152430841b9804a049c0dc40a5881a008a051c0a3014903c636b866901e10b2617d8bd4857f10641dc42bb863e11ea15ac2b5049a094457b42b5963a092c5c84109980609da07fc10901fe203c19488e4821323844738337101502be28781088027002400980ae85570aac15a8233048e2dfa15acb83047e2dda155c243049a)) (q (ReplayFast.packedGroup 6 0x20b441287c7081e03bc3fc406f80320de441b8775104e168c0d280ad072a0d0431381871642177c171806f04322092037c379003220dc1a081870b4602b40d283950c4e2c8419a881b0e3203b411080d70f8e0664487812300de136c0938285044e007a06bc019034a20e41bc83950b4602b441b8775104e0d040c38b130c4e2c842ef85dd066a206c57681950ff2035c27c8137163620541d182fd0d9215dc3ff40d78d8e213420780d7105903be27280ee85931fbc0318960856325fc1a08186854b20c41a2897e85372c1c15282470b422c5a053c087014e0894046832285270cb41a0893e8523040464641858fb60cd43f9407f80fe0ccc324406580ca0612135c26b048a091c58c8b2108962b6a135c41504a209aa146c23f04a20c4c57e42838b2600920acc11702362534171412582b20492066c159019909f60ac845884af05641de40d182b20342127c15905e107360ac81cc8147056405140cb82b2032a0e7c159039d03960ac80e483cb05640f2423b82b2095a0ebc15903ad08d60ac845e829705640a540df82b2037a07cc15901f101b60ac806c844b0564329422382b216aa110c1590bad080e0ac8c7a83cf0564633418382b21712073c1590c4500960ac8524803f05640124019803e00640738381052e0d141a7401f88f20e0414b80190b76039c37182e30336065c1a2801f05320d140cd8581115207bc5ba401f99a625843f7897512d6046c1a6401987020a64371819b085e32e400f8c9b0031007e073801f068a262a00fc381033610bc3718297003e32e414c818301ce0b8c0cb81e70442080c050840284430d144c3420387fe0c2431f820281cf066c073842f19720de2073c381052e140c23c88390dc60b8c1ca8803104a209c41685a90441007e25d801f182a039a101c241110507be4c3856312c1079e1a288a883c3144c43041db859614d2059c3a90772332c19980b282c7119c23a816283ab07545c8823917590756126823f16f903260ac80c8838709341288af2838329dc64e89f8818f08ec06341b988d20b3a0dac20911ed069e0ac885b0b3e14842c3830a818f031c49c40b3816624d20d2c79f01360e6a054c0a9036d063e0d981af1a3d06260c381b3036a0c741a0832d0e6d03ae05b80eb0d75061e406834511e1060628584e882ff05642574085896a02120bdc159036634420bcc24b16f905ae3fe851d0ae207120acc1590ed1057e20e8bca82b30d1438d414f87da1baa092c1d5092a13741538c5d02861e0c16d8223024905363a283390e31052611f8b26828f051c56182511651051e126824b159d0146028824d04962bb2028cadf04a22d4a018c147005230cc00884f30752014419f8030828f20dc0a384f3068a0eda0a3c5fd199600a40a2c3351035016e16a805a82872ff413b41418a7e2fca09eccad04f90486270887a817f059c3388c6c8033160c25980be802f005c00c8306822b1fcc19887d081ff20dc014897e81e3177c61d860d0be60e7a076c5f30946232a074c36506d2237a06ecd230f65032630f8653064501fe0af807e818f11dc49a40bf886e03241278408814b18a455f407f928a24da030c5d911dd0166170805905bd016e169837508b5016616986d880a30a9c177889b10fe11042ef83d3014a016c16e402f8666037449f4029805200bc49f80ff042e03c2017c641005e0cdc10b8940805f192c03088ee805311ec0088641066e250461e80e880230cfc02c848300220d140178029017e2f642e385a702f100a6241801110fe031c6208c47068a00bc07082e3090a00a427980bf00a20ec440a8ccb06aa0e44253846d0bee103c211896b0d0605fc4c384050d3e0bb40f788dc80a313cc1d88815034e0d52008c0c7090601440088345005e0b8c27980ed102a15d41be821100fe262c09f848506d22584422817b1172108445d896a8023079c0084051868a031c01782e3090a014401484f311060ea429880b5102a129c1aa83650d0a2fdc207842308361a4c36889611172053c1d285a702820b5c1084051818e120c0f38050802321fc08a814700221e0c62e818f044606e205fc345017d03763208352818f13cc014802f01c206741bf402f867e00bc02cc483006323146238054805f00bc27981f1005e120c171819709e600a4268805900a230cc68788150406237409f811b05fa1be418686270a6600c44c340599102192c441402f8906311c27983c1032e120c1718c4700b20d1401788151316311c242813f06d205ec207844d0d0619d43408bdd087e037427987f50236020c11a815504220e341d7805f0dce2582052cc4717e2075462e81e10506342c0e18225014a175a02cc4830052311c063402f854e33cc5f885f51136118c0178d0f00b2184a07fc32f00a903c619788c481db00a4063c8850c82220a05fc88300530ce405f8029080102fe05f8c47018902fe05f80290672248a01bc03702c10316014828c817f0cdc0148460817b06d464940b3927a192c49f407f89a2108c078848a80eb0adc256405189e60ea2014c029031a0dfa014c0b309e600a402881a500fe01d2059c33900a2232203ac2c9017d014619f807f00a2085c02a4061865e24f202ac1db11e10146062807500a21234014807f09a213cc1e080551316018440a8531027a0d7417c8675017a1b544b08ca711e6) (ReplayFast.packedGroup 6 0x2742019c077006604cc09d800104662a0203bc1330097000c238846703fa0f2408080ac806704cc09d8003075a05d44fc8a7702ca00cc35a866101ba02b44ab80e1006a07b403b80f5133e012c4f24175826604ec0aac233000104ee00183e2826700b400185a280f327440b989fc80a718ac4eb402d80a60354016825113ad014e22082e2805b035412889af0896272a00fc01f038e1114220847308ce00b4029803b80f2061a00fc46708e20f2429f80530076007c001844508821adc03985770002179c2d0826b05c501e603c89ff058a2a3a03cc2c705a227ea01dc47108ce0f7c44f83c8803f000c2388467103a33c429f83c900ee02b2001c1af0882111c2388467000600ec02083fb04f62074678853f079201c41ef8079003e04cc046800105c6035411b81c08077000c25f84710962119c1fc8d0900760f2444f8154800700d421884bf08e212c4233800302760fe40ba83c9073a05520bac1af09821104239847510d2072c0aa82151a1a0b8c31a8001047a304c4d7883d076e308c08d83e082ab01cc01e413b806a10cc1f6813b122208540aa413b806a0fb4001843108660eb42388467079204ec0aac45101b904ee15c847308ce210c309813b047e00040a8c3bb075104ee54c8aa300d627f4313825a800700d4219847108ce04ec0a883ed01ba07f41e4815b0005054609d800105a60e0c25f84710962119c1fc80730a8a0e7405d83c88277111c0228441025e00d421984bf08e212c4233845107f204fc01c80790ade0f22095c9d71396270c4de89b7139a26ac299860702a101ce11e8233137900d62388467078a21a41e14003888202b41eb8035008211440018ceb000201cc2a289d9142208cc50581fd073a06d450c89950352281201aca01025605540008243006a282a095c175000711440018a1a806b02b41f6844100e60f5c26184c1097e12c44cb808d04f2094c13a8c8d132a233c5088a01143e00d450240c788ce12c418784fd08e6031c2c68c2b0c1e02ca063c4730982310c2618001064608e45168315018d03c607780db01e2182405c812b047a070a078c0f1047a04ea0e1c24b164d027e04f8393105505de057824b02ee18143048b928373213c48a41a38c0a2eba094c129093501860d1886b193e0b841e3806083470ae41408c1b04d905e60778179040208e409d417982f208f40788207155105e609d8207156d05d650d824d140105be42d858701620f4408740d981b209943be4167957a08fc55c411382260ada0acca8b03ee291206bc47508e2111c06b41498d5a09340a4415782ae08fc1268b7a82af2eac11c8b8e810b10f4042414982921ab20aac2391401050e07583450ad904fe2a28534827b04f45818251175904f611f823d1639049e0cd80ac81df03bc11e812682772de41258afe813f0e4c04f8778826f13ac22084dd012504ae56382391585049e11c8af6824b1ff40d8412387b60db4621806308e6067a057c0af163e181458840af8c06159204ec601023202bc04e853f02d504660848251047a172a088c92b12160d6c438410d856a18240e18b1304962e2a084c10915fe08fc5894109821208fc3048b1c8213182458140f195fe08e45794093812a1b3c049822881df05e458140ed85720442075c1ef1151038e0a1813c816f06cc05b408980820222010c021031102f605e8188817702f410240b981721e9c3bd80bb0f0d03760008233047e29e206cc0e107b2099443a40d780ba007a062c0c516f209345d240c5847208fc5c540a58c4e0292061caaf1556112c55640bf931e264426540b78aa60a0a04ec53f113e33c414740478346011a031c5930459017e2a28c14808f011c40b83351045011e19d8327103d00be01780630766011a017c063008e03141a2888300c60cfc0c38345008e0044017898b06960272017c3451316018c02384f30752018c02384f302ce00c440a8bd30d0619d4340867906d204fc19f8187068a00442ef802f18761fbc3b381b90c1a07cc2f9848d04aa103c02c8117025633f40ab81550132026c05082fd00be0f044b58211079a0a640e68961021a105c06188b880b312642ef805905be0b842bb805a813b19144c3406384c2018c037c821068a099a031c64304cd011e152801980de00640318047016e035c0d2833f068a061c4c580bf013a0364179409d80de0d140318019034a011c05b80d7067e061c241898b017e261c4b580ad013a0d4406e82e30542038a06ec767092a137442682c902120aec1c3881503ae049414e40bf92d6136406c8883013a02fc4ba82e309ba03c42ef884d0de903660ca837e817f046c07180bf0b9a0da433e881481af006406c404781b20d240cc890f068a25ac023842b068a120c4ba82ad013a220a023c2e3033202b40d28345008d02de03783450fdd02761b7809d016e19941238c8880c7112406b834701ae16f403780dd013603b40b3813b00c60b8c08d80e3048205d430280ee80c716f424a8caf08ca103c08c895f12e6018c075411986a20afc4b140ef8cf611fc4af40ed80de035c26f82f3032a14042378bd50905037606b801901b9035e037801901ae03661a287b481af112403783450fde01bc2de816f19a606541a280d712c2220c06c897481af04640ac818680df006441c877506f2127c0378cd302de16f422486eb032a))) (q (q (ReplayFast.packedGroup 6 0x130426284c90c3606c40f380df053a2c0412c84fd0446005c0dd855908760dc404b83a702962104012836b034a007e00f81090171009605681b708ba046415787770172007e5658ac504be2b1a00ecccb0a02141425a86351202003e66885a3063100162a480e4800701b424f81af0366000c2de81a1036e0aac00281051951000e0d981af093e000c0c782ab029e0682001c49f00060532002c1b3035e003c00e81a10151000e0c48521036606bc00e851b0a2617c464881a7065209f40db82991989000622082e3003e009400081fd08ce11cc309805f0b46119c0a784c108e600d2000c025008e009c2588005004a007c22080030cde12fc2d183f5021600040ca8427005600b401c803c805b0e742a281af088a110423984670076085410486130bce06ec019802c807715140018445088211cc23385e310b60ca2015c54501b60a5465281c48003009c2588441000619bc25f801f000a130c2d183f5021600941ce891d0a8a06bc222844708e611d4233819d087a062c06680d301220a7400081bb042a00ac01c402786fe011c012c01f0a8a11140d780270b0e216c0124027803e009c0208d0d000a007c2a28441000619bc26184c1088a11cc2338001064a00e416a85e7113e184a01cc23d1396012c4d74027803e151426184c108e211cc0e282150412157c01c8322800b007c1ce8441088e0114002802708e62014169813f08ce0e0c10a8611008a130c26082bd020a02b45f3832500be011c22480358c6a01fa002c01f008a0e7401a805f000900d62208447004f058c097400588e6007c09f8209042a11c42338475097206bc1ce8045004e00cc01680050002201416982f50706184408b8003098212fc22084b10c6a168c067840f006a00ec14a804f01b6124c45e832b06b2044440c8abb076a0f52027c441088e0634097403b8986111c23a829f0196064a01ac47108e611d4233823d138d00b626184bf005900ce104821508e211cc01c8cd10abd009e40282d3098613046868324803f1104223801f0066009a016c09701ad009e00f8441000619bc01d82d5005a00d40d78041047e000434c808d009e0964013404f811a1a6402081af0a1a307414880d68077110401d853d003d012e22589d6806b007c22080030cde00d429e80d4806b11042238033808a0b4c09a401f80662a0c5458441000619bc54c84bf096200d41fc847308ea0554000869905ea2914173801f00f2204c408401f8d3229140298a8b05ce06b422080030cde2a641c28383003e14cc2e0804b06220a8c34d86570d1e1b6c0278585183a27ba029c4450aa2153c54f8a9b0a7e02da027ca45009e000c239846703a6074413781ed02b22a7c0ed831b1535012e1738cd101222a7c4f7855104de013c0e9868d0caa0a8c1898a92806700d4039803308e611d417a84bf09621104001866f006a0fe4025806700d60e0c17382510882000c33789cb00a624341c78908806700d403b8213006615241bb4077897e12c422080030cde00d41fc891d08e611d417a84c3098212fc258804b00ce01ac173807704a226bc0a980be80ef1104001866f0f7e1f541b980a1139501ae12889c280cf09444e0404b84a226da013c02701ad00d601a804b0002019c1c1823f08e6119c0fe861100960004541806b15460c5c313894280cf012c00081fd0882000c3378067123a08fc54c8a8b13fa2a0c54d89a9076a054c18b87d880cf210c16f83de809701040d78699011a0764048850d04b2035a01ac4c309820c82019c441000619bc016400380062ff40018441108211cc2de81f50165007e4eb82511545000e00f803305a60b642388467000601c41e4839d0096094400f803305b20b4c0018071006a019c039c1550d320002038c53f0175019e00f803315160b4c5418a4505ce11cc23a82f505b211c423383c90c2201ac54d821302b2223a025c01f0066000c01a82d308e611d44e089c302aa000434c82f5027226da001c0350066000c09f806713a2091c4de400388e6119c00f803305b2012c23883c9006a01cc00080450006111c0de8071041605ec095806701c200e2033c24504a229e2025c01f006a01cc000803305a60b640228003088a1104223847308ea21a429f80b7038a307c645812f04e6012c0cc80b280971304239811f00ce18d4039800109861304190819314e6091414d40358066011400181af08e2119c03b804b01ba02ac046803501ea040c06b83c9041a244203bc03308e2119c09f8077042a0e741e440778066000c238846700ee0f241e1815b020602ac1244077806604fc00f82d3000606bc26184c108e211cc23a846710d2322c0e5820d078a16840448001064a0a1c1198a6d14fa28fc36189e5062e09bc4574033800611c423380e7079200cc09d81fd0b460372019c077000600cc4de807304a200042d08a788067119c23880e7078a130c00f803308ea129416a80030982168c099832102ca1dcc19a809e82cb130c26084bf0962270c4d789d1071202fa0aac23f047a2742099c5a30216286c12889b081cf007c01982d500ee04cc1ce8a6d0a92000c0d784c308e211cc23a837710d2082c51f82f50d86335c53e855f0072039c0008073062e098c1618287115d04ce03b80330a92096453c80dd04a204ec4de40e199ae157a03bc2450006055409d85a1048e) (ReplayFast.packedGroup 6 0xc007846d0bee17ec2fe86bd0002168c0a785bd0dd611942bc83e9000a02c45ec878f001603c42a084df17fe0e0c35884ad03f5002e0008005001e11b42d184650bf602c45ec878f000616f42bc814f0d7a0e8405e80f10a8a0342002c00f0bf6000400185a30b7a15e426f844908da053c35e85fd0bee11cc277837d03c20a5407280810a8215140bb800501f62f640928638800b03bc0bc80eb068a2002000c6bd001e17f41d0800300020054295837d000a005c30f887f17b208ec13c8413064616b4005401780020054002800306fa003c2fd8295185a1af423e83a1002e06dc0868bfb012209e420687a5028d00160d78004802f0df414a86bd001e11b42fe85fb08e60e8427783bb015a021c04584df0dd611940f483e51aa2132c3198288802b000435e800f08da17f42fd847d08e612041d0800309de005400b8b9d015a021c045844909be16f437581eb00fa2f5c1f2818306fa152410e829c802f000c00785f70002005400d86bd08da17f42fd848107420a3c0db81af0a922ffc1c181e704b2058401084dd01c6085410486391602088c00b801f003a008c3b985bd0059008e580828d0c6d00763fd879511660d7c42f401b924e04dc010401580021af4007847d0742000c30f8bd906fe0df400a83bb012a048c03484dd190213e45f6836b0816043405c8146802b0df443f852b17b2187c00086bd001e11b42fe85f70742000c2778413064616b401584c7036e00cc1bd85e280031af400785fd0bee11cc2778001002a007430f8bd90a56006c0db85ad06ae3354170401b8c3e048c03184dd1902006c69982e105650076000800f0bfa17dc01140158002003c2fe85f7000614ac1be8295002a1ff407681b10c7233440ef80c4802b0df429580bd01ca000435e800f0bfa17dc1d080030c3e2f6413c83230b5a0d5c005c4c70065000605e86bd001e11b42fe85f708fa11cc00180150892137c2de802501ca0df4286854b0a7e0e5c14a808100022f640cf82791a26046400e40018102000c000800b013a0072012c01509be13bc0078473017a009c04983a10d7a11b423280db0b7a17f42fd800306fa083c14e8209004a060465a84c7011601241fc8b0102320724337805b003e1e541898d36804f187c091802a802b02f400785fb08fa005430f8bd906fe0df4013802b0b26307404a812309f234f2015c37d17b2187c35e800f0bfa17dc23e848108da0e841ab85ad09fa03f414e8209042606ec02e80c8804f00541be8bd9001e1af405685fb0742000c2e3827904fe083c08c8777027a1e945688625159d0056007846d0d7a02b405e85fd0bee11f400180270a560df407282950a1a152c29f82690016046400e83df037e01ec00a8d3100e900761e480650069002e1178cd10016006c00e821f0c71009e1be837f0332003c23686bd015a17f42fd85f708fa000c1b68039195e13f442084b50c72009c1078118804f02b405e83a100061ddc013829d042a06f41e1802a80731af414e837f09f2003c35e80ad06da2c040cc80bd0bfa17dc23983a1000613bc10a820902321ddc01280fd004e06f410182230b22044c00f4027830e16941b1811502620474096402581a218e40de81b080471ff4076818680431f242f1822b0a9206da007c6bd0006003c01280210a56310c1d0837d0c7612d426281b10066152429f854b037a009c05681190eee0a7467d827f0f4a008a013c5bd080e01f401a80650286009a01ac0a501d6059a019c0c5036e02b400681ff10d60b8466f854703aa0fcc304842701fa1e940a44027806a08fc0d180f68003000400184ef015a344c00684df056e023c00e81b080430084012c02506f9008600785410b460e5c2de84490a7215142a180030042347c5c08087001a0fb410d80608043003c2a285390a82168c1cb85bd09be112466583a10006009c0bb8021052a02040bc88a6804f168c277800d07ce031c045886b099609c40d840218b46137c007850d0a1618ec2dc842702dd003e007802103c206bc0d98b9d036d00860cb86e30041008e5678247047e2b240128ac6801f003c1be401d9a6612b2007c63b003a096400785bd09be1124012828b004e332c1d080030b4e050462184c50c3600cc011822306fe0264678819b002e344c01c8495195e0fac13b40398cde178c1718d3307e6103c01c80b90186061401d8b2302a62cc201dc1850c520aa43dc877f12f100e601a823f0ace18a406c4035806a2f143018bc2806b18243028bd08067000c00785bd003a009c31d8141063e137c224802519960e8426284c90c36079c20c84070092008c1bf8b010aae156421a80fd0cde32b427d8beb012e016c0a5801f005a1fec40a402d805a1dbc04d87c50f7e1eec3e181690f8100b640a830104a2057200ec025004e00740db40278b3e3054690401d801e16f42248c430c760dfc072861b03ce037c0cd8559053a01f410e400f804a168c00781b7024e0dfa007c025003a003a012cccb19a218ea00ec8f7053202b2007c01d092a332c001800f0c6a1e4c30d85e3036205ac10a820904ad003e001801d093a05042d180250232332c1d080270eee003c27d8c4301ca186c015c223002e1e6c05c8acc804f066c18c4025803a1254001825d03ce310a00ec5a319960e8400184ef003a066c0568c430c7603941b681b7096a)) (q (ReplayFast.packedGroup 5 0x400a800b036e0c8c2d685a30b0e02c42638429021d002e0038297083e2f94060810b0852168c02840078022001c0008015002e002c0db82c1075213bc66581710c3e0dfc43f85ad08da1204053819d19aa00da005c00b0002005c00a8007002200345ec837d04f201a4026814703e20ee41d88345016a220a006c0010045002e0008017002a23441d440078002003400b8011002a21fc2d183a90772332c5ec800b068a11b41188007024205dc00c400d8002005400f831d001e00040068031056100360068c010565008e00b83a8801f0dfc00080150022015c00b85a307de0fc400782e104e2150422081290cc60cf2007c001003e005c5ce8087007e003c00a401f8002005c0a8837c8023004400dc001002f0054623802e802300040088005002e00541d48bd9001209e41be4017863a0052008c451002a021c02081af001f03241d4400999020c7430f8122800b0054004800502e20ea2002c015003a0a9c40a80090772001400e801f06fa0b4c007823d04a205cc5a1869916820ba45a5400f800a005c008801d06fa003c004898705aa0c0417f80af042a2ff429787cc802f005400e82a706fa003c00482d5106624544c1801b05fe065c45287af042a026c0574005801e007400f837d0012001400b8015054e220c1d4881517b20d9413c83b0803f00542a28009035e002c1d4400f801200540d7801f0a8a002c007401f8c4e18a400a801d054e0b541be8bc516422f2411e8bb10d320b345cd400b8c3e002a007c3450c91002600a8c47003a0b54169860d190e0164007801f003a0b4c00a82a70a7e071400487f704220f8417183b700220d1408d891505fa2b6459f809b037231c41e0402185c6084414e83e1076e06440088345122a21f40748082803f007416a81e306f9007600a801d188e0edc19f83dc803b0ac41dc833f00a9006e48a87eb0602260a00ac01501fd00660088982802f2c3c1288bbe8003000400c40038036000c0d7801c8007244c622861b003e008c6238003054a0094014801b0b1e17c400e80170a920d84111802103ca10e41cc8837066a18a4496892902be24ca00fc01b188a244c00e81af003e1832012c027000625446238923004a0a92013c003079d009619b83ca804714ec06f4021835e131425a8049038a05fc0fa8d0f0886021200fc61b0b1e08d407c83fc803b000c62289130b1e311c00e81b70556085c0238c3d06fe04145ce800d039e21ac216819d05c207e42ac8220803b076466881dc8037115c0d340178526061a00ac3450289003e611886905c1002e5ec8c430b0e080a002c00504a208fc57f4005974a08f458940018742) (ReplayFast.packedGroup 3 0x800502fa000c0174001800201ba002c26700030dfc000801500160034002800706fa0a5c004831d0d32003c00e819717e2004400985df0041004e00083a880230004005800d000a00740388454801f343c003400d800e31c40068d070036000400a8bd9075100360178001002a002c02081af0192004c30f83230986001c2d6824f000200540038bd90302343c47b400b80020054003837d05320a5c017861f19962f6461981ab10fe11b4240847d0bf6002c1dd8101020e03cc191805d098e05b41128d350146010c05883c5077e055a005c007052e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17237 : (runProg 6 (evenMask 217) (s17237,get4 s17237 0) p17237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h30 h56 h64 h78 h92 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s17237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5085 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,(R Z6234 u16 16),Z1004,Z1004⟩,Z2018,Z3052⟩,⟨⟨Z192,(R (R Z5307 u56 56) u120 120),Z192,Z192⟩,⟨Z1186,Z6486,Z1186,Z1186⟩,(R u107 Z2240 107),Z3462⟩,⟨⟨Z391,Z5666,Z391,Z391⟩,⟨Z1423,(R Z6963 u95 95),Z1423,Z1423⟩,(R Z2484 u128 128),Z4016⟩,⟨⟨Z750,(R (R Z5865 u56 56) u120 120),Z750,Z750⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),Z7429,(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,(R Z2679 u120 120),Z4796⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5153 u56 56) u78 78) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R Z6284 u16 16),Z1042,Z1042⟩,Z2064,(R u109 Z3150 109)⟩,⟨⟨(R u22 Z267 22),Z5405,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1275,Z6692,Z1275,Z1275⟩,(R u107 Z2275 107),Z3581⟩,⟨⟨Z483,Z5710,Z483,Z483⟩,⟨(R (R Z1515 u94 94) u95 95),Z7032,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,(R u113 Z2517 113),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨(R Z827 u78 78),Z5984,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1782,Z7584,Z1782,Z1782⟩,(R (R Z2783 u86 86) u120 120),Z4880⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5203,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1105 22),Z6356,(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u109 (R u107 Z2129 107) 109),(R u64 Z3267 64)⟩,⟨⟨Z330,Z5541,Z330,Z330⟩,⟨(R u30 Z1314 30),(R Z6885 u16 16),(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u109 Z2323 109),Z3684⟩,⟨⟨(R u107 Z542 107),(R (R Z5749 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 (R u22 Z1537 22) 30),Z7211,(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,(R u113 Z2553 113),Z4568⟩,⟨⟨(R Z930 u86 86),Z6058,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1882,(R Z7755 u92 92),Z1882,Z1882⟩,(R u49 Z2902 49),(R Z4910 u78 78)⟩⟩,⟨⟨⟨Z158,Z5257,Z158,Z158⟩,⟨Z1160,Z6432,Z1160,Z1160⟩,(R u43 Z2214 43),Z3359⟩,⟨⟨Z353,Z5598,Z353,Z353⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z6918 u16 16),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u109 Z2360 109),Z3799⟩,⟨⟨(R Z615 u92 92),(R (R (R Z5812 u56 56) u120 120) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1587,(R Z7326 u16 16),Z1587,Z1587⟩,Z2628,(R Z4704 u126 126)⟩,⟨⟨Z980,Z6118,Z980,Z980⟩,Z1967,Z2992,(R Z5019 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5116 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1016,(R Z6244 u16 16),Z1016,Z1016⟩,Z2043,(R u64 Z3070 64)⟩,⟨⟨(R u65 Z221 65),Z5329,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1200 u95 95),(R Z6552 u92 92),(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u43 Z2246 43),Z3496⟩,⟨⟨Z396,(R Z5678 u126 126),Z396,Z396⟩,⟨Z1433,Z6975,Z1433,Z1433⟩,(R u49 Z2505 49),Z4084⟩,⟨⟨(R Z775 u95 95),(R (R Z5870 u56 56) u120 120),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7448 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2712 113),(R Z4824 u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5169 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1089 u86 86),Z6304,(R Z1089 u86 86),(R Z1089 u86 86)⟩,Z2079,(R u64 (R u30 Z3173 30) 64)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5413 u56 56) u120 120) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1284,Z6716,Z1284,Z1284⟩,(R u45 Z2299 45),Z3587⟩,⟨⟨Z501,(R (R Z5721 u56 56) u120 120),Z501,Z501⟩,⟨(R u30 Z1522 30),Z7078,(R u30 Z1522 30),(R u30 Z1522 30)⟩,(R u49 Z2524 49),(R (R Z4408 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6014,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),(R Z7608 u95 95),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2807,(R Z4887 u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5223,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1111 22),Z6392,(R u22 Z1111 22),(R u22 Z1111 22)⟩,Z2155,(R u64 Z3274 64)⟩,⟨⟨Z336,(R Z5570 u126 126),Z336,Z336⟩,⟨Z1321,Z6889,Z1321,Z1321⟩,(R u109 Z2327 109),Z3715⟩,⟨⟨(R u107 Z551 107),Z5778,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1574,(R Z7255 u92 92),Z1574,Z1574⟩,(R u113 Z2557 113),(R Z4584 u126 126)⟩,⟨⟨(R Z934 u86 86),(R Z6072 u95 95),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1887,(R Z7813 u95 95),Z1887,Z1887⟩,(R u113 Z2937 113),Z4927⟩⟩,⟨⟨⟨Z164,Z5271,Z164,Z164⟩,⟨Z1164,Z6440,Z1164,Z1164⟩,(R u107 Z2227 107),Z3399⟩,⟨⟨(R Z374 u16 16),(R (R Z5621 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1365,(R Z6925 u16 16),Z1365,Z1365⟩,(R u45 (R u43 Z2395 43) 45),Z3842⟩,⟨⟨(R u45 Z634 45),(R (R Z5828 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1591,(R Z7339 u16 16),Z1591,Z1591⟩,Z2652,(R (R (R Z4716 u56 56) u120 120) u126 126)⟩,⟨⟨Z986,(R Z6132 u92 92),Z986,Z986⟩,Z1981,(R Z2997 u126 126),(R (R Z5047 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5129 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1022,(R Z6266 u16 16),Z1022,Z1022⟩,Z2050,(R Z3102 u92 92)⟩,⟨⟨(R u65 Z232 65),Z5362,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1207,(R Z6612 u95 95),Z1207,Z1207⟩,(R u43 Z2251 43),Z3506⟩,⟨⟨(R u65 Z440 65),Z5692,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1466,(R Z6996 u92 92),Z1466,Z1466⟩,(R u113 Z2509 113),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨Z811,Z5956,Z811,Z811⟩,⟨Z1754,Z7479,Z1754,Z1754⟩,(R u113 Z2719 113),Z4851⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1094,Z6328,Z1094,Z1094⟩,Z2086,Z3237⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z5522,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1302,(R Z6754 u92 92),Z1302,Z1302⟩,(R u109 Z2314 109),Z3637⟩,⟨⟨(R Z508 u78 78),Z5737,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1526 30),(R Z7133 u92 92),(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u49 Z2528 49),Z4516⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6038 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1849,Z7628,Z1849,Z1849⟩,Z2831,Z4897⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5232,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 (R u22 Z1115 22) 30),(R Z6410 u92 92),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,Z2178,(R u64 Z3283 64)⟩,⟨⟨Z344,(R Z5579 u126 126),Z344,Z344⟩,⟨(R u30 Z1326 30),Z6899,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u45 Z2333 45),Z3758⟩,⟨⟨Z565,(R (R (R Z5784 u56 56) u120 120) u126 126),Z565,Z565⟩,⟨Z1579,(R Z7294 u16 16),Z1579,Z1579⟩,(R u49 Z2588 49),(R (R Z4608 u56 56) u120 120)⟩,⟨⟨Z960,Z6086,Z960,Z960⟩,⟨(R u109 Z1918 109),Z7844,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2968,Z4988⟩⟩,⟨⟨⟨Z177,Z5284,Z177,Z177⟩,⟨Z1168,(R Z6456 u92 92),Z1168,Z1168⟩,(R u107 Z2232 107),Z3432⟩,⟨⟨(R Z379 u16 16),(R (R (R Z5648 u56 56) u120 120) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1408 u92 92) u95 95),Z6934,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,(R u109 (R u107 Z2421 107) 109),Z3849⟩,⟨⟨(R Z665 u78 78),Z5846,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u64 (R u30 Z1629 30) 64),(R Z7379 u16 16),(R u64 (R u30 Z1629 30) 64),(R u64 (R u30 Z1629 30) 64)⟩,Z2668,Z4748⟩,⟨⟨Z992,Z6156,Z992,Z992⟩,Z1989,(R u107 Z3031 107),(R (R Z5053 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5140 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1036 u92 92),(R Z6274 u16 16),(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z2056,(R u45 Z3108 45)⟩,⟨⟨Z247,Z5398,Z247,Z247⟩,⟨Z1244,Z6638,Z1244,Z1244⟩,(R u107 Z2271 107),Z3559⟩,⟨⟨Z471,(R (R (R Z5703 u56 56) u120 120) u126 126),Z471,Z471⟩,⟨Z1477,Z7018,Z1477,Z1477⟩,(R u113 Z2513 113),(R (R (R Z4174 u56 56) u78 78) u120 120)⟩,⟨⟨Z822,Z5976,Z822,Z822⟩,⟨Z1778,(R Z7543 u95 95),Z1778,Z1778⟩,Z2734,Z4867⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),Z6340,(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,(R Z2096 u120 120),(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z310,Z5532,Z310,Z310⟩,⟨Z1307,Z6813,Z1307,Z1307⟩,(R u109 Z2318 109),Z3671⟩,⟨⟨Z512,(R Z5745 u126 126),Z512,Z512⟩,⟨(R u30 (R u22 Z1533 22) 30),(R Z7186 u16 16),(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,(R u113 Z2549 113),(R Z4548 u126 126)⟩,⟨⟨Z907,Z6048,Z907,Z907⟩,⟨Z1862,(R Z7693 u92 92),Z1862,Z1862⟩,(R Z2836 u120 120),(R Z4901 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5248,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1156,Z6422,Z1156,Z1156⟩,Z2204,Z3326⟩,⟨⟨Z349,(R (R Z5583 u56 56) u120 120),Z349,Z349⟩,⟨Z1353,(R Z6907 u92 92),Z1353,Z1353⟩,(R u45 Z2338 45),Z3765⟩,⟨⟨(R Z590 u16 16),(R (R Z5792 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1583,(R Z7320 u16 16),Z1583,Z1583⟩,(R u113 Z2614 113),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨Z969,(R Z6106 u16 16),Z969,Z969⟩,Z1955,Z2982,Z5003⟩⟩,⟨⟨⟨Z187,Z5300,Z187,Z187⟩,⟨Z1178,Z6478,Z1178,Z1178⟩,(R u107 Z2236 107),Z3452⟩,⟨⟨Z386,(R (R Z5659 u56 56) u120 120),Z386,Z386⟩,⟨Z1416,Z6942,Z1416,Z1416⟩,Z2476,Z3875⟩,⟨⟨(R Z746 u16 16),(R Z5850 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1643 64),(R Z7413 u92 92),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R Z2675 u120 120),(R (R Z4766 u78 78) u126 126)⟩,⟨⟨Z999,Z6186,Z999,Z999⟩,Z1994,(R u107 Z3041 107),(R (R (R Z5069 u56 56) u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5111 u56 56) u78 78) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1005,(R Z6236 u16 16),Z1005,Z1005⟩,Z2020,(R u64 Z3063 64)⟩,⟨⟨Z193,(R (R (R Z5308 u56 56) u120 120) u126 126),Z193,Z193⟩,⟨Z1187,Z6518,Z1187,Z1187⟩,(R u107 Z2241 107),Z3463⟩,⟨⟨Z392,(R (R Z5668 u56 56) u120 120),Z392,Z392⟩,⟨Z1427,Z6966,Z1427,Z1427⟩,(R Z2485 u128 128),Z4020⟩,⟨⟨Z772,(R Z5866 u126 126),Z772,Z772⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z7430,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,(R Z2680 u120 120),Z4798⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5155 u78 78) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z6288 u16 16),Z1082,Z1082⟩,Z2067,(R u109 Z3151 109)⟩,⟨⟨Z277,(R (R Z5408 u56 56) u120 120),Z277,Z277⟩,⟨Z1276,Z6694,Z1276,Z1276⟩,(R u107 Z2276 107),Z3582⟩,⟨⟨Z488,(R (R Z5713 u56 56) u120 120),Z488,Z488⟩,⟨(R (R Z1516 u94 94) u95 95),Z7049,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R u113 Z2518 113),Z4296⟩,⟨⟨Z828,(R Z5992 u92 92),Z828,Z828⟩,⟨(R u43 Z1789 43),(R Z7592 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R (R Z2784 u86 86) u120 120) u126 126),(R Z4881 u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5204 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 (R u22 Z1106 22) 30),(R Z6372 u95 95),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,(R u109 (R u107 Z2139 107) 109),(R u64 Z3268 64)⟩,⟨⟨Z333,Z5550,Z333,Z333⟩,⟨(R u30 Z1318 30),Z6886,(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u109 Z2324 109),Z3707⟩,⟨⟨(R u107 Z545 107),(R Z5750 u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1538 30),Z7223,(R u30 Z1538 30),(R u30 Z1538 30)⟩,(R u113 Z2554 113),Z4572⟩,⟨⟨(R Z931 u86 86),(R Z6062 u92 92),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1884,(R Z7759 u92 92),Z1884,Z1884⟩,(R u113 Z2928 113),(R Z4912 u78 78)⟩⟩,⟨⟨⟨Z159,Z5258,Z159,Z159⟩,⟨Z1161,Z6434,Z1161,Z1161⟩,(R u43 Z2223 43),Z3384⟩,⟨⟨Z354,(R (R Z5604 u56 56) u120 120),Z354,Z354⟩,⟨Z1360,(R Z6919 u16 16),Z1360,Z1360⟩,(R u45 (R u43 Z2383 43) 45),Z3800⟩,⟨⟨(R Z616 u92 92),(R (R Z5813 u56 56) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1588,(R Z7327 u16 16),Z1588,Z1588⟩,Z2648,Z4708⟩,⟨⟨Z983,Z6120,Z983,Z983⟩,Z1969,(R Z2993 u126 126),Z5026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5117 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R Z6246 u16 16),Z1018,Z1018⟩,Z2044,(R Z3099 u128 128)⟩,⟨⟨(R u65 Z225 65),Z5339,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1201,(R Z6554 u92 92),Z1201,Z1201⟩,(R u43 Z2247 43),Z3498⟩,⟨⟨Z399,Z5679,Z399,Z399⟩,⟨Z1434,Z6978,Z1434,Z1434⟩,(R u113 Z2506 113),Z4088⟩,⟨⟨(R Z776 u95 95),(R (R (R Z5871 u56 56) u120 120) u126 126),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7449 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2713 113),Z4825⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5170 u78 78) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1090 u86 86),(R Z6312 u92 92),(R Z1090 u86 86),(R Z1090 u86 86)⟩,Z2080,(R u30 Z3176 30)⟩,⟨⟨(R Z296 u86 86),(R (R Z5414 u56 56) u120 120),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1286,Z6731,Z1286,Z1286⟩,(R u45 Z2306 45),Z3613⟩,⟨⟨Z505,Z5724,Z505,Z505⟩,⟨(R u30 Z1523 30),(R Z7097 u92 92),(R u30 Z1523 30),(R u30 Z1523 30)⟩,(R u49 Z2525 49),Z4476⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6030,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1828 107),Z7619,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2827,(R (R Z4890 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5224,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 (R u22 Z1112 22) 30),Z6402,(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,Z2175,(R u64 Z3276 64)⟩,⟨⟨Z340,Z5571,Z340,Z340⟩,⟨Z1322,Z6890,Z1322,Z1322⟩,(R u109 Z2328 109),Z3716⟩,⟨⟨(R u107 Z554 107),(R (R Z5779 u56 56) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1575,(R Z7268 u95 95),Z1575,Z1575⟩,(R u113 Z2558 113),Z4588⟩,⟨⟨Z936,Z6074,Z936,Z936⟩,⟨Z1888,Z7819,Z1888,Z1888⟩,Z2942,Z4949⟩⟩,⟨⟨⟨Z165,(R (R Z5273 u56 56) u120 120),Z165,Z165⟩,⟨Z1165,Z6442,Z1165,Z1165⟩,(R u107 Z2228 107),Z3412⟩,⟨⟨(R Z375 u16 16),Z5622,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1371,(R Z6927 u16 16),Z1371,Z1371⟩,(R u109 (R u107 Z2409 107) 109),Z3843⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5833 u56 56) u120 120) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1592,(R Z7349 u16 16),Z1592,Z1592⟩,Z2662,(R (R Z4720 u56 56) u120 120)⟩,⟨⟨Z988,(R Z6140 u95 95),Z988,Z988⟩,Z1982,(R u43 Z3009 43),(R Z5049 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5130 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,(R Z6268 u16 16),Z1027,Z1027⟩,Z2051,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u65 Z237 65),(R (R Z5378 u56 56) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1213 22),(R Z6614 u95 95),(R u22 Z1213 22),(R u22 Z1213 22)⟩,(R u43 Z2252 43),Z3540⟩,⟨⟨(R u65 Z449 65),(R (R Z5698 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1467 30),(R Z6997 u92 92),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u113 Z2510 113),(R Z4116 u126 126)⟩,⟨⟨Z812,Z5960,Z812,Z812⟩,⟨Z1755,Z7481,Z1755,Z1755⟩,(R u113 Z2720 113),(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5185 u78 78) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 (R u22 Z1097 22) 30),Z6332,(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,Z2088,Z3248⟩,⟨⟨Z300,Z5529,Z300,Z300⟩,⟨Z1304,(R Z6766 u16 16),Z1304,Z1304⟩,(R u109 Z2315 109),Z3639⟩,⟨⟨Z509,(R (R Z5739 u56 56) u120 120),Z509,Z509⟩,⟨(R u30 (R u22 Z1527 22) 30),(R Z7175 u16 16),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,(R u49 Z2530 49),Z4536⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6040 u16 16),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,(R Z7648 u92 92),Z1850,Z1850⟩,Z2833,(R (R Z4898 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5233 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,(R Z6412 u92 92),Z1148,Z1148⟩,Z2201,Z3317⟩,⟨⟨Z346,Z5580,Z346,Z346⟩,⟨Z1341,(R Z6901 u16 16),Z1341,Z1341⟩,(R u45 Z2334 45),Z3759⟩,⟨⟨Z579,(R (R Z5785 u56 56) u120 120),Z579,Z579⟩,⟨Z1580,(R Z7303 u16 16),Z1580,Z1580⟩,(R u113 Z2602 113),(R Z4616 u126 126)⟩,⟨⟨Z962,Z6088,Z962,Z962⟩,(R u109 Z1924 109),Z2972,Z4993⟩⟩,⟨⟨⟨Z179,Z5295,Z179,Z179⟩,⟨Z1173,(R Z6462 u95 95),Z1173,Z1173⟩,(R u107 Z2233 107),Z3433⟩,⟨⟨Z382,(R (R Z5649 u56 56) u120 120),Z382,Z382⟩,⟨(R (R Z1409 u92 92) u95 95),(R Z6936 u92 92),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,Z2435,Z3861⟩,⟨⟨(R u30 Z688 30),(R (R Z5847 u56 56) u120 120),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u64 Z1634 64),(R Z7388 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,Z2669,(R Z4757 u78 78)⟩,⟨⟨Z996,Z6160,Z996,Z996⟩,Z1990,(R u107 Z3033 107),(R Z5054 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1037 u92 92),(R Z6278 u16 16),(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z2058,(R u109 Z3143 109)⟩,⟨⟨(R u22 Z261 22),(R (R Z5399 u56 56) u120 120),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R Z1249 u86 86) u120 120),Z6674,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,(R u107 Z2272 107),Z3561⟩,⟨⟨Z472,(R (R Z5704 u56 56) u120 120),Z472,Z472⟩,⟨Z1510,Z7023,Z1510,Z1510⟩,(R u113 Z2514 113),(R (R (R Z4176 u56 56) u78 78) u120 120)⟩,⟨⟨Z823,Z5978,Z823,Z823⟩,⟨Z1779,Z7562,Z1779,Z1779⟩,(R u22 Z2754 22),(R (R Z4872 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5190 u78 78) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1101 22),Z6350,(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R Z2098 u120 120),(R (R Z3262 u95 95) u128 128)⟩,⟨⟨Z320,(R (R Z5538 u56 56) u120 120),Z320,Z320⟩,⟨(R u30 Z1308 30),(R Z6846 u92 92),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u109 Z2320 109),Z3675⟩,⟨⟨(R u43 Z519 43),Z5746,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 (R u22 Z1534 22) 30),(R Z7192 u92 92),(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,(R u113 Z2550 113),Z4552⟩,⟨⟨Z923,Z6050,Z923,Z923⟩,⟨Z1875,(R Z7695 u92 92),Z1875,Z1875⟩,(R Z2837 u120 120),(R Z4904 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5251,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1157,Z6426,Z1157,Z1157⟩,Z2205,Z3328⟩,⟨⟨Z350,(R Z5584 u126 126),Z350,Z350⟩,⟨(R (R Z1354 u92 92) u94 94),Z6913,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u45 Z2339 45),Z3774⟩,⟨⟨Z602,(R (R Z5798 u56 56) u120 120),Z602,Z602⟩,⟨Z1584,(R Z7321 u16 16),Z1584,Z1584⟩,(R u113 Z2616 113),(R (R Z4680 u56 56) u120 120)⟩,⟨⟨Z970,(R Z6108 u16 16),Z970,Z970⟩,Z1956,Z2986,Z5009⟩⟩,⟨⟨⟨Z188,(R (R Z5303 u56 56) u120 120),Z188,Z188⟩,⟨Z1180,Z6480,Z1180,Z1180⟩,(R u107 Z2237 107),Z3454⟩,⟨⟨Z387,Z5660,Z387,Z387⟩,⟨Z1420,Z6959,Z1420,Z1420⟩,Z2479,Z3881⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5858 u56 56) u120 120) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1672 u92 92) u94 94) u95 95),Z7417,(R (R (R Z1672 u92 92) u94 94) u95 95),(R (R (R Z1672 u92 92) u94 94) u95 95)⟩,(R Z2676 u120 120),Z4781⟩,⟨⟨Z1000,(R Z6194 u92 92),Z1000,Z1000⟩,Z2003,(R u107 Z3042 107),(R Z5070 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5114 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1006,(R Z6238 u16 16),Z1006,Z1006⟩,Z2021,(R u64 Z3065 64)⟩,⟨⟨(R u1 Z195 1),(R (R Z5309 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1190,(R (R Z6540 u92 92) u95 95),Z1190,Z1190⟩,(R u43 Z2243 43),Z3464⟩,⟨⟨Z393,(R Z5670 u126 126),Z393,Z393⟩,⟨Z1429,Z6967,Z1429,Z1429⟩,(R Z2486 u128 128),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨(R Z773 u95 95),(R Z5868 u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7434 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2681,(R (R Z4822 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1083,Z6298,Z1083,Z1083⟩,Z2076,(R u64 Z3169 64)⟩,⟨⟨Z286,(R Z5410 u126 126),Z286,Z286⟩,⟨Z1278,Z6696,Z1278,Z1278⟩,(R u107 Z2277 107),Z3585⟩,⟨⟨Z495,(R Z5715 u126 126),Z495,Z495⟩,⟨(R Z1517 u94 94),(R Z7066 u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2521 113),(R (R Z4300 u56 56) u120 120)⟩,⟨⟨(R Z829 u78 78),(R Z6000 u95 95),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1815 107),(R Z7593 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R Z4885 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5206 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 (R u22 Z1109 22) 30),Z6386,(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,(R u109 (R u107 Z2140 107) 109),(R u64 Z3270 64)⟩,⟨⟨Z334,(R (R Z5568 u56 56) u120 120),Z334,Z334⟩,⟨(R u30 Z1319 30),Z6887,(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u109 Z2325 109),Z3708⟩,⟨⟨(R u107 Z547 107),(R Z5752 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 (R u22 Z1539 22) 30),Z7234,(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,(R u113 Z2555 113),(R (R Z4574 u56 56) u120 120)⟩,⟨⟨(R Z932 u86 86),(R Z6064 u92 92),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1885,(R Z7764 u92 92),Z1885,Z1885⟩,(R u113 Z2930 113),(R Z4914 u78 78)⟩⟩,⟨⟨⟨Z160,(R (R Z5264 u56 56) u120 120),Z160,Z160⟩,⟨Z1162,Z6436,Z1162,Z1162⟩,(R u43 Z2225 43),Z3392⟩,⟨⟨Z357,(R Z5606 u126 126),Z357,Z357⟩,⟨Z1361,(R Z6920 u16 16),Z1361,Z1361⟩,(R u45 (R u43 Z2393 43) 45),Z3823⟩,⟨⟨(R Z617 u92 92),(R (R Z5819 u56 56) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1589,(R Z7328 u16 16),Z1589,Z1589⟩,(R Z2650 u56 56),(R (R Z4712 u56 56) u120 120)⟩,⟨⟨Z984,Z6122,Z984,Z984⟩,Z1973,(R Z2994 u126 126),(R (R Z5032 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R Z6248 u16 16),Z1019,Z1019⟩,Z2048,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u65 Z226 65),(R (R Z5348 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1204 22),(R Z6560 u92 92),(R u22 Z1204 22),(R u22 Z1204 22)⟩,(R u43 Z2249 43),Z3500⟩,⟨⟨Z402,(R Z5685 u126 126),Z402,Z402⟩,⟨Z1435,Z6980,Z1435,Z1435⟩,(R u113 Z2507 113),Z4092⟩,⟨⟨Z809,(R Z5872 u126 126),Z809,Z809⟩,⟨Z1731,(R Z7451 u92 92),Z1731,Z1731⟩,(R u113 Z2714 113),(R (R Z4845 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1091 u86 86),(R Z6318 u95 95),(R Z1091 u86 86),(R Z1091 u86 86)⟩,Z2082,Z3211⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z5416,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1287,Z6741,Z1287,Z1287⟩,(R u45 Z2310 45),Z3620⟩,⟨⟨(R Z506 u78 78),(R (R Z5728 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 (R u22 Z1524 22) 30),Z7102,(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,(R u49 Z2526 49),Z4496⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6032,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,Z7623,Z1837,Z1837⟩,Z2828,(R (R Z4894 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5225,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 (R u22 Z1113 22) 30),Z6404,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,Z2176,(R u64 Z3277 64)⟩,⟨⟨Z341,(R (R Z5577 u56 56) u120 120),Z341,Z341⟩,⟨(R u30 Z1324 30),Z6895,(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u45 Z2330 45),Z3719⟩,⟨⟨(R u107 Z557 107),(R Z5781 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1576,Z7276,Z1576,Z1576⟩,(R u49 Z2576 49),Z4592⟩,⟨⟨Z941,Z6082,Z941,Z941⟩,⟨Z1889,Z7821,Z1889,Z1889⟩,Z2946,(R Z4950 u126 126)⟩⟩,⟨⟨⟨Z173,Z5276,Z173,Z173⟩,⟨Z1166,Z6450,Z1166,Z1166⟩,(R u107 Z2229 107),Z3413⟩,⟨⟨(R Z377 u16 16),(R (R Z5643 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1385,(R Z6928 u16 16),Z1385,Z1385⟩,(R u109 (R u107 Z2419 107) 109),Z3847⟩,⟨⟨(R u109 Z663 109),Z5840,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1625,(R (R Z7358 u16 16) u92 92),Z1625,Z1625⟩,Z2663,(R Z4732 u126 126)⟩,⟨⟨Z989,Z6152,Z989,Z989⟩,Z1985,(R u43 Z3018 43),(R (R Z5051 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1028,(R Z6270 u16 16),Z1028,Z1028⟩,Z2053,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u65 Z239 65),Z5387,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1232,(R Z6616 u95 95),Z1232,Z1232⟩,(R u107 Z2269 107),Z3553⟩,⟨⟨Z455,(R Z5700 u126 126),Z455,Z455⟩,⟨(R u30 Z1468 30),(R Z6999 u92 92),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u113 Z2511 113),(R Z4148 u78 78)⟩,⟨⟨Z813,(R Z5966 u16 16),Z813,Z813⟩,⟨Z1769,Z7509,Z1769,Z1769⟩,(R u113 Z2725 113),Z4856⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1098 22),Z6334,(R u22 Z1098 22),(R u22 Z1098 22)⟩,Z2090,(R Z3258 u128 128)⟩,⟨⟨Z308,(R Z5530 u126 126),Z308,Z308⟩,⟨Z1305,(R Z6775 u16 16),Z1305,Z1305⟩,(R u109 Z2316 109),Z3641⟩,⟨⟨(R Z510 u78 78),(R (R Z5743 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 (R u22 Z1528 22) 30),(R Z7184 u16 16),(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,(R u49 Z2531 49),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6044,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1853,Z7669,Z1853,Z1853⟩,(R Z2834 u120 120),(R (R (R Z4899 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5234,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R Z6418 u95 95),Z1154,Z1154⟩,Z2202,Z3318⟩,⟨⟨Z347,(R (R Z5581 u56 56) u120 120),Z347,Z347⟩,⟨Z1342,Z6905,Z1342,Z1342⟩,(R u45 Z2336 45),Z3760⟩,⟨⟨(R Z587 u16 16),(R Z5786 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1581,(R Z7307 u16 16),Z1581,Z1581⟩,(R u113 Z2605 113),(R (R Z4636 u56 56) u120 120)⟩,⟨⟨Z967,Z6092,Z967,Z967⟩,(R u109 Z1931 109),Z2975,Z4994⟩⟩,⟨⟨⟨Z184,(R Z5296 u126 126),Z184,Z184⟩,⟨Z1175,(R Z6464 u95 95),Z1175,Z1175⟩,(R u107 Z2234 107),Z3434⟩,⟨⟨Z383,(R Z5650 u126 126),Z383,Z383⟩,⟨(R Z1410 u92 92),(R Z6938 u95 95),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R Z2457 u16 16),Z3866⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5848 u56 56) u120 120) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1636 30),(R Z7389 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,Z2670,(R (R (R Z4764 u56 56) u78 78) u120 120)⟩,⟨⟨Z997,(R Z6172 u16 16),Z997,Z997⟩,Z1991,(R u107 Z3035 107),(R Z5056 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5145 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1039 u92 92),(R Z6280 u16 16),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z2060,(R u109 Z3145 109)⟩,⟨⟨Z262,(R Z5401 u126 126),Z262,Z262⟩,⟨(R (R Z1250 u86 86) u120 120),Z6682,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,(R u107 Z2273 107),Z3572⟩,⟨⟨Z475,Z5706,Z475,Z475⟩,⟨(R (R Z1513 u94 94) u95 95),Z7027,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,(R u113 Z2515 113),(R (R Z4184 u78 78) u126 126)⟩,⟨⟨(R Z825 u78 78),Z5980,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1780,Z7573,Z1780,Z1780⟩,(R (R Z2781 u120 120) u126 126),Z4873⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5194,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),Z6352,(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,(R Z2100 u120 120),(R Z3263 u95 95)⟩,⟨⟨Z323,Z5539,Z323,Z323⟩,⟨Z1311,Z6874,Z1311,Z1311⟩,(R u109 Z2321 109),Z3680⟩,⟨⟨(R u43 Z522 43),(R (R Z5747 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1535 30),Z7200,(R u30 Z1535 30),(R u30 Z1535 30)⟩,(R u113 Z2551 113),Z4556⟩,⟨⟨Z924,Z6054,Z924,Z924⟩,⟨Z1876,(R Z7708 u95 95),Z1876,Z1876⟩,(R Z2838 u120 120),(R Z4908 u78 78)⟩⟩,⟨⟨⟨Z139,(R (R Z5254 u56 56) u120 120),Z139,Z139⟩,⟨Z1158,Z6428,Z1158,Z1158⟩,Z2206,Z3351⟩,⟨⟨Z351,Z5585,Z351,Z351⟩,⟨(R (R Z1355 u92 92) u94 94),Z6915,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u109 Z2356 109),Z3793⟩,⟨⟨(R Z612 u92 92),(R (R Z5807 u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1585,(R (R Z7322 u16 16) u92 92),Z1585,Z1585⟩,(R u113 Z2617 113),(R Z4688 u126 126)⟩,⟨⟨Z971,Z6112,Z971,Z971⟩,Z1962,Z2987,Z5012⟩⟩,⟨⟨⟨Z189,(R Z5305 u126 126),Z189,Z189⟩,⟨Z1181,Z6482,Z1181,Z1181⟩,(R u107 Z2238 107),Z3458⟩,⟨⟨Z389,(R Z5661 u126 126),Z389,Z389⟩,⟨Z1421,Z6960,Z1421,Z1421⟩,(R Z2482 u128 128),Z3884⟩,⟨⟨(R Z748 u16 16),(R (R Z5863 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),Z7418,(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128)⟩,(R Z2677 u120 120),(R Z4782 u126 126)⟩,⟨⟨Z1001,Z6218,Z1001,Z1001⟩,Z2006,(R u107 Z3044 107),(R Z5072 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5115 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,(R Z6242 u16 16),Z1009,Z1009⟩,Z2032,Z3067⟩,⟨⟨(R u1 Z200 1),Z5328,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1197,(R Z6550 u92 92),Z1197,Z1197⟩,(R u43 Z2244 43),Z3493⟩,⟨⟨Z395,Z5671,Z395,Z395⟩,⟨Z1432,(R Z6974 u95 95),Z1432,Z1432⟩,(R u49 Z2496 49),Z4076⟩,⟨⟨(R Z774 u95 95),(R (R (R Z5869 u56 56) u120 120) u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7442,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2708 113),Z4823⟩⟩,⟨⟨⟨Z35,(R (R (R Z5168 u56 56) u78 78) u120 120),Z35,Z35⟩,⟨Z1088,Z6300,Z1088,Z1088⟩,Z2077,(R u64 (R u30 Z3171 30) 64)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5412 u56 56) u120 120),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1281,(R Z6715 u16 16),Z1281,Z1281⟩,(R u107 Z2278 107),Z3586⟩,⟨⟨Z499,Z5716,Z499,Z499⟩,⟨(R u30 (R u22 Z1521 22) 30),Z7069,(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,(R u49 Z2523 49),Z4404⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6012,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),(R Z7595 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2787,Z4886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5207,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 (R u22 Z1110 22) 30),Z6388,(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,(R u109 (R u107 Z2141 107) 109),(R u64 Z3271 64)⟩,⟨⟨Z335,Z5569,Z335,Z335⟩,⟨(R u30 Z1320 30),Z6888,(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u109 Z2326 109),Z3712⟩,⟨⟨(R u107 Z548 107),Z5773,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1573,(R (R Z7249 u92 92) u95 95),Z1573,Z1573⟩,(R u113 Z2556 113),(R (R Z4576 u56 56) u120 120)⟩,⟨⟨Z933,(R Z6070 u95 95),Z933,Z933⟩,⟨Z1886,(R Z7800 u95 95),Z1886,Z1886⟩,(R u113 Z2934 113),(R (R (R Z4917 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z161,Z5267,Z161,Z161⟩,⟨Z1163,Z6438,Z1163,Z1163⟩,(R u107 Z2226 107),Z3395⟩,⟨⟨Z363,(R Z5615 u126 126),Z363,Z363⟩,⟨Z1362,(R (R Z6922 u16 16) u92 92),Z1362,Z1362⟩,(R u45 (R u43 Z2394 43) 45),Z3830⟩,⟨⟨(R u45 Z622 45),Z5825,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1590,(R Z7330 u16 16),Z1590,Z1590⟩,(R Z2651 u56 56),(R (R (R Z4714 u56 56) u120 120) u126 126)⟩,⟨⟨Z985,Z6124,Z985,Z985⟩,Z1979,Z2996,(R (R Z5043 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5125 u78 78) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1021,(R (R Z6264 u16 16) u95 95),Z1021,Z1021⟩,Z2049,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u65 Z227 65),Z5360,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1206,(R Z6562 u92 92),Z1206,Z1206⟩,(R u43 Z2250 43),Z3503⟩,⟨⟨(R u1 Z414 1),(R (R Z5689 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1439,(R (R Z6993 u92 92) u95 95),Z1439,Z1439⟩,(R u113 Z2508 113),Z4100⟩,⟨⟨Z810,Z5954,Z810,Z810⟩,⟨Z1742,Z7475,Z1742,Z1742⟩,(R u113 Z2718 113),Z4848⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1093 u86 86),(R Z6320 u95 95),(R Z1093 u86 86),(R Z1093 u86 86)⟩,Z2084,(R u64 Z3220 64)⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z5521,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1301,Z6746,Z1301,Z1301⟩,(R u109 Z2313 109),Z3633⟩,⟨⟨(R Z507 u78 78),(R (R Z5734 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1525 30),Z7103,(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u49 Z2527 49),(R (R Z4500 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6034,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1838,Z7625,Z1838,Z1838⟩,Z2830,(R Z4896 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5231 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1114 22),Z6406,(R u22 Z1114 22),(R u22 Z1114 22)⟩,Z2177,(R u64 Z3280 64)⟩,⟨⟨Z343,Z5578,Z343,Z343⟩,⟨(R u30 Z1325 30),Z6897,(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u45 Z2331 45),Z3756⟩,⟨⟨(R u107 Z558 107),(R (R Z5783 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1578,Z7285,Z1578,Z1578⟩,(R u49 Z2579 49),Z4600⟩,⟨⟨Z959,Z6084,Z959,Z959⟩,⟨(R u45 Z1892 45),Z7837,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2958,(R (R Z4987 u56 56) u120 120)⟩⟩,⟨⟨⟨Z176,Z5282,Z176,Z176⟩,⟨Z1167,(R Z6454 u92 92),Z1167,Z1167⟩,(R u107 Z2230 107),Z3418⟩,⟨⟨(R Z378 u16 16),(R (R Z5647 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1407 u92 92) u95 95),Z6933,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,(R u109 (R u107 Z2420 107) 109),Z3848⟩,⟨⟨(R u109 Z664 109),(R (R Z5843 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1626 30),(R (R Z7373 u16 16) u95 95),(R u30 Z1626 30),(R u30 Z1626 30)⟩,Z2664,(R (R Z4747 u56 56) u120 120)⟩,⟨⟨Z991,Z6154,Z991,Z991⟩,Z1988,(R u107 Z3028 107),(R (R (R Z5052 u56 56) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5138 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R Z6272 u16 16),Z1031,Z1031⟩,Z2054,Z3105⟩,⟨⟨Z244,(R Z5388 u126 126),Z244,Z244⟩,⟨Z1235,(R Z6620 u95 95),Z1235,Z1235⟩,(R u107 Z2270 107),Z3555⟩,⟨⟨Z459,Z5701,Z459,Z459⟩,⟨(R u30 Z1471 30),(R Z7012 u95 95),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u113 Z2512 113),(R Z4152 u78 78)⟩,⟨⟨Z820,Z5972,Z820,Z820⟩,⟨Z1774,(R Z7527 u92 92),Z1774,Z1774⟩,(R u113 Z2726 113),Z4858⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1099 22),Z6336,(R u22 Z1099 22),(R u22 Z1099 22)⟩,Z2093,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z309,Z5531,Z309,Z309⟩,⟨Z1306,Z6780,Z1306,Z1306⟩,(R u109 Z2317 109),Z3654⟩,⟨⟨(R Z511 u78 78),Z5744,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1529 30),(R Z7185 u16 16),(R u30 Z1529 30),(R u30 Z1529 30)⟩,(R u49 Z2532 49),(R Z4546 u126 126)⟩,⟨⟨Z883,Z6046,Z883,Z883⟩,⟨Z1856,Z7683,Z1856,Z1856⟩,(R Z2835 u120 120),(R (R Z4900 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5247,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,(R Z6420 u95 95),Z1155,Z1155⟩,Z2203,Z3324⟩,⟨⟨Z348,(R (R (R Z5582 u56 56) u120 120) u126 126),Z348,Z348⟩,⟨Z1343,Z6906,Z1343,Z1343⟩,(R u45 Z2337 45),Z3764⟩,⟨⟨(R Z588 u16 16),(R Z5788 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1582,(R Z7316 u16 16),Z1582,Z1582⟩,(R u113 Z2613 113),(R Z4644 u126 126)⟩,⟨⟨Z968,Z6094,Z968,Z968⟩,Z1943,Z2976,Z5002⟩⟩,⟨⟨⟨Z186,Z5297,Z186,Z186⟩,⟨Z1177,Z6466,Z1177,Z1177⟩,(R u107 Z2235 107),Z3451⟩,⟨⟨Z385,Z5653,Z385,Z385⟩,⟨(R (R Z1411 u92 92) u95 95),Z6941,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,Z2474,Z3868⟩,⟨⟨Z724,(R (R Z5849 u56 56) u120 120),Z724,Z724⟩,⟨(R u64 (R u30 Z1638 30) 64),Z7411,(R u64 (R u30 Z1638 30) 64),(R u64 (R u30 Z1638 30) 64)⟩,Z2674,(R Z4765 u78 78)⟩,⟨⟨Z998,Z6182,Z998,Z998⟩,Z1993,(R u107 Z3037 107),(R Z5063 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5146 u78 78) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1041 u92 92),(R Z6282 u16 16),(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z2062,(R u109 Z3147 109)⟩,⟨⟨(R u22 Z263 22),Z5402,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R (R Z1251 u86 86) u120 120),Z6690,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,(R u107 Z2274 107),Z3575⟩,⟨⟨Z480,Z5708,Z480,Z480⟩,⟨(R (R Z1514 u94 94) u95 95),Z7029,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,(R u113 Z2516 113),Z4216⟩,⟨⟨(R Z826 u78 78),Z5982,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1781,Z7574,Z1781,Z1781⟩,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z4879 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5196,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),Z6354,(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,(R u45 (R u43 Z2103 43) 45),(R u64 Z3265 64)⟩,⟨⟨Z328,(R Z5540 u126 126),Z328,Z328⟩,⟨(R u30 Z1312 30),Z6879,(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u109 Z2322 109),Z3683⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5748 u56 56) u120 120) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 (R u22 Z1536 22) 30),(R Z7205 u92 92),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,(R u113 Z2552 113),Z4560⟩,⟨⟨Z929,Z6056,Z929,Z929⟩,⟨Z1879,(R (R Z7744 u92 92) u95 95),Z1879,Z1879⟩,Z2839,(R Z4909 u78 78)⟩⟩,⟨⟨⟨Z141,Z5255,Z141,Z141⟩,⟨Z1159,Z6430,Z1159,Z1159⟩,(R u43 Z2212 43),Z3357⟩,⟨⟨Z352,(R Z5586 u126 126),Z352,Z352⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z6917 u16 16),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u109 Z2357 109),Z3794⟩,⟨⟨(R Z614 u92 92),(R (R Z5811 u56 56) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1586,(R Z7325 u16 16),Z1586,Z1586⟩,Z2626,(R (R Z4696 u56 56) u120 120)⟩,⟨⟨Z979,Z6116,Z979,Z979⟩,Z1964,Z2988,Z5015⟩⟩,⟨⟨⟨Z190,Z5306,Z190,Z190⟩,⟨Z1184,Z6484,Z1184,Z1184⟩,(R u107 Z2239 107),Z3460⟩,⟨⟨Z390,Z5662,Z390,Z390⟩,⟨Z1422,(R Z6961 u92 92),Z1422,Z1422⟩,Z2483,Z4012⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5864 u56 56) u120 120) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),Z7419,(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128)⟩,Z2678,(R (R Z4795 u56 56) u120 120)⟩,⟨⟨Z1003,Z6226,Z1003,Z1003⟩,Z2017,Z3047,(R (R (R Z5084 u56 56) u78 78) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17237 ok17237)
