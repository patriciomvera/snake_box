import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s31009 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 218455) (lf 9023442317793340) (lf 3589)) (node (lf 10766857) (lf 6415532250651664) (lf 10766857) (lf 10766857)) (node (lf 34544646841) (lf 13217257521196) (lf 34544646841) (lf 34544646841)) (node (lf 60657319) (lf 8388192490790920) (lf 60657319) (lf 60657319))) (node (node (lf 27015844485) (lf 13426107645976) (lf 27015844485) (lf 27015844485)) (node (lf 29130287) (lf 6415121007530008) (lf 29130287) (lf 29130287)) (node (lf 5984586550283113484) (lf 8458017653690422) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 34288279215) (lf 6626363338413070) (lf 34288279215) (lf 34288279215))) (node (node (lf 4463113) (lf 13217536180270) (lf 4463113) (lf 4463113)) (node (lf 30700053) (lf 17475181264920) (lf 30700053) (lf 30700053)) (node (lf 16520779501712) (lf 17482160601164) (lf 16520779501712) (lf 16520779501712)) (node (lf 17625267679416) (lf 6907841270010916) (lf 17625267679416) (lf 17625267679416))) (node (node (lf 112828) (lf 28505325652) (lf 112828) (lf 112828)) (node (lf 33604335786) (lf 16513910226974) (lf 33604335786) (lf 33604335786)) (node (lf 113245) (lf 16795918985266) (lf 113245) (lf 113245)) (node (lf 208141) (lf 8315766725174314) (lf 208141) (lf 208141)))) (node (node (node (lf 99987) (lf 203659) (lf 9023445002147920) (lf 99987)) (node (lf 5372023466279846922) (lf 8949356815739920) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 30789702341) (lf 14179322862636) (lf 30789702341) (lf 30789702341)) (node (lf 32299627) (lf 12254091692044) (lf 32299627) (lf 32299627))) (node (node (lf 53288587) (lf 13423424854046) (lf 53288587) (lf 53288587)) (node (lf 16380782793894) (lf 11840176281624) (lf 16380782793894) (lf 16380782793894)) (node (lf 6020685853485732878) (lf 13769690353728) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12956660217206864) (lf 9023573582732302) (lf 12956660217206864) (lf 12956660217206864))) (node (node (lf 39660179) (lf 14044993460278) (lf 39660179) (lf 39660179)) (node (lf 24878343847) (lf 7189452882466846) (lf 24878343847) (lf 24878343847)) (node (lf 8600134121530516) (lf 17486992439408) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6849983639568037948) (lf 8316178236731428) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 25443857) (lf 5921439209238544) (lf 25443857) (lf 25443857)) (node (lf 8740691487) (lf 8948672842192936) (lf 8740691487) (lf 8740691487)) (node (lf 114335) (lf 16795921606716) (lf 114335) (lf 114335)) (node (lf 200999) (lf 8386548860481586) (lf 200999) (lf 200999)))) (node (node (node (lf 51718789) (lf 221567) (lf 51718789) (lf 51718789)) (node (lf 6051088909) (lf 7262018771392528) (lf 6051088909) (lf 6051088909)) (node (lf 8106588688450694) (lf 7471617203530798) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 15195216429) (lf 12668289180684) (lf 15195216429) (lf 15195216429))) (node (node (lf 21378702987) (lf 16518888349726) (lf 21378702987) (lf 21378702987)) (node (lf 29645353) (lf 8456776676568088) (lf 29645353) (lf 29645353)) (node (lf 15187877453) (lf 8458843629594688) (lf 15187877453) (lf 15187877453)) (node (lf 8813030826419378) (lf 9018901463585812) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14433815) (lf 14594341644352) (lf 14433815) (lf 14433815)) (node (lf 14970409) (lf 7049402587835422) (lf 14970409) (lf 14970409)) (node (lf 114375) (lf 14522665423892) (lf 114375) (lf 114375)) (node (lf 9024755801373886) (lf 8601226628356132) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 11817509) (lf 6414432739015696) (lf 11817509) (lf 11817509)) (node (lf 34276212399) (lf 8950596987555880) (lf 34276212399) (lf 34276212399)) (node (lf 118435) (lf 7328538151626760) (lf 118435) (lf 118435)) (node (lf 219445) (lf 7331293373167672) (lf 219445) (lf 219445)))) (node (node (node (lf 6977933276680327) (lf 14594739316752) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31855040165) (lf 16512034332688) (lf 31855040165) (lf 31855040165)) (node (lf 7614145052117128) (lf 8458841213675566) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 122479) (lf 16243326221324) (lf 122479) (lf 122479))) (node (node (lf 6132957785691270) (lf 12530072972332) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 16654588003474) (lf 8950594840072216) (lf 16654588003474) (lf 16654588003474)) (node (lf 15192072721) (lf 8458844703336520) (lf 15192072721) (lf 15192072721)) (node (lf 64868023) (lf 8598063384919060) (lf 64868023) (lf 64868023))) (node (node (lf 20574972553) (lf 26894727240) (lf 20574972553) (lf 20574972553)) (node (lf 25952604825) (lf 7261745772531742) (lf 25952604825) (lf 25952604825)) (node (lf 111305) (lf 17620549042212) (lf 111305) (lf 111305)) (node (lf 67494593) (lf 8597928361883686) (lf 67494593) (lf 67494593))) (node (node (lf 24607806119) (lf 7470651104317456) (lf 24607806119) (lf 24607806119)) (node (lf 17071673) (lf 8456229605104684) (lf 17071673) (lf 17071673)) (node (lf 117413) (lf 8597237140579336) (lf 117413) (lf 117413)) (node (lf 216393) (lf 9023441780922424) (lf 216393) (lf 216393))))) (node (node (node (node (lf 71301) (lf 215393) (lf 8390123883911230) (lf 71301)) (node (lf 22726658697) (lf 11976541494288) (lf 22726658697) (lf 22726658697)) (node (lf 34410429628) (lf 7472853885685804) (lf 34410429628) (lf 34410429628)) (node (lf 118441) (lf 12938336279564) (lf 118441) (lf 118441))) (node (node (lf 27022144137) (lf 14182424550424) (lf 27022144137) (lf 27022144137)) (node (lf 5444222897720151054) (lf 7470652178059288) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 31867642573) (lf 8458429970553910) (lf 31867642573) (lf 31867642573)) (node (lf 8953355324464302) (lf 8386544028643342) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 21242381) (lf 14591925725230) (lf 21242381) (lf 21242381)) (node (lf 30689813) (lf 6063278089326622) (lf 30689813) (lf 30689813)) (node (lf 124627) (lf 16520352677966) (lf 124627) (lf 124627)) (node (lf 66975467) (lf 6486178557617188) (lf 66975467) (lf 66975467))) (node (node (lf 8138255) (lf 32255041632) (lf 8138255) (lf 8138255)) (node (lf 17070637) (lf 8953344424468510) (lf 17070637) (lf 17070637)) (node (lf 24422989) (lf 14525359225912) (lf 24422989) (lf 24422989)) (node (lf 213273) (lf 8316179042037802) (lf 213273) (lf 213273)))) (node (node (node (lf 5509637) (lf 211325) (lf 9023998516062316) (lf 5509637)) (node (lf 31587130027) (lf 7472300371771408) (lf 31587130027) (lf 31587130027)) (node (lf 8036632798268098) (lf 14591639726124) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 65919723) (lf 14315683858444) (lf 65919723) (lf 65919723))) (node (node (lf 9432437527680004) (lf 13424767036446) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 12343849) (lf 6767377047903256) (lf 12343849) (lf 12343849)) (node (lf 32132931215) (lf 7262025213843520) (lf 32132931215) (lf 32132931215)) (node (lf 67494639) (lf 6625951826855956) (lf 67494639) (lf 67494639))) (node (node (lf 76309) (lf 26220216374) (lf 76309) (lf 76309)) (node (lf 25684176535) (lf 8456090287101982) (lf 25684176535) (lf 25684176535)) (node (lf 61017) (lf 14527762571272) (lf 61017) (lf 61017)) (node (lf 6886012574028586078) (lf 7331290688813092) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 25461273) (lf 6765864145661968) (lf 25461273) (lf 25461273)) (node (lf 17062194735) (lf 6767928951204904) (lf 17062194735) (lf 17062194735)) (node (lf 52837) (lf 17620560576592) (lf 52837) (lf 52837)) (node (lf 197931) (lf 8386823738390578) (lf 197931) (lf 197931)))) (node (node (node (lf 3936775) (lf 13421542128656) (lf 3936775) (lf 3936775)) (node (lf 14641550861) (lf 14038133151760) (lf 14641550861) (lf 14641550861)) (node (lf 11546532115680324) (lf 7261198164197422) (lf 11546532115680324) (lf 11546532115680324)) (node (lf 6561611630827837484) (lf 12943973445644) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 23526186631) (lf 17480961031198) (lf 23526186631) (lf 23526186631)) (node (lf 17060369) (lf 7190826466705432) (lf 17060369) (lf 17060369)) (node (lf 15192072783) (lf 25802358848) (lf 15192072783) (lf 15192072783)) (node (lf 64342741) (lf 7330601346556948) (lf 64342741) (lf 64342741))) (node (node (lf 48050839) (lf 16518487007296) (lf 48050839) (lf 48050839)) (node (lf 7664849433) (lf 8456777481874462) (lf 7664849433) (lf 7664849433)) (node (lf 102039) (lf 15347303339044) (lf 102039) (lf 102039)) (node (lf 17347443297) (lf 6696735304340518) (lf 17347443297) (lf 17347443297))) (node (node (lf 11842341913732) (lf 7469963909544976) (lf 11842341913732) (lf 11842341913732)) (node (lf 66944695) (lf 16515252404264) (lf 66944695) (lf 66944695)) (node (lf 124611) (lf 6485212726839304) (lf 124611) (lf 124611)) (node (lf 214327) (lf 9020143246014520) (lf 214327) (lf 214327)))) (node (node (node (lf 9808650761) (lf 26210269200) (lf 9808650761) (lf 9808650761)) (node (lf 31724755626) (lf 6062590089247768) (lf 31724755626) (lf 31724755626)) (node (lf 61709003) (lf 17478134054958) (lf 61709003) (lf 61709003)) (node (lf 17074789935) (lf 17620136927244) (lf 17074789935) (lf 17074789935))) (node (node (lf 7259959083474566) (lf 14591657289772) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 30700083) (lf 8458288505067544) (lf 30700083) (lf 30700083)) (node (lf 32401366729) (lf 17481623730248) (lf 32401366729) (lf 32401366729)) (node (lf 67497657) (lf 9023436949084180) (lf 67497657) (lf 67497657))) (node (node (lf 29165431433) (lf 14595952257100) (lf 29165431433) (lf 29165431433)) (node (lf 13219017609368) (lf 13765134290974) (lf 13219017609368) (lf 13219017609368)) (node (lf 63059) (lf 14523744937002) (lf 63059) (lf 63059)) (node (lf 203659) (lf 8386959566732326) (lf 203659) (lf 203659))) (node (node (lf 8104935923207842) (lf 8948394743058448) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17070649) (lf 7190141956287532) (lf 17070649) (lf 17070649)) (node (lf 64342725) (lf 8316174478635016) (lf 64342725) (lf 64342725)) (node (lf 210255) (lf 8598068753628220) (lf 210255) (lf 210255))))) (node (node (node (node (lf 71303) (lf 207203) (lf 9023992342046782) (lf 71303)) (node (lf 24874666633) (lf 6767925729979408) (lf 24874666633) (lf 24874666633)) (node (lf 101059) (lf 8950597524426796) (lf 101059) (lf 101059)) (node (lf 117417) (lf 11702186289164) (lf 117417) (lf 117417))) (node (node (lf 7048439726935172) (lf 16518886776856) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 25681548943) (lf 8948395816800280) (lf 25681548943) (lf 25681548943)) (node (lf 16245767640260) (lf 24460181558) (lf 16245767640260) (lf 16245767640260)) (node (lf 15195757137) (lf 8316450161850382) (lf 15195757137) (lf 15195757137))) (node (node (lf 41489) (lf 16518892544046) (lf 41489) (lf 41489)) (node (lf 7664854567) (lf 11566103679006) (lf 7664854567) (lf 7664854567)) (node (lf 6128983214411523140) (lf 28486713428) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17346914925) (lf 7330603494040612) (lf 17346914925) (lf 17346914925))) (node (node (lf 29838093454) (lf 34134096992) (lf 29838093454) (lf 29838093454)) (node (lf 50690733) (lf 6767241756432424) (lf 50690733) (lf 50690733)) (node (lf 113365) (lf 16795920558136) (lf 113365) (lf 113365)) (node (lf 210207) (lf 8386822664648746) (lf 210207) (lf 210207)))) (node (node (node (lf 9705989) (lf 217469) (lf 9705989) (lf 9705989)) (node (lf 61693611) (lf 8950044010512400) (lf 61693611) (lf 61693611)) (node (lf 8036632797480068) (lf 16515789275180) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62772939) (lf 12941557517324) (lf 62772939) (lf 62772939))) (node (node (lf 9434640309819908) (lf 14044987168798) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 17063465) (lf 8456226920750104) (lf 17063465) (lf 17063465)) (node (lf 8389164252632262) (lf 14044575602752) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34557254353) (lf 8596276678510612) (lf 34557254353) (lf 34557254353))) (node (node (lf 40184453) (lf 17479217511478) (lf 40184453) (lf 40184453)) (node (lf 6697699689188502) (lf 6767377853209630) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 6165082517612825622) (lf 28364526604) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 6885977045520137278) (lf 6909215659555876) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 20003) (lf 7469551592681488) (lf 20003) (lf 20003)) (node (lf 50691767) (lf 7472303592996904) (lf 50691767) (lf 50691767)) (node (lf 118501) (lf 12662652016648) (lf 118501) (lf 118501)) (node (lf 208171) (lf 9020279879662642) (lf 208171) (lf 208171)))) (node (node (node (lf 39654023) (lf 12528860032016) (lf 39654023) (lf 39654023)) (node (lf 16013837) (lf 14175572106256) (lf 16013837) (lf 16013837)) (node (lf 52792969) (lf 13217525956654) (lf 52792969) (lf 52792969)) (node (lf 32408717997) (lf 17616915689484) (lf 32408717997) (lf 32408717997))) (node (node (lf 27829019279) (lf 13426111840296) (lf 27829019279) (lf 27829019279)) (node (lf 10700453347086352) (lf 8457463871340568) (lf 10700453347086352) (lf 10700453347086352)) (node (lf 15187876425) (lf 17480549988416) (lf 15187876425) (lf 15187876425)) (node (lf 126707) (lf 6627326216400916) (lf 126707) (lf 126707))) (node (node (lf 48053911) (lf 17480559688768) (lf 48053911) (lf 48053911)) (node (lf 8739115545) (lf 7190827272011806) (lf 8739115545) (lf 8739115545)) (node (lf 25473621) (lf 14525085546532) (lf 25473621) (lf 25473621)) (node (lf 17347428929) (lf 7331016079339558) (lf 17347428929) (lf 17347428929))) (node (node (lf 15691169481860) (lf 8947707548285968) (lf 15691169481860) (lf 15691169481860)) (node (lf 25683648159) (lf 8953345766645800) (lf 25683648159) (lf 25683648159)) (node (lf 28625477) (lf 9018487536109576) (lf 28625477) (lf 28625477)) (node (lf 197951) (lf 9020280684969016) (lf 197951) (lf 197951)))) (node (node (node (lf 20573393543) (lf 13421544225816) (lf 20573393543) (lf 20573393543)) (node (lf 12342823) (lf 7047752515075096) (lf 12342823) (lf 12342823)) (node (lf 61707915) (lf 7050093003833398) (lf 61707915) (lf 61707915)) (node (lf 32409243343) (lf 17624968783884) (lf 32409243343) (lf 32409243343))) (node (node (lf 4464141) (lf 16515802652716) (lf 4464141) (lf 4464141)) (node (lf 13388309) (lf 8458425944022040) (lf 13388309) (lf 13388309)) (node (lf 28105347729) (lf 14595934693452) (lf 28105347729) (lf 28105347729)) (node (lf 67496633) (lf 6626091413294116) (lf 67496633) (lf 67496633))) (node (node (lf 14868143221908) (lf 16520106008652) (lf 14868143221908) (lf 14868143221908)) (node (lf 49637035) (lf 8458289310373918) (lf 49637035) (lf 49637035)) (node (lf 113363) (lf 14526160865322) (lf 113363) (lf 113363)) (node (lf 198921) (lf 8317827772620838) (lf 198921) (lf 198921))) (node (node (lf 86569) (lf 7048713514014736) (lf 86569) (lf 86569)) (node (lf 33849917) (lf 8456779360922668) (lf 33849917) (lf 33849917)) (node (lf 29150759) (lf 8316449356544008) (lf 29150759) (lf 29150759)) (node (lf 212309) (lf 8387374836385852) (lf 212309) (lf 212309))))) (node (node (node (node (lf 75403) (lf 205711) (lf 8601230923323460) (lf 75403)) (node (lf 12667110115464) (lf 7471613176998928) (lf 12667110115464) (lf 12667110115464)) (node (lf 11428729413) (lf 8458291189422124) (lf 11428729413) (lf 11428729413)) (node (lf 103081) (lf 16237689055244) (lf 103081) (lf 103081))) (node (node (lf 3938827) (lf 17480959458328) (lf 3938827) (lf 3938827)) (node (lf 32128196263) (lf 7048714587756568) (lf 32128196263) (lf 32128196263)) (node (lf 106063) (lf 17479207811126) (lf 106063) (lf 106063)) (node (lf 17343765073) (lf 8388193296097294) (lf 17343765073) (lf 17343765073))) (node (node (lf 27955371144) (lf 17480965225518) (lf 27955371144) (lf 27955371144)) (node (lf 5588619561984091174) (lf 6133921711937566) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 32941386389) (lf 17483234342996) (lf 32941386389) (lf 32941386389)) (node (lf 16807942717) (lf 6627328363884580) (lf 16807942717) (lf 16807942717))) (node (node (lf 8139281) (lf 17487010528368) (lf 8139281) (lf 8139281)) (node (lf 97855) (lf 7470929203451944) (lf 97855) (lf 97855)) (node (lf 65119) (lf 14527776202812) (lf 65119) (lf 65119)) (node (lf 199973) (lf 9023989657692202) (lf 199973) (lf 199973)))) (node (node (node (lf 39129733) (lf 213375) (lf 39129733) (lf 39129733)) (node (lf 16013867) (lf 13763247902736) (lf 16013867) (lf 16013867)) (node (lf 52792967) (lf 8953346303516716) (lf 52792967) (lf 52792967)) (node (lf 121453) (lf 13079533868044) (lf 121453) (lf 121453))) (node (node (lf 10615529999) (lf 21231584798) (lf 10615529999) (lf 10615529999)) (node (lf 29655599) (lf 7049401782529048) (lf 29655599) (lf 29655599)) (node (lf 8389164117101710) (lf 8458431312731200) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 65923827) (lf 6274520420209684) (lf 65923827) (lf 65923827))) (node (node (lf 14588969297028) (lf 14044585826368) (lf 14588969297028) (lf 14588969297028)) (node (lf 8668436978551958) (lf 11978420542494) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 111255) (lf 34418262028) (lf 111255) (lf 111255)) (node (lf 34290392767) (lf 8317002870458404) (lf 34290392767) (lf 34290392767))) (node (node (lf 85667) (lf 8947295231422480) (lf 85667) (lf 85667)) (node (lf 25954184879) (lf 8950047231737896) (lf 25954184879) (lf 25954184879)) (node (lf 117411) (lf 17610473216008) (lf 117411) (lf 117411)) (node (lf 201009) (lf 9023440975616050) (lf 201009) (lf 201009)))) (node (node (node (lf 43851399) (lf 13770105589776) (lf 43851399) (lf 43851399)) (node (lf 14645746213) (lf 8951418400057360) (lf 14645746213) (lf 14645746213)) (node (lf 29178038921) (lf 14042152343598) (lf 29178038921) (lf 29178038921)) (node (lf 8460567284127916) (lf 16243057784844) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 23529856647) (lf 26216560680) (lf 23529856647) (lf 23529856647)) (node (lf 10703754297888784) (lf 7261744967225368) (lf 10703754297888784) (lf 10703754297888784)) (node (lf 15187876369) (lf 8458294947518536) (lf 15187876369) (lf 15187876369)) (node (lf 66973427) (lf 9019863536267284) (lf 66973427) (lf 66973427))) (node (node (lf 6564361) (lf 14183106911304) (lf 6564361) (lf 6564361)) (node (lf 50688695) (lf 8457464676646942) (lf 50688695) (lf 50688695)) (node (lf 25473561) (lf 15352403632164) (lf 25473561) (lf 25473561)) (node (lf 17343758913) (lf 6697972254930982) (lf 17343758913) (lf 17343758913))) (node (node (lf 7394315783) (lf 6766963657297936) (lf 7394315783) (lf 7394315783)) (node (lf 8950050333482142) (lf 7048854711065644) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 26511909) (lf 9018624975064072) (lf 26511909) (lf 26511909)) (node (lf 209221) (lf 8388198933241912) (lf 209221) (lf 209221)))) (node (node (node (lf 27017941639) (lf 13423691717656) (lf 27017941639) (lf 27017941639)) (node (lf 16539175) (lf 8455127409114136) (lf 16539175) (lf 16539175)) (node (lf 10891856397) (lf 8457467897872438) (lf 10891856397) (lf 10891856397)) (node (lf 34288293583) (lf 8314938333350926) (lf 34288293583) (lf 34288293583))) (node (node (lf 10876100105) (lf 17477875334188) (lf 10876100105) (lf 10876100105)) (node (lf 16019989) (lf 14588962711576) (lf 16019989) (lf 16019989)) (node (lf 14390073069712) (lf 16520084242508) (lf 14390073069712) (lf 14390073069712)) (node (lf 131801) (lf 6274522567693348) (lf 131801) (lf 131801))) (node (node (lf 58030741) (lf 14596229081166) (lf 58030741) (lf 58030741)) (node (lf 65896107) (lf 14589760677918) (lf 65896107) (lf 65896107)) (node (lf 128735) (lf 16795916888106) (lf 128735) (lf 128735)) (node (lf 198925) (lf 9023439365003302) (lf 198925) (lf 198925))) (node (node (lf 14963239) (lf 11839102539792) (lf 14963239) (lf 14963239)) (node (lf 66113) (lf 7261197895761964) (lf 66113) (lf 66113)) (node (lf 118439) (lf 9020274242518024) (lf 118439) (lf 118439)) (node (lf 221525) (lf 8388199470112828) (lf 221525) (lf 221525)))))) (node (node (node (node (node (lf 5637) (lf 207763) (lf 9023579756747836) (lf 5637)) (node (lf 7661177353) (lf 6767375974161424) (lf 7661177353) (lf 7661177353)) (node (lf 25953925304) (lf 8950047768608812) (lf 25953925304) (lf 25953925304)) (node (lf 123623) (lf 8599298724896776) (lf 123623) (lf 123623))) (node (node (lf 22722978441) (lf 13770107686936) (lf 22722978441) (lf 22722978441)) (node (lf 29122063) (lf 6766964731039768) (lf 29122063) (lf 29122063)) (node (lf 31864494795) (lf 7473130105772086) (lf 31864494795) (lf 31864494795)) (node (lf 8953355324476622) (lf 8386131711779854) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 10876099081) (lf 13426113413166) (lf 10876099081) (lf 10876099081)) (node (lf 16009749) (lf 16513108074520) (lf 16009749) (lf 16009749)) (node (lf 43603) (lf 14596203128910) (lf 43603) (lf 43603)) (node (lf 128635) (lf 8315216164049956) (lf 128635) (lf 128635))) (node (node (lf 57768084) (lf 16521179750484) (lf 57768084) (lf 57768084)) (node (lf 33603806378) (lf 21238956062) (lf 33603806378) (lf 33603806378)) (node (lf 25475669) (lf 17620552712242) (lf 25475669) (lf 25475669)) (node (lf 197903) (lf 8597241703982122) (lf 197903) (lf 197903)))) (node (node (node (lf 6836920372497540) (lf 215971) (lf 9023582441102416) (lf 6836920372497540)) (node (lf 10492233063875594) (lf 7050087903559696) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 28641168005) (lf 8458428628376620) (lf 28641168005) (lf 28641168005)) (node (lf 28628523) (lf 12666410125324) (lf 28628523) (lf 28628523))) (node (node (lf 53302923) (lf 11979107884062) (lf 53302923) (lf 53302923)) (node (lf 16378768215182) (lf 8456089481795608) (lf 16378768215182) (lf 16378768215182)) (node (lf 6020685853485730830) (lf 8458018995867712) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 63299309) (lf 5992633124538388) (lf 63299309) (lf 63299309))) (node (node (lf 47000211) (lf 14180682603574) (lf 47000211) (lf 47000211)) (node (lf 24878343831) (lf 7259821627168798) (lf 24878343831) (lf 24878343831)) (node (lf 8599858840176788) (lf 15343537888264) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6849877879488034876) (lf 8597653215539236) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 25461279) (lf 6062176698642448) (lf 25461279) (lf 25461279)) (node (lf 17062723119) (lf 6767379195386920) (lf 17062723119) (lf 17062723119)) (node (lf 33866333) (lf 17620555333692) (lf 33866333) (lf 33866333)) (node (lf 202023) (lf 8597655094587442) (lf 202023) (lf 202023)))) (node (node (node (lf 51726981) (lf 11221713563664) (lf 51726981) (lf 51726981)) (node (lf 14641550885) (lf 7473125005498384) (lf 14641550885) (lf 14641550885)) (node (lf 102985) (lf 12530323844142) (lf 102985) (lf 102985)) (node (lf 16805841485) (lf 16241715602444) (lf 16805841485) (lf 16805841485))) (node (node (lf 23526186635) (lf 21918971934) (lf 23526186635) (lf 23526186635)) (node (lf 17062417) (lf 12527378394136) (lf 17062417) (lf 17062417)) (node (lf 10892384785) (lf 14594331420736) (lf 10892384785) (lf 10892384785)) (node (lf 125557) (lf 6486176410133524) (lf 125557) (lf 125557))) (node (node (lf 40185491) (lf 14594751899712) (lf 40185491) (lf 40185491)) (node (lf 14970393) (lf 7190140077239326) (lf 14970393) (lf 14970393)) (node (lf 126687) (lf 17622155460628) (lf 126687) (lf 126687)) (node (lf 8989227831901374) (lf 9023439096567844) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 5263725831013024772) (lf 6766276462525456) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 34276212383) (lf 14041347037224) (lf 34276212383) (lf 34276212383)) (node (lf 124651) (lf 8313700577454088) (lf 124651) (lf 124651)) (node (lf 220469) (lf 8316455798995000) (lf 220469) (lf 220469)))) (node (node (node (lf 70153) (lf 26210254864) (lf 70153) (lf 70153)) (node (lf 31859235493) (lf 8953342545420304) (lf 31859235493) (lf 31859235493)) (node (lf 104011) (lf 8951422426589230) (lf 104011) (lf 104011)) (node (lf 17075330639) (lf 16244131530764) (lf 17075330639) (lf 17075330639))) (node (node (lf 7258857692533894) (lf 13217267744812) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 16020019) (lf 7262019845134360) (lf 16020019) (lf 16020019)) (node (lf 28105874121) (lf 16519547371592) (lf 28105874121) (lf 28105874121)) (node (lf 67497717) (lf 9020275853130772) (lf 67497717) (lf 67497717))) (node (node (lf 24870465173) (lf 17481633430600) (lf 24870465173) (lf 24870465173)) (node (lf 50688681) (lf 7472852006637598) (lf 50688681) (lf 50688681)) (node (lf 56988313) (lf 17622159654948) (lf 56988313) (lf 56988313)) (node (lf 34560663744) (lf 9020140830095398) (lf 34560663744) (lf 34560663744))) (node (node (lf 31052357287) (lf 11564224630800) (lf 31052357287) (lf 31052357287)) (node (lf 33343) (lf 11980306930732) (lf 33343) (lf 33343)) (node (lf 64346853) (lf 6627324605788168) (lf 64346853) (lf 64346853)) (node (lf 211277) (lf 9023991536740408) (lf 211277) (lf 211277))))) (node (node (node (node (lf 75397) (lf 217441) (lf 8601230118017086) (lf 75397)) (node (lf 44388005) (lf 8456225847008272) (lf 44388005) (lf 44388005)) (node (lf 34410429624) (lf 13767005999148) (lf 34410429624) (lf 34410429624)) (node (lf 123621) (lf 14312731057164) (lf 123621) (lf 123621))) (node (node (lf 5921439234722948) (lf 14590446446616) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 25681548967) (lf 11565298372632) (lf 25681548967) (lf 25681548967)) (node (lf 31867640517) (lf 14592981903414) (lf 31867640517) (lf 31867640517)) (node (lf 8953355323415726) (lf 8597650262749198) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 8713) (lf 23396663342) (lf 8713) (lf 8713)) (node (lf 10844766130430996) (lf 6415121812836382) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 108179) (lf 27681407054) (lf 108179) (lf 108179)) (node (lf 130811) (lf 6626916047021092) (lf 130811) (lf 130811))) (node (node (lf 16530959) (lf 32263430240) (lf 16530959) (lf 16530959)) (node (lf 32801341) (lf 17475986585630) (lf 32801341) (lf 32801341)) (node (lf 32815701) (lf 15349992946744) (lf 32815701) (lf 32815701)) (node (lf 214297) (lf 8597654020845610) (lf 214297) (lf 214297)))) (node (node (node (lf 9703941) (lf 212349) (lf 9703941) (lf 9703941)) (node (lf 45438603) (lf 13213492084752) (lf 45438603) (lf 45438603)) (node (lf 7473132551373956) (lf 8458840945240108) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62248651) (lf 16239836547084) (lf 62248651) (lf 62248651))) (node (node (lf 9434636550935556) (lf 13216058474526) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 17063469) (lf 7189589516114968) (lf 17063469) (lf 17063469)) (node (lf 32132404935) (lf 7473131447949376) (lf 32132404935) (lf 32132404935)) (node (lf 63299281) (lf 6696320571557908) (lf 63299281) (lf 63299281))) (node (node (lf 22295061) (lf 16517144830006) (lf 22295061) (lf 22295061)) (node (lf 33201943223) (lf 11840988928030) (lf 33201943223) (lf 33201943223)) (node (lf 45591) (lf 15352396292104) (lf 45591) (lf 45591)) (node (lf 6886012574028577854) (lf 8316453114640420) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 25461265) (lf 7047339124469776) (lf 25461265) (lf 25461265)) (node (lf 17062194719) (lf 12529518537768) (lf 17062194719) (lf 17062194719)) (node (lf 54885) (lf 17624990548084) (lf 54885) (lf 54885)) (node (lf 199979) (lf 8597929972496434) (lf 199979) (lf 199979)))) (node (node (node (lf 10228231) (lf 13422884311056) (lf 10228231) (lf 10228231)) (node (lf 16013861) (lf 8950868644239376) (lf 16013861) (lf 16013861)) (node (lf 5911824443228325896) (lf 7472304398303278) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 32408721101) (lf 13081412923404) (lf 32408721101) (lf 32408721101))) (node (node (lf 27821153927) (lf 11842341328936) (lf 27821153927) (lf 27821153927)) (node (lf 29655593) (lf 7261195211407384) (lf 29655593) (lf 29655593)) (node (lf 13040393745) (lf 17480549974080) (lf 13040393745) (lf 13040393745)) (node (lf 32946899156) (lf 8315763772384276) (lf 32946899156) (lf 32946899156))) (node (node (lf 41758355) (lf 16518897262656) (lf 41758355) (lf 41758355)) (node (lf 17068585) (lf 12528183700510) (lf 17068585) (lf 17068585)) (node (lf 126615) (lf 14523743364132) (lf 126615) (lf 126615)) (node (lf 17347443265) (lf 6486178826052646) (lf 17347443265) (lf 17347443265))) (node (node (lf 15691170269858) (lf 10877029858320) (lf 15691170269858) (lf 15691170269858)) (node (lf 50159263) (lf 22581133352) (lf 50159263) (lf 50159263)) (node (lf 124579) (lf 6625950216243208) (lf 124579) (lf 124579)) (node (lf 219447) (lf 8316593237949496) (lf 219447) (lf 219447)))) (node (node (node (lf 9808654857) (lf 17476662393872) (lf 9808654857) (lf 9808654857)) (node (lf 16243074880676) (lf 6132958833949720) (lf 16243074880676) (lf 16243074880676)) (node (lf 53843595) (lf 16516060864558) (lf 53843595) (lf 53843595)) (node (lf 6597218146260130862) (lf 16799258171404) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 7259959083209862) (lf 14594746656812) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16016933) (lf 14039206893592) (lf 16016933) (lf 16016933)) (node (lf 28105872017) (lf 7473270497516620) (lf 28105872017) (lf 28105872017)) (node (lf 126649) (lf 9023986704902164) (lf 126649) (lf 126649))) (node (node (lf 29173822101) (lf 14595960645708) (lf 29173822101) (lf 29173822101)) (node (lf 50166451) (lf 8950595645378590) (lf 50166451) (lf 50166451)) (node (lf 63051) (lf 14524550246442) (lf 63051) (lf 63051)) (node (lf 207763) (lf 8598065800838182) (lf 207763) (lf 207763))) (node (node (lf 8104385361822854) (lf 6133919832889360) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17070649) (lf 7260510700989484) (lf 17070649) (lf 17070649)) (node (lf 64342693) (lf 9019861925654536) (lf 64342693) (lf 64342693)) (node (lf 213327) (lf 9020281221839932) (lf 213327) (lf 213327))))) (node (node (node (node (lf 75399) (lf 199021) (lf 8317831799152708) (lf 75399)) (node (lf 48583333) (lf 7049400708787216) (lf 48583333) (lf 48583333)) (node (lf 102083) (lf 7262022529488940) (lf 102083) (lf 102083)) (node (lf 123593) (lf 12251944200204) (lf 123593) (lf 123593))) (node (node (lf 7048439728771718) (lf 21917399064) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 32128196267) (lf 6133920906631192) (lf 32128196267) (lf 32128196267)) (node (lf 16247379040970) (lf 17479207796790) (lf 16247379040970) (lf 16247379040970)) (node (lf 29679213) (lf 8386818906552334) (lf 29679213) (lf 29679213))) (node (node (lf 28089589385) (lf 23396677678) (lf 28089589385) (lf 28089589385)) (node (lf 8470687271) (lf 8455815409192990) (lf 8470687271) (lf 8470687271)) (node (lf 6128138514200037396) (lf 17483234328660) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17346914877) (lf 8315765919867940) (lf 17346914877) (lf 17346914877))) (node (node (lf 29846224534) (lf 34142485600) (lf 29846224534) (lf 29846224534)) (node (lf 99005) (lf 7048716735240232) (lf 99005) (lf 99005)) (node (lf 113357) (lf 17620554285112) (lf 113357) (lf 113357)) (node (lf 205089) (lf 9020141366966314) (lf 205089) (lf 205089)))) (node (node (node (lf 18094597) (lf 219517) (lf 18094597) (lf 18094597)) (node (lf 8245123388097674) (lf 7191375148781584) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 101959) (lf 23118004268) (lf 101959) (lf 101959)) (node (lf 62772907) (lf 12254897001484) (lf 62772907) (lf 62772907))) (node (node (lf 73231) (lf 14182426123294) (lf 73231) (lf 73231)) (node (lf 12341777) (lf 11977622576152) (lf 12341777) (lf 12341777)) (node (lf 7825252091006094) (lf 8950875086690368) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 67494609) (lf 9018489146722324) (lf 67494609) (lf 67494609))) (node (node (lf 55915157) (lf 17480967322678) (lf 55915157) (lf 55915157)) (node (lf 8668436978558118) (lf 7048852832017438) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 111315) (lf 29975139340) (lf 111315) (lf 111315)) (node (lf 34560929519) (lf 8316590553594916) (lf 34560929519) (lf 34560929519))) (node (node (lf 22051) (lf 10464712994832) (lf 22051) (lf 22051)) (node (lf 50691759) (lf 13216713310248) (lf 50691759) (lf 50691759)) (node (lf 120549) (lf 12937530972168) (lf 120549) (lf 120549)) (node (lf 213295) (lf 8598479728314418) (lf 213295) (lf 213295)))) (node (node (node (lf 43848327) (lf 13424763366416) (lf 43848327) (lf 43848327)) (node (lf 28604973) (lf 14587881629712) (lf 28604973) (lf 28604973)) (node (lf 54891205) (lf 8950048037044270) (lf 54891205) (lf 54891205)) (node (lf 32408705709) (lf 13081949796364) (lf 32408705709) (lf 32408705709))) (node (node (lf 23529856651) (lf 14182428744744) (lf 23529856651) (lf 23529856651)) (node (lf 10703754298415144) (lf 13214573166616) (lf 10703754298415144) (lf 10703754298415144)) (node (lf 10891858449) (lf 7262026287585352) (lf 10891858449) (lf 10891858449)) (node (lf 130807) (lf 7331013663420436) (lf 130807) (lf 130807))) (node (node (lf 48049799) (lf 17480969944128) (lf 48049799) (lf 48049799)) (node (lf 10981929802813464) (lf 7261196016713758) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 23374409) (lf 15349719267364) (lf 23374409) (lf 23374409)) (node (lf 17346912865) (lf 8316178505166886) (lf 17346912865) (lf 17346912865))) (node (node (lf 85543) (lf 6063276210278416) (lf 85543) (lf 85543)) (node (lf 34275684015) (lf 17477328762920) (lf 34275684015) (lf 34275684015)) (node (lf 28625445) (lf 6485350165793800) (lf 28625445) (lf 28625445)) (node (lf 209815) (lf 8598480533620792) (lf 209815) (lf 209815)))) (node (node (node (lf 22720877191) (lf 11841667356696) (lf 22720877191) (lf 22720877191)) (node (lf 16539179) (lf 7188490004479000) (lf 16539179) (lf 16539179)) (node (lf 8247326714725514) (lf 7190830493237302) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 34288819919) (lf 6274107298039822) (lf 34288819919) (lf 34288819919))) (node (node (lf 4464141) (lf 16518892019756) (lf 4464141) (lf 4464141)) (node (lf 30696997) (lf 8951007156935704) (lf 30696997) (lf 30696997)) (node (lf 32401365649) (lf 8458845240207436) (lf 32401365649) (lf 32401365649)) (node (lf 125657) (lf 7329778860313636) (lf 125657) (lf 125657))) (node (node (lf 7612489329617032) (lf 27431598156) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 65895091) (lf 14040012199966) (lf 65895091) (lf 65895091)) (node (lf 113355) (lf 14527771484202) (lf 113355) (lf 113355)) (node (lf 200969) (lf 9021515219640358) (lf 200969) (lf 200969))) (node (node (lf 10767909) (lf 7189451003418640) (lf 10767909) (lf 10767909)) (node (lf 33337) (lf 12530062748716) (lf 33337) (lf 33337)) (node (lf 122599) (lf 9020136803563528) (lf 122599) (lf 122599)) (node (lf 214357) (lf 8598481070491708) (lf 214357) (lf 214357))))) (node (node (node (node (lf 83595) (lf 209263) (lf 9023443391535172) (lf 83595)) (node (lf 87595) (lf 12526297312272) (lf 87595) (lf 87595)) (node (lf 5840188786643076100) (lf 14041891248172) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 16523604365480) (lf 16787446966284) (lf 16523604365480) (lf 16523604365480))) (node (node (lf 11278859) (lf 11566791020574) (lf 11278859) (lf 11278859)) (node (lf 32123997839) (lf 7189452077160472) (lf 32123997839) (lf 32123997839)) (node (lf 14919441935) (lf 7191381591232576) (lf 14919441935) (lf 14919441935)) (node (lf 33874541) (lf 8390117441460238) (lf 33874541) (lf 33874541))) (node (node (lf 54600334) (lf 13218609922102) (lf 54600334) (lf 54600334)) (node (lf 5588619561984091158) (lf 6415396690745374) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 32939281045) (lf 32244818016) (lf 32939281045) (lf 32939281045)) (node (lf 6849983639570143324) (lf 6697697108586532) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 17055257) (lf 34134097020) (lf 17055257) (lf 17055257)) (node (lf 8740695599) (lf 11842323765288) (lf 8740695599) (lf 8740695599)) (node (lf 48671) (lf 16246165788732) (lf 48671) (lf 48671)) (node (lf 202021) (lf 6627330242932786) (lf 202021) (lf 202021)))) (node (node (node (lf 43324037) (lf 215423) (lf 43324037) (lf 43324037)) (node (lf 11818509) (lf 8458012553416720) (lf 11818509) (lf 11818509)) (node (lf 60661447) (lf 17477865633836) (lf 60661447) (lf 60661447)) (node (lf 16805844557) (lf 16240641856524) (lf 16805844557) (lf 16805844557))) (node (node (lf 10615537167) (lf 21231601182) (lf 10615537167) (lf 10615537167)) (node (lf 29646353) (lf 7190139271932952) (lf 29646353) (lf 29646353)) (node (lf 107089) (lf 14182014557248) (lf 107089) (lf 107089)) (node (lf 64349875) (lf 6485626654315540) (lf 64349875) (lf 64349875))) (node (node (lf 77335) (lf 14044996081728) (lf 77335) (lf 77335)) (node (lf 8668436843023510) (lf 8456227726056478) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108231) (lf 14522663851022) (lf 108231) (lf 108231)) (node (lf 9024756340350174) (lf 8598477849266212) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 87715) (lf 5921851526102032) (lf 87715) (lf 87715)) (node (lf 25954184863) (lf 7191378370007080) (lf 25954184863) (lf 25954184863)) (node (lf 120551) (lf 6624438387743752) (lf 120551) (lf 120551)) (node (lf 203057) (lf 9023990731434034) (lf 203057) (lf 203057)))) (node (node (node (lf 52240007) (lf 14044983498768) (lf 52240007) (lf 52240007)) (node (lf 14641547789) (lf 16512031178768) (lf 14641547789) (lf 14641547789)) (node (lf 52791945) (lf 7473266470984750) (lf 52791945) (lf 52791945)) (node (lf 16524545464492) (lf 16380497262604) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 27824823943) (lf 17480963652648) (lf 27824823943) (lf 27824823943)) (node (lf 91699) (lf 7472851201331224) (lf 91699) (lf 91699)) (node (lf 15192072777) (lf 14183080959048) (lf 15192072777) (lf 15192072777)) (node (lf 64874167) (lf 8316450967156756) (lf 64874167) (lf 64874167))) (node (node (lf 7656974857) (lf 26894712904) (lf 7656974857) (lf 7656974857)) (node (lf 24878338713) (lf 13215378472990) (lf 24878338713) (lf 24878338713)) (node (lf 56994505) (lf 16246159497252) (lf 56994505) (lf 56994505)) (node (lf 67501809) (lf 6909078489036838) (lf 67501809) (lf 67501809))) (node (node (lf 5298136284355380230) (lf 7048438636105744) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 98881) (lf 7259960945171500) (lf 98881) (lf 98881)) (node (lf 121573) (lf 7330049980126216) (lf 121573) (lf 121573)) (node (lf 211273) (lf 8599305167347768) (lf 211273) (lf 211273)))) (node (node (node (lf 27022135943) (lf 12528862129176) (lf 27022135943) (lf 27022135943)) (node (lf 12340751) (lf 10878110940184) (lf 12340751) (lf 12340751)) (node (lf 14651005453) (lf 13218599698486) (lf 14651005453) (lf 14651005453)) (node (lf 34288293551) (lf 8385307078052878) (lf 34288293551) (lf 34288293551))) (node (node (lf 8719) (lf 17480964701228) (lf 8719) (lf 8719)) (node (lf 30702137) (lf 8951419473799192) (lf 30702137) (lf 30702137)) (node (lf 8458639374389392) (lf 27412971596) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 131769) (lf 6485628801799204) (lf 131769) (lf 131769))) (node (node (lf 96404) (lf 27700019278) (lf 96404) (lf 96404)) (node (lf 65889963) (lf 8458839066191902) (lf 65889963) (lf 65889963)) (node (lf 108235) (lf 17620550615082) (lf 108235) (lf 108235)) (node (lf 199949) (lf 9023576803957798) (lf 199949) (lf 199949))) (node (node (lf 10767881) (lf 8456088408053776) (lf 10767881) (lf 10767881)) (node (lf 25954187961) (lf 7472304129867820) (lf 25954187961) (lf 25954187961)) (node (lf 62770887) (lf 7331836686534664) (lf 62770887) (lf 62770887)) (node (lf 210263) (lf 9021518172430396) (lf 210263) (lf 210263)))))) (node (node (node (node (node (lf 5639) (lf 211297) (lf 9023992073611324) (lf 5639)) (node (lf 14963209) (lf 7189588442373136) (lf 14963209) (lf 14963209)) (node (lf 17618139969720) (lf 7191378906877996) (lf 17618139969720) (lf 17618139969720)) (node (lf 63295177) (lf 9021511193108488) (lf 63295177) (lf 63295177))) (node (node (lf 27017945737) (lf 14044985595928) (lf 27017945737) (lf 27017945737)) (node (lf 14910510631) (lf 7048439709847576) (lf 14910510631) (lf 14910510631)) (node (lf 31863445189) (lf 14043226085430) (lf 31863445189) (lf 31863445189)) (node (lf 8953355324476590) (lf 6627325411094542) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 8717) (lf 13770113454126) (lf 8717) (lf 8717)) (node (lf 30702117) (lf 8953343619162136) (lf 30702117) (lf 30702117)) (node (lf 109267) (lf 8458845508642894) (lf 109267) (lf 109267)) (node (lf 33356411) (lf 8596691142857764) (lf 33356411) (lf 33356411))) (node (node (lf 57768084) (lf 17483244043348) (lf 57768084) (lf 57768084)) (node (lf 33604330666) (lf 17475986571294) (lf 33604330666) (lf 33604330666)) (node (lf 25475661) (lf 17622163324978) (lf 25475661) (lf 25475661)) (node (lf 206095) (lf 9019454172193834) (lf 206095) (lf 206095)))) (node (node (node (lf 68101) (lf 199555) (lf 9023994757965904) (lf 68101)) (node (lf 45963947) (lf 7190825392963600) (lf 45963947) (lf 45963947)) (node (lf 30791801541) (lf 14179330202668) (lf 30791801541) (lf 30791801541)) (node (lf 29152811) (lf 12941289080844) (lf 29152811) (lf 29152811))) (node (node (lf 27156618379) (lf 13423693290526) (lf 27156618379) (lf 27156618379)) (node (lf 16380782793870) (lf 11840183621656) (lf 16380782793870) (lf 16380782793870)) (node (lf 32132931271) (lf 13769697693760) (lf 32132931271) (lf 32132931271)) (node (lf 34557255405) (lf 6274108103346196) (lf 34557255405) (lf 34557255405))) (node (node (lf 47001235) (lf 14182432414774) (lf 47001235) (lf 47001235)) (node (lf 33200369331) (lf 7470927861274654) (lf 33200369331) (lf 33200369331)) (node (lf 8600133718083732) (lf 14522662278152) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 6849983638762731580) (lf 9019865683750948) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 17052177) (lf 6132545443344400) (lf 17052177) (lf 17052177)) (node (lf 17062723103) (lf 11979762719784) (lf 17062723103) (lf 17062723103)) (node (lf 33866321) (lf 17622165946428) (lf 33866321) (lf 33866321)) (node (lf 207143) (lf 9019867562799154) (lf 207143) (lf 207143)))) (node (node (node (lf 13491068014725) (lf 13420736819216) (lf 13491068014725) (lf 13491068014725)) (node (lf 8199099917) (lf 14038125811728) (lf 8199099917) (lf 8199099917)) (node (lf 10890808841) (lf 7050091930091566) (lf 10890808841) (lf 10890808841)) (node (lf 16805829165) (lf 16791473513484) (lf 16805829165) (lf 16805829165))) (node (node (lf 27821153931) (lf 26213939230) (lf 27821153931) (lf 27821153931)) (node (lf 29655597) (lf 8949357889481752) (lf 29655597) (lf 29655597)) (node (lf 13040393801) (lf 8951424842508352) (lf 13040393801) (lf 13040393801)) (node (lf 32827989) (lf 6626913899537428) (lf 32827989) (lf 32827989))) (node (node (lf 41759383) (lf 25812582464) (lf 41759383) (lf 41759383)) (node (lf 8739122729) (lf 7471615056047134) (lf 8739122729) (lf 8739122729)) (node (lf 114327) (lf 15346766466084) (lf 114327) (lf 114327)) (node (lf 131713) (lf 9023988852385828) (lf 131713) (lf 131713))) (node (node (lf 23264053893) (lf 7047751441333264) (lf 23264053893) (lf 23264053893)) (node (lf 50163375) (lf 14178785991720) (lf 50163375) (lf 50163375)) (node (lf 120515) (lf 8595175556261896) (lf 120515) (lf 120515)) (node (lf 210231) (lf 8386824543696952) (lf 210231) (lf 210231)))) (node (node (node (lf 5509489161) (lf 16518884679696) (lf 5509489161) (lf 5509489161)) (node (lf 25278370980) (lf 17474107537424) (lf 25278370980) (lf 25278370980)) (node (lf 20748875) (lf 16516057710638) (lf 20748875) (lf 20748875)) (node (lf 17075330607) (lf 17618526308364) (lf 17075330607) (lf 17075330607))) (node (node (lf 7259957204161670) (lf 13426112888876) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 14968357) (lf 7473126079240216) (lf 14968357) (lf 14968357)) (node (lf 32401366733) (lf 26876100680) (lf 32401366733) (lf 32401366733)) (node (lf 126709) (lf 9021512803721236) (lf 126709) (lf 126709))) (node (node (lf 24870465161) (lf 17481641819208) (lf 24870465161) (lf 24870465161)) (node (lf 50688665) (lf 13765126950942) (lf 50688665) (lf 50688665)) (node (lf 111257) (lf 14522670142502) (lf 111257) (lf 111257)) (node (lf 199555) (lf 6909215927991334) (lf 199555) (lf 199555))) (node (node (lf 31052353159) (lf 8455813530144784) (lf 31052353159) (lf 31052353159)) (node (lf 33849919) (lf 6767929488075820) (lf 33849919) (lf 33849919)) (node (lf 62245573) (lf 6908799584595976) (lf 62245573) (lf 62245573)) (node (lf 212301) (lf 6909218880781372) (lf 212301) (lf 212301))))) (node (node (node (node (lf 83589) (lf 218465) (lf 9023442586228798) (lf 83589)) (node (lf 48583335) (lf 11976548834320) (lf 48583335) (lf 48583335)) (node (lf 34410428600) (lf 8458016311513132) (lf 34410428600) (lf 34410428600)) (node (lf 63294153) (lf 16236883745804) (lf 63294153) (lf 63294153))) (node (node (lf 7047339141565572) (lf 26212352024) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 23533014671) (lf 8455814603886616) (lf 23533014671) (lf 23533014671)) (node (lf 8318658068976836) (lf 8458842287417398) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 8953285932850350) (lf 6909075267811342) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 21242377) (lf 26218119214) (lf 21242377) (lf 21242377)) (node (lf 10844766130423828) (lf 6766965536346142) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 109141) (lf 17482429022286) (lf 109141) (lf 109141)) (node (lf 128755) (lf 6697284791723044) (lf 128755) (lf 128755))) (node (node (lf 5155429569463331854) (lf 42793056) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16794286637) (lf 6133923054114856) (lf 16794286637) (lf 16794286637)) (node (lf 32815693) (lf 15352408875064) (lf 32815693) (lf 32815693)) (node (lf 218393) (lf 7331291494119466) (lf 218393) (lf 218393)))) (node (node (node (lf 18092549) (lf 213919) (lf 18092549) (lf 18092549)) (node (lf 61692587) (lf 8457462797598736) (lf 61692587) (lf 61692587)) (node (lf 8036082504795268) (lf 14591647066156) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62248619) (lf 16789594458124) (lf 62248619) (lf 62248619))) (node (node (lf 9434640309819914) (lf 13426109218846) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 12343825) (lf 7471064494922776) (lf 12343825) (lf 12343825)) (node (lf 32132404879) (lf 14044568262720) (lf 32132404879) (lf 32132404879)) (node (lf 67494637) (lf 7329639273875476) (lf 67494637) (lf 67494637))) (node (node (lf 40184467) (lf 16518894641206) (lf 40184467) (lf 40184467)) (node (lf 25683650215) (lf 8948671500015646) (lf 25683650215) (lf 25683650215)) (node (lf 60999) (lf 28362950668) (lf 60999) (lf 60999)) (node (lf 6886012574026480702) (lf 8597928093448228) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 19804110994448) (lf 7188076613873680) (lf 19804110994448) (lf 19804110994448)) (node (lf 17062190623) (lf 7050091124785192) (lf 17062190623) (lf 17062190623)) (node (lf 54887) (lf 17624993693812) (lf 54887) (lf 54887)) (node (lf 203051) (lf 9020142440708146) (lf 203051) (lf 203051)))) (node (node (node (lf 10231303) (lf 13423421184016) (lf 10231303) (lf 10231303)) (node (lf 11815437) (lf 14175564766224) (lf 11815437) (lf 11815437)) (node (lf 11546532115679240) (lf 13217518616622) (lf 11546532115679240) (lf 11546532115679240)) (node (lf 32408721069) (lf 16242520911884) (lf 32408721069) (lf 32408721069))) (node (node (lf 23529857679) (lf 13423427475496) (lf 23529857679) (lf 23529857679)) (node (lf 29643281) (lf 7472301445513240) (lf 29643281) (lf 29643281)) (node (lf 15187877393) (lf 16518476783680) (lf 15187877393) (lf 15187877393)) (node (lf 126583) (lf 8597238751192084) (lf 126583) (lf 126583))) (node (node (lf 48049811) (lf 25812596800) (lf 48049811) (lf 48049811)) (node (lf 17068569) (lf 8949358694788126) (lf 17068569) (lf 17068569)) (node (lf 8670640303869078) (lf 14524548673572) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17347437153) (lf 6627328632320038) (lf 17347437153) (lf 17347437153))) (node (node (lf 8033879178167428) (lf 8455126335372304) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 66944687) (lf 17477328748584) (lf 66944687) (lf 66944687)) (node (lf 100003) (lf 7329637663262728) (lf 100003) (lf 100003)) (node (lf 220471) (lf 8386961982651448) (lf 220471) (lf 220471)))) (node (node (node (lf 4757210232804084740) (lf 17480957361168) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31724755620) (lf 6414433812757528) (lf 31724755620) (lf 31724755620)) (node (lf 61710027) (lf 8953346571952174) (lf 61710027) (lf 61710027)) (node (lf 34288819947) (lf 17623895037964) (lf 34288819947) (lf 34288819947))) (node (node (lf 74257) (lf 23128227884) (lf 74257) (lf 74257)) (node (lf 16016917) (lf 8950869717981208) (lf 16016917) (lf 16016917)) (node (lf 32401366673) (lf 14183617829964) (lf 32401366673) (lf 32401366673)) (node (lf 131829) (lf 6274247689784356) (lf 131829) (lf 131829))) (node (node (lf 12664958429320) (lf 27423195212) (lf 12664958429320) (lf 12664958429320)) (node (lf 50166443) (lf 7473126884546590) (lf 50166443) (lf 50166443)) (node (lf 63003) (lf 14525087119402) (lf 63003) (lf 63003)) (node (lf 209815) (lf 9020278269049894) (lf 209815) (lf 209815))) (node (node (lf 8104935117636742) (lf 6415394811697168) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 33341) (lf 7471616935095340) (lf 33341) (lf 33341)) (node (lf 60132005) (lf 6909074462504968) (lf 60132005) (lf 60132005)) (node (lf 216399) (lf 7331843665856572) (lf 216399) (lf 216399))))) (node (node (node (node (lf 83591) (lf 207213) (lf 8599306777960516) (lf 83591)) (node (lf 44386953) (lf 7190138198191120) (lf 44386953) (lf 44386953)) (node (lf 104131) (lf 7473128763594796) (lf 104131) (lf 104131)) (node (lf 123561) (lf 12664262633484) (lf 123561) (lf 123561))) (node (node (lf 7048439728771716) (lf 26212366360) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 32123999887) (lf 6415395885439000) (lf 32123999887) (lf 32123999887)) (node (lf 16247378252996) (lf 16517134606390) (lf 16247378252996) (lf 16247378252996)) (node (lf 33874543) (lf 9020137608869902) (lf 33874543) (lf 33874543))) (node (node (lf 38083720) (lf 26218133550) (lf 38083720) (lf 38083720)) (node (lf 8470160935) (lf 11566111019038) (lf 8470160935) (lf 8470160935)) (node (lf 6128983214411523092) (lf 16521161138260) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17346910781) (lf 8597240898675748) (lf 17346910781) (lf 17346910781))) (node (node (lf 29846224526) (lf 32255047792) (lf 29846224526) (lf 29846224526)) (node (lf 96941) (lf 7189454224644136) (lf 96941) (lf 96941)) (node (lf 49759) (lf 17622164897848) (lf 49759) (lf 49759)) (node (lf 206113) (lf 8601227433662506) (lf 206113) (lf 206113)))) (node (node (node (lf 18098693) (lf 210303) (lf 18098693) (lf 18098693)) (node (lf 88621) (lf 7261743893483536) (lf 88621) (lf 88621)) (node (lf 20746823) (lf 17477865619500) (lf 20746823) (lf 20746823)) (node (lf 65918635) (lf 12667215434764) (lf 65918635) (lf 65918635))) (node (node (lf 6316368399) (lf 14590448019486) (lf 6316368399) (lf 6316368399)) (node (lf 29646377) (lf 8948808133663768) (lf 29646377) (lf 29646377)) (node (lf 8389164252632206) (lf 7473268886903872) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17624595028176) (lf 6626089265810452) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 28628560517) (lf 13769707917376) (lf 28628560517) (lf 28628560517)) (node (lf 8668436978558102) (lf 7189590321421342) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 111303) (lf 29978816524) (lf 111303) (lf 111303)) (node (lf 34560925375) (lf 8598065532402724) (lf 34560925375) (lf 34560925375))) (node (node (lf 26147) (lf 8454714018508816) (lf 26147) (lf 26147)) (node (lf 50691743) (lf 8457466018824232) (lf 50691743) (lf 50691743)) (node (lf 124645) (lf 14311925749768) (lf 124645) (lf 124645)) (node (lf 215343) (lf 9021516830253106) (lf 215343) (lf 215343)))) (node (node (node (lf 52236935) (lf 13216054804496) (lf 52236935) (lf 52236935)) (node (lf 28596749) (lf 8458837187143696) (lf 28596749) (lf 28596749)) (node (lf 28104297097) (lf 13767274434606) (lf 28104297097) (lf 28104297097)) (node (lf 16524545476812) (lf 13494268229644) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 27824823947) (lf 22591356968) (lf 27824823947) (lf 27824823947)) (node (lf 10703751881969680) (lf 8950045084254232) (lf 10703751881969680) (lf 10703751881969680)) (node (lf 15192072781) (lf 7473132521691208) (lf 15192072781) (lf 15192072781)) (node (lf 126695) (lf 8316176089247764) (lf 126695) (lf 126695))) (node (node (lf 6414433838244998) (lf 14045667956808) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25952612009) (lf 7472302250819614) (lf 25952612009) (lf 25952612009)) (node (lf 23374361) (lf 15350793013284) (lf 23374361) (lf 23374361)) (node (lf 17346912833) (lf 8386547249868838) (lf 17346912833) (lf 17346912833))) (node (node (lf 7394316839) (lf 6133644954980368) (lf 7394316839) (lf 7394316839)) (node (lf 34275683999) (lf 6415536008748076) (lf 34275683999) (lf 34275683999)) (node (lf 30722629) (lf 6626087655197704) (lf 30722629) (lf 30722629)) (node (lf 222127) (lf 9020693001832504) (lf 222127) (lf 222127)))) (node (node (node (lf 27015844487) (lf 13423423281176) (lf 27015844487) (lf 27015844487)) (node (lf 12342799) (lf 7469964983286808) (lf 12342799) (lf 12342799)) (node (lf 105037) (lf 7472305472045110) (lf 105037) (lf 105037)) (node (lf 34288819887) (lf 6626088460504078) (lf 34288819887) (lf 34288819887))) (node (node (lf 10876100109) (lf 23128242220) (lf 10876100109) (lf 10876100109)) (node (lf 30696981) (lf 14588955371544) (lf 30696981) (lf 30696981)) (node (lf 32401363601) (lf 14595942033484) (lf 32401363601) (lf 32401363601)) (node (lf 125625) (lf 8596416264948772) (lf 125625) (lf 125625))) (node (node (lf 14868143221896) (lf 17482170301516) (lf 14868143221896) (lf 14868143221896)) (node (lf 65895083) (lf 8950870523287582) (lf 65895083) (lf 65895083)) (node (lf 128733) (lf 16246161070122) (lf 128733) (lf 128733)) (node (lf 201993) (lf 8390120662685734) (lf 201993) (lf 201993))) (node (node (lf 7661178405) (lf 7259819748120592) (lf 7661178405) (lf 7661178405)) (node (lf 33849913) (lf 7050091661656108) (lf 33849913) (lf 33849913)) (node (lf 126695) (lf 6909211901459464) (lf 126695) (lf 126695)) (node (lf 217429) (lf 9020693538703420) (lf 217429) (lf 217429))))) (node (node (node (node (lf 99979) (lf 211313) (lf 9023580830489668) (lf 99979)) (node (lf 10488109895271434) (lf 8456775602826256) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 5840189336935760900) (lf 8950872402335788) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120427) (lf 17612083832844) (lf 120427) (lf 120427))) (node (node (lf 11279883) (lf 13422887981086) (lf 11279883) (lf 11279883)) (node (lf 32128196239) (lf 7259820821862424) (lf 32128196239) (lf 32128196239)) (node (lf 6020685853485732934) (lf 7261750335934528) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29678161) (lf 8601223675566094) (lf 29678161) (lf 29678161))) (node (node (lf 27955371144) (lf 13426115510326) (lf 27955371144) (lf 27955371144)) (node (lf 5588619561984085014) (lf 6767240414255134) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 8600134121530564) (lf 17486992433248) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 6849983639570143292) (lf 6908803342692388) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 25443865) (lf 34142485628) (lf 25443865) (lf 25443865)) (node (lf 8740695583) (lf 8456091629279272) (lf 8740695583) (lf 8740695583)) (node (lf 114383) (lf 16247776401468) (lf 114383) (lf 114383)) (node (lf 207141) (lf 7331017689952306) (lf 207141) (lf 207141)))) (node (node (node (lf 51712645) (lf 217471) (lf 51712645) (lf 51712645)) (node (lf 28596779) (lf 13763255242768) (lf 28596779) (lf 28596779)) (node (lf 54365831) (lf 6767929756511278) (lf 54365831) (lf 54365831)) (node (lf 16806894157) (lf 16790399767564) (lf 16806894157) (lf 16806894157))) (node (node (lf 4866634042318787590) (lf 26213924894) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 17062441) (lf 7471614250740760) (lf 17062441) (lf 17062441)) (node (lf 10892384841) (lf 8951012525644864) (lf 10892384841) (lf 10892384841)) (node (lf 64874163) (lf 8315214016566292) (lf 64874163) (lf 64874163))) (node (node (lf 8139287) (lf 14182024780864) (lf 8139287) (lf 8139287)) (node (lf 94777) (lf 11978427882526) (lf 94777) (lf 94777)) (node (lf 126675) (lf 15352397864974) (lf 126675) (lf 126675)) (node (lf 9024756340341950) (lf 8599302482993188) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 91811) (lf 6062589015505936) (lf 91811) (lf 91811)) (node (lf 34276212407) (lf 7472853348814888) (lf 34276212407) (lf 34276212407)) (node (lf 124647) (lf 7328125834763272) (lf 124647) (lf 124647)) (node (lf 204081) (lf 6697974670850104) (lf 204081) (lf 204081)))) (node (node (node (lf 43855495) (lf 14182422453264) (lf 43855495) (lf 43855495)) (node (lf 14645746189) (lf 19359907856) (lf 14645746189) (lf 14645746189)) (node (lf 29180138121) (lf 14179591298094) (lf 29180138121) (lf 29180138121)) (node (lf 16317982808236) (lf 16792815695884) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 27829018247) (lf 11980317154348) (lf 27829018247) (lf 27829018247)) (node (lf 48064147) (lf 13764321644568) (lf 48064147) (lf 48064147)) (node (lf 13040390673) (lf 8458432386473032) (lf 13040390673) (lf 13040390673)) (node (lf 66973415) (lf 8597925945964564) (lf 66973415) (lf 66973415))) (node (node (lf 14955017) (lf 16519569137736) (lf 14955017) (lf 14955017)) (node (lf 48590505) (lf 8950045889560606) (lf 48590505) (lf 48590505)) (node (lf 111317) (lf 16247770109988) (lf 111317) (lf 111317)) (node (lf 67501761) (lf 7331290957248550) (lf 67501761) (lf 67501761))) (node (node (lf 5299825684777029154) (lf 7189176125509648) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17071677) (lf 7471067179277356) (lf 17071677) (lf 17071677)) (node (lf 125669) (lf 6486174799520776) (lf 125669) (lf 125669)) (node (lf 213321) (lf 9021517635559480) (lf 213321) (lf 213321)))) (node (node (node (lf 20573393541) (lf 13424765463576) (lf 20573393541) (lf 20573393541)) (node (lf 29122087) (lf 8947708622027800) (lf 29122087) (lf 29122087)) (node (lf 14649952781) (lf 8950049110786102) (lf 14649952781) (lf 14649952781)) (node (lf 34288291535) (lf 8596413312158734) (lf 34288291535) (lf 34288291535))) (node (node (lf 21242383) (lf 12530341407790) (lf 21242383) (lf 21242383)) (node (lf 14961173) (lf 16513104920600) (lf 14961173) (lf 14961173)) (node (lf 16520780028048) (lf 17482160586828) (lf 16520780028048) (lf 16520780028048)) (node (lf 67482297) (lf 6626366291203108) (lf 67482297) (lf 67482297))) (node (node (lf 112788) (lf 27700033614) (lf 112788) (lf 112788)) (node (lf 25550742698) (lf 14589768017950) (lf 25550742698) (lf 25550742698)) (node (lf 128723) (lf 14524552343602) (lf 128723) (lf 128723)) (node (lf 203021) (lf 9023989120821286) (lf 203021) (lf 203021))) (node (node (lf 7661178377) (lf 11839109879824) (lf 7661178377) (lf 7661178377)) (node (lf 34544647869) (lf 13217250181164) (lf 34544647869) (lf 34544647869)) (node (lf 62770855) (lf 9020686559381512) (lf 62770855) (lf 62770855)) (node (lf 214359) (lf 8390123615475772) (lf 214359) (lf 214359)))))) (node (node (node (node (node (lf 69253) (lf 213345) (lf 7331843934292030) (lf 69253)) (node (lf 24874667685) (lf 7471063421180944) (lf 24874667685) (lf 24874667685)) (node (lf 17618139969720) (lf 7261747651579948) (lf 17618139969720) (lf 17618139969720)) (node (lf 118473) (lf 9023435338471432) (lf 118473) (lf 118473))) (node (node (lf 27022140041) (lf 14178129583128) (lf 27022140041) (lf 27022140041)) (node (lf 14910508559) (lf 7189177199251480) (lf 14910508559) (lf 14910508559)) (node (lf 31864494789) (lf 8458292531599414) (lf 31864494789) (lf 31864494789)) (node (lf 8460704723606702) (lf 8316175283941390) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 21242381) (lf 14044991363118) (lf 21242381) (lf 21242381)) (node (lf 30702101) (lf 17475181279256) (lf 30702101) (lf 30702101)) (node (lf 108227) (lf 8951426721556558) (lf 108227) (lf 108227)) (node (lf 66975475) (lf 9018903611069476) (lf 66975475) (lf 66975475))) (node (node (lf 81439) (lf 17483252431956) (lf 81439) (lf 81439)) (node (lf 96829) (lf 16513913380894) (lf 96829) (lf 96829)) (node (lf 32817757) (lf 14525090789432) (lf 32817757) (lf 32817757)) (node (lf 211225) (lf 6697697913892906) (lf 211225) (lf 211225)))) (node (node (node (lf 3412485) (lf 201607) (lf 9023586199198828) (lf 3412485)) (node (lf 23533541003) (lf 7261194137665552) (lf 23533541003) (lf 23533541003)) (node (lf 28642216581) (lf 8951009841290284) (lf 28642216581) (lf 28642216581)) (node (lf 62773995) (lf 13078728558604) (lf 62773995) (lf 62773995))) (node (node (lf 10346570253) (lf 12528863702046) (lf 10346570253) (lf 10346570253)) (node (lf 16380782791822) (lf 8948670694709272) (lf 16380782791822) (lf 16380782791822)) (node (lf 28105870991) (lf 8950600208781376) (lf 28105870991) (lf 28105870991)) (node (lf 32409246417) (lf 6485214337452052) (lf 32409246417) (lf 32409246417))) (node (node (lf 14455020267667) (lf 14592999467062) (lf 14455020267667) (lf 14455020267667)) (node (lf 25684176551) (lf 11840981587998) (lf 25684176551) (lf 25684176551)) (node (lf 45639) (lf 15349711927304) (lf 45639) (lf 45639)) (node (lf 130687) (lf 6909078220601380) (lf 130687) (lf 130687))) (node (node (lf 25440785) (lf 6414020422152208) (lf 25440785) (lf 25440785)) (node (lf 8470158879) (lf 8456229068233768) (lf 8470158879) (lf 8470158879)) (node (lf 6345578553394901072) (lf 16385215880254) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 208167) (lf 8316454993688626) (lf 208167) (lf 208167)))) (node (node (node (lf 69127) (lf 11222518873104) (lf 69127) (lf 69127)) (node (lf 14645746219) (lf 8458287431325712) (lf 14645746219) (lf 14645746219)) (node (lf 10890807817) (lf 7190829419495470) (lf 10890807817) (lf 10890807817)) (node (lf 6561189211801688108) (lf 17616110380044) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 21378702983) (lf 17476666063902) (lf 21378702983) (lf 21378702983)) (node (lf 29645329) (lf 7050088977301528) (lf 29645329) (lf 29645329)) (node (lf 15187877449) (lf 16518473629760) (lf 15187877449) (lf 15187877449)) (node (lf 64349909) (lf 6697282644239380) (lf 64349909) (lf 64349909))) (node (node (lf 40185479) (lf 26222837824) (lf 40185479) (lf 40185479)) (node (lf 8739122713) (lf 12528176360478) (lf 8739122713) (lf 8739122713)) (node (lf 126663) (lf 14522669618212) (lf 126663) (lf 126663)) (node (lf 17347443313) (lf 6626366559638566) (lf 17347443313) (lf 17347443313))) (node (node (lf 30781297317) (lf 7188488930737168) (lf 30781297317) (lf 30781297317)) (node (lf 50163359) (lf 14591102855208) (lf 50163359) (lf 50163359)) (node (lf 120483) (lf 6274106492733448) (lf 120483) (lf 120483)) (node (lf 213303) (lf 8597930777802808) (lf 213303) (lf 213303)))) (node (node (node (lf 9804456457) (lf 21915301904) (lf 9804456457) (lf 9804456457)) (node (lf 31720821924) (lf 5921852599843864) (lf 31720821924) (lf 31720821924)) (node (lf 54368971) (lf 23386439726) (lf 54368971) (lf 54368971)) (node (lf 15195741743) (lf 16245742149644) (lf 15195741743) (lf 15195741743))) (node (node (lf 7259959083474570) (lf 14044990838828) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 14968341) (lf 14039199553560) (lf 14968341) (lf 14968341)) (node (lf 28105874065) (lf 17481623715912) (lf 28105874065) (lf 28105874065)) (node (lf 131831) (lf 8601224480872468) (lf 131831) (lf 131831))) (node (node (lf 24870464137) (lf 14183643782220) (lf 24870464137) (lf 24870464137)) (node (lf 48583321) (lf 8458014432464926) (lf 48583321) (lf 48583321)) (node (lf 63069) (lf 15349182918694) (lf 63069) (lf 63069)) (node (lf 201607) (lf 8316590822030374) (lf 201607) (lf 201607))) (node (node (lf 6415535501558918) (lf 11564231970832) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 33849919) (lf 7049404466883628) (lf 33849919) (lf 33849919)) (node (lf 62245541) (lf 7331012052807688) (lf 62245541) (lf 62245541)) (node (lf 216397) (lf 8316593774820412) (lf 216397) (lf 216397))))) (node (node (node (node (lf 99973) (lf 220075) (lf 9023580025183294) (lf 99973)) (node (lf 44387977) (lf 8948807059921936) (lf 44387977) (lf 44387977)) (node (lf 35395) (lf 13767013339180) (lf 35395) (lf 35395)) (node (lf 117449) (lf 11289867855884) (lf 117449) (lf 117449))) (node (node (lf 7048438653193348) (lf 16514591809560) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 32123999911) (lf 11565305712664) (lf 32123999911) (lf 32123999911)) (node (lf 15146256012484) (lf 16517131452470) (lf 15146256012484) (lf 15146256012484)) (node (lf 123505) (lf 7331287736023054) (lf 123505) (lf 123505))) (node (node (lf 21242377) (lf 16516071088174) (lf 21242377) (lf 21242377)) (node (lf 93751) (lf 7470652983365662) (lf 93751) (lf 93751)) (node (lf 15725791765) (lf 16521157984340) (lf 15725791765) (lf 15725791765)) (node (lf 128747) (lf 6908391025828900) (lf 128747) (lf 128747))) (node (node (lf 25677344399) (lf 51181664) (lf 25677344399) (lf 25677344399)) (node (lf 32799277) (lf 6415398032922664) (lf 32799277) (lf 32799277)) (node (lf 58043085) (lf 16246164740152) (lf 58043085) (lf 58043085)) (node (lf 220441) (lf 8316453919946794) (lf 220441) (lf 220441)))) (node (node (node (lf 5511685) (lf 215421) (lf 5511685) (lf 5511685)) (node (lf 45962891) (lf 13213499424784) (lf 45962891) (lf 45962891)) (node (lf 8036632260609156) (lf 8951422158153772) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 65920747) (lf 17614231324684) (lf 65920747) (lf 65920747))) (node (node (lf 9434640309031940) (lf 13770109259806) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 29646381) (lf 11977615236120) (lf 29646381) (lf 29646381)) (node (lf 32132402831) (lf 8458293873776704) (lf 32132402831) (lf 32132402831)) (node (lf 63298257) (lf 8314801699702804) (lf 63298257) (lf 63298257))) (node (node (lf 55913107) (lf 26220230710) (lf 55913107) (lf 55913107)) (node (lf 25683650199) (lf 6415534129699870) (lf 25683650199) (lf 25683650199)) (node (lf 60951) (lf 29973563404) (lf 60951) (lf 60951)) (node (lf 6886012573489609790) (lf 9020140561659940) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 18979) (lf 7258445358575632) (lf 18979) (lf 18979)) (node (lf 11197297584794670) (lf 7190828614189096) (lf 11197297584794670) (lf 11197297584794670)) (node (lf 6381115388755739682) (lf 9776422983688) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 207147) (lf 8598067411450930) (lf 207147) (lf 207147)))) (node (node (node (lf 37556871) (lf 13423689620496) (lf 37556871) (lf 37556871)) (node (lf 28596773) (lf 8458424870280208) (lf 28596773) (lf 28596773)) (node (lf 52793029) (lf 8457466824130606) (lf 52793029) (lf 52793029)) (node (lf 32408718029) (lf 16792278822924) (lf 32408718029) (lf 32408718029))) (node (node (lf 27824824975) (lf 13216730873896) (lf 27824824975) (lf 27824824975)) (node (lf 29655569) (lf 13214565826584) (lf 29655569) (lf 29655569)) (node (lf 13040392777) (lf 8953348987871296) (lf 13040392777) (lf 13040392777)) (node (lf 33353271) (lf 9019451219403796) (lf 33353271) (lf 33353271))) (node (node (lf 41758343) (lf 26222852160) (lf 41758343) (lf 41758343)) (node (lf 14963225) (lf 7050089782607902) (lf 14963225) (lf 14963225)) (node (lf 111193) (lf 15349182394404) (lf 111193) (lf 111193)) (node (lf 17347437121) (lf 6697697377021990) (lf 17347437121) (lf 17347437121))) (node (node (lf 15690632610948) (lf 10877037198352) (lf 15690632610948) (lf 15690632610948)) (node (lf 66944671) (lf 16515255558184) (lf 66944671) (lf 66944671)) (node (lf 8530729332999330) (lf 8596275067897864) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 198969) (lf 8598068216757304) (lf 198969) (lf 198969)))) (node (node (node (lf 4758337232222555140) (lf 11222520970264) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 89647) (lf 6766277536267288) (lf 89647) (lf 89647)) (node (lf 54367883) (lf 17478134069294) (lf 54367883) (lf 54367883)) (node (lf 32409245391) (lf 17624163474444) (lf 32409245391) (lf 32409245391))) (node (node (lf 2285640201) (lf 26217594924) (lf 2285640201) (lf 2285640201)) (node (lf 30702131) (lf 14176638508056) (lf 30702131) (lf 30702131)) (node (lf 32401365705) (lf 8458432923343948) (lf 32401365705) (lf 32401365705)) (node (lf 67496665) (lf 6485353923890212) (lf 67496665) (lf 67496665))) (node (node (lf 14863981684872) (lf 27431583820) (lf 14863981684872) (lf 14863981684872)) (node (lf 65896125) (lf 14040004859934) (lf 65896125) (lf 65896125)) (node (lf 114397) (lf 14525355555882) (lf 114397) (lf 114397)) (node (lf 222127) (lf 8598478117701670) (lf 222127) (lf 222127))) (node (node (lf 8104935922943110) (lf 6767238535206928) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 33849917) (lf 12530055408684) (lf 33849917) (lf 33849917)) (node (lf 118375) (lf 7331286930716680) (lf 118375) (lf 118375)) (node (lf 211285) (lf 8317006091683900) (lf 211285) (lf 211285))))) (node (node (node (node (lf 99975) (lf 209261) (lf 9021519246172228) (lf 99975)) (node (lf 48583305) (lf 7260506942893072) (lf 48583305) (lf 48583305)) (node (lf 100933) (lf 14041883908140) (lf 100933) (lf 100933)) (node (lf 63279785) (lf 12939141589004) (lf 63279785) (lf 63279785))) (node (node (lf 71179) (lf 17476664491032) (lf 71179) (lf 71179)) (node (lf 25681546895) (lf 6767239608948760) (lf 25681546895) (lf 25681546895)) (node (lf 16247379040964) (lf 8953347645694006) (lf 16247379040964) (lf 16247379040964)) (node (lf 29679185) (lf 8317824551395342) (lf 29679185) (lf 29679185))) (node (node (lf 27955371144) (lf 17478143769646) (lf 27955371144) (lf 27955371144)) (node (lf 5586648824694721558) (lf 8948396622106654) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 32940337813) (lf 8953351672225876) (lf 32940337813) (lf 32940337813)) (node (lf 17346902589) (lf 9019453366887460) (lf 17346902589) (lf 17346902589))) (node (node (lf 15281266961550) (lf 32263436400) (lf 15281266961550) (lf 15281266961550)) (node (lf 50690733) (lf 7259822969346088) (lf 50690733) (lf 50690733)) (node (lf 48719) (lf 14525360274492) (lf 48719) (lf 48719)) (node (lf 198949) (lf 9023439901874218) (lf 198949) (lf 198949)))) (node (node (node (lf 18106885) (lf 211867) (lf 18106885) (lf 18106885)) (node (lf 11818533) (lf 7472850127589392) (lf 11818533) (lf 11818533)) (node (lf 54366919) (lf 16515792429100) (lf 54366919) (lf 54366919)) (node (lf 61707947) (lf 12942094390284) (lf 61707947) (lf 61707947))) (node (node (lf 10611335695) (lf 14594742986782) (lf 10611335695) (lf 10611335695)) (node (lf 17063441) (lf 6767926803721240) (lf 17063441) (lf 17063441)) (node (lf 8389164252630158) (lf 14182007217216) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 30729779) (lf 8596414117465108) (lf 30729779) (lf 30729779))) (node (node (lf 55913093) (lf 13770118172736) (lf 55913093) (lf 55913093)) (node (lf 8668024526163094) (lf 7471065300229150) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 126681) (lf 28369254412) (lf 126681) (lf 126681)) (node (lf 34291441343) (lf 9020278000614436) (lf 34291441343) (lf 34291441343))) (node (node (lf 84643) (lf 10464720334864) (lf 84643) (lf 84643)) (node (lf 66945727) (lf 13216720650280) (lf 66945727) (lf 66945727)) (node (lf 117443) (lf 16236078438408) (lf 117443) (lf 117443)) (node (lf 198961) (lf 8601228507404338) (lf 198961) (lf 198961)))) (node (node (node (lf 39657095) (lf 13426105548816) (lf 39657095) (lf 39657095)) (node (lf 8199096845) (lf 14587888969744) (lf 8199096845) (lf 8199096845)) (node (lf 56988357) (lf 7473129032030254) (lf 56988357) (lf 56988357)) (node (lf 16524545476780) (lf 14318905096204) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 27829018251) (lf 26216546344) (lf 27829018251) (lf 27829018251)) (node (lf 10703754298413072) (lf 7191376222523416) (lf 10703754298413072) (lf 10703754298413072)) (node (lf 13040392721) (lf 14045642004552) (lf 13040392721) (lf 13040392721)) (node (lf 126647) (lf 8597651068055572) (lf 126647) (lf 126647))) (node (node (lf 78361) (lf 14183098522696) (lf 78361) (lf 78361)) (node (lf 25952611993) (lf 13215371132958) (lf 25952611993) (lf 25952611993)) (node (lf 25473609) (lf 14527769911332) (lf 25473609) (lf 25473609)) (node (lf 17346904641) (lf 9019865952186406) (lf 17346904641) (lf 17346904641))) (node (node (lf 13838864935) (lf 6415119933788176) (lf 13838864935) (lf 13838864935)) (node (lf 34275679903) (lf 6767379732257836) (lf 34275679903) (lf 34275679903)) (node (lf 30722597) (lf 7329775102217224) (lf 30722597) (lf 30722597)) (node (lf 202053) (lf 8317830188539960) (lf 202053) (lf 202053)))) (node (node (node (lf 22722974343) (lf 11979106311192) (lf 22722974343) (lf 22722974343)) (node (lf 29122091) (lf 10878103600152) (lf 29122091) (lf 29122091)) (node (lf 14651005509) (lf 13218592358454) (lf 14651005509) (lf 14651005509)) (node (lf 32409231023) (lf 7329775907523598) (lf 32409231023) (lf 32409231023))) (node (node (lf 4464137) (lf 26217609260) (lf 4464137) (lf 4464137)) (node (lf 16020005) (lf 8458838260885528) (lf 16020005) (lf 16020005)) (node (lf 16520780028104) (lf 8951426453121100) (lf 16520780028104) (lf 16520780028104)) (node (lf 64336569) (lf 9018628733160484) (lf 64336569) (lf 64336569))) (node (node (lf 14868143220872) (lf 17482178690124) (lf 14868143220872) (lf 14868143220872)) (node (lf 50161323) (lf 8458426749328414) (lf 50161323) (lf 50161323)) (node (lf 114379) (lf 16383600024618) (lf 114379) (lf 114379)) (node (lf 206089) (lf 8601226896791590) (lf 206089) (lf 206089))) (node (node (lf 5513169417) (lf 7470925982226448) (lf 5513169417) (lf 5513169417)) (node (lf 33849913) (lf 7190829151060012) (lf 33849913) (lf 33849913)) (node (lf 118471) (lf 7331424369671176) (lf 118471) (lf 118471)) (node (lf 218453) (lf 8317830725410876) (lf 218453) (lf 218453))))) (node (node (node (node (lf 83603) (lf 218023) (lf 8390126299830352) (lf 83603)) (node (lf 10492233332577826) (lf 12526304652304) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 28642218693) (lf 7473266202549292) (lf 28642218693) (lf 28642218693)) (node (lf 29153899) (lf 11704333781004) (lf 29153899) (lf 29153899))) (node (node (lf 44899979) (lf 11841668929566) (lf 44899979) (lf 44899979)) (node (lf 13080233331854) (lf 7470927055968280) (lf 13080233331854) (lf 13080233331854)) (node (lf 6020121941324106766) (lf 7472856570040384) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33874513) (lf 9023436143777806) (lf 33874513) (lf 33874513))) (node (node (lf 54600328) (lf 13768365740086) (lf 54600328) (lf 54600328)) (node (lf 25684176563) (lf 7048715393062942) (lf 25684176563) (lf 25684176563)) (node (lf 7755433910044820) (lf 34124396640) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 6849983639570135100) (lf 7331015810904100) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 17055249) (lf 5569595485728784) (lf 17055249) (lf 17055249)) (node (lf 17062723127) (lf 11842331105320) (lf 17062723127) (lf 17062723127)) (node (lf 130783) (lf 16383604743228) (lf 130783) (lf 130783)) (node (lf 197927) (lf 8316180115779634) (lf 197927) (lf 197927)))) (node (node (node (lf 43330181) (lf 219519) (lf 43330181) (lf 43330181)) (node (lf 8199099941) (lf 8950593766330384) (lf 8199099941) (lf 8199099941)) (node (lf 60657287) (lf 7190142224722990) (lf 60657287) (lf 60657287)) (node (lf 16806894125) (lf 17615036634124) (lf 16806894125) (lf 16806894125))) (node (node (lf 4866635141830415366) (lf 16514593382430) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 11817489) (lf 12527371054104) (lf 11817489) (lf 11817489)) (node (lf 13040393805) (lf 14594324080704) (lf 13040393805) (lf 13040393805)) (node (lf 65922739) (lf 8596688995374100) (lf 65922739) (lf 65922739))) (node (node (lf 14430743) (lf 14182435036224) (lf 14430743) (lf 14430743)) (node (lf 17068599) (lf 8948808938970142) (lf 17068599) (lf 17068599)) (node (lf 108183) (lf 16385203297294) (lf 108183) (lf 108183)) (node (lf 9024756338244798) (lf 9021514951204900) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 84517) (lf 6132957760207888) (lf 84517) (lf 84517)) (node (lf 25954180767) (lf 13766469128232) (lf 25954180767) (lf 25954180767)) (node (lf 118467) (lf 5780425768183816) (lf 118467) (lf 118467)) (node (lf 207153) (lf 6909080904955960) (lf 207153) (lf 207153)))) (node (node (node (lf 52252295) (lf 14590444349456) (lf 52252295) (lf 52252295)) (node (lf 25412589221) (lf 17474107523088) (lf 25412589221) (lf 25412589221)) (node (lf 54891145) (lf 14591908161582) (lf 54891145) (lf 54891145)) (node (lf 16524543891628) (lf 17617452562444) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 27829026447) (lf 13423696960556) (lf 27829026447) (lf 27829026447)) (node (lf 63794867) (lf 13764328984600) (lf 63794867) (lf 63794867)) (node (lf 15187874321) (lf 14595397822536) (lf 15187874321) (lf 15187874321)) (node (lf 66973367) (lf 9020138414176276) (lf 66973367) (lf 66973367))) (node (node (lf 5047131659050690568) (lf 26886338632) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 48590489) (lf 7191377027829790) (lf 48590489) (lf 48590489)) (node (lf 56994457) (lf 16795915315236) (lf 56994457) (lf 56994457)) (node (lf 34560926401) (lf 8316453383075878) (lf 34560926401) (lf 34560926401))) (node (node (lf 5299825134215644166) (lf 7259544870211600) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17071673) (lf 11980299590700) (lf 17071673) (lf 17071673)) (node (lf 117445) (lf 7330599735944200) (lf 117445) (lf 117445)) (node (lf 214345) (lf 8601229312710712) (lf 214345) (lf 214345)))) (node (node (node (lf 22720877189) (lf 13216056901656) (lf 22720877189) (lf 22720877189)) (node (lf 16539151) (lf 6063277284020248) (lf 16539151) (lf 16539151)) (node (lf 5984586550283113540) (lf 13768348176438) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34288291503) (lf 9018625780370446) (lf 34288291503) (lf 34288291503))) (node (node (lf 4463113) (lf 13424771230766) (lf 4463113) (lf 4463113)) (node (lf 30700069) (lf 20433649688) (lf 30700069) (lf 30700069)) (node (lf 16520780026000) (lf 16520087396428) (lf 16520780026000) (lf 16520780026000)) (node (lf 111289) (lf 6696735035905060) (lf 111289) (lf 111289))) (node (node (lf 57768084) (lf 17482447125582) (lf 57768084) (lf 57768084)) (node (lf 33604335794) (lf 8951420279105566) (lf 33604335794) (lf 33604335794)) (node (lf 17209723299018) (lf 15352407302194) (lf 17209723299018) (lf 17209723299018)) (node (lf 206093) (lf 6486179362923562) (lf 206093) (lf 206093))) (node (node (lf 14963237) (lf 8948669620967440) (lf 14963237) (lf 14963237)) (node (lf 34544647865) (lf 8457466555695148) (lf 34544647865) (lf 34544647865)) (node (lf 64868007) (lf 8317823746088968) (lf 64868007) (lf 64868007)) (node (lf 217431) (lf 8601229849581628) (lf 217431) (lf 217431)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x269c026dea05e0e184423cc9bb64138c6614a8f721b89bde1ee85a61d78d1e3938d09817c15e6e6849a6da46a76eb837a0579b9a81785c235d9c061a9815e6e6835e82a9bb61b8860a6f760ab3d48f3e10f843a2d6800a0ef605f3d48246817815e6e6a0aa1a9c49611b86a582ac15e6e6835e10fa0a9817c15e6e682463d48f3e6eb835e2d683be002a05e82adbb61b8a0a5817c35e11b843940ccd1e32a502f0579b9a0d7861e1909bae0f983b940ac64609285c1409cab62a64f9f35e8f6f37f8a993d5cbba30d4f473518c353c9c0be0f64f233008a993c7c0828244eff0dc815e6e69bde82985d61829bbe701864235da0593bdd04e3bd4edf1de8d093b6c50216945a33cf904a3db85a13b5cbce32b4ecf0c781c116be0fe16b4bab2078baa28788393b2c36e8174917245890a2bf4cbf3b78f1d28bc36e28b4c472f3839f0db839d220cbf20f680ba02f8df23738a99218c82221846f72f98c3512fc0b20f544474138f710f2cbd60e5c36e0e543933bc8151057c15e0e443a33b6902d0dad04a3cf415f0d883660da9bae6ed9bbe057840e6f383a20e384be6f785f217d87d26e09c0635d8456116844a1bb86f60f243a30d89bae057840e6f3836a6ef83666ed836e82a9b8201f83a22f59c061b885f66f7415f0d99bb60db84460578bce1308395111c36a6ef83663c89bb5057c15e8378eca70143930db84460e4846a40c83950e4c4460db83922f383960e784c601f9bde6e0860e17c888270143931118c3a6fd836e6ff815e70183928378eca6ed8bc20e7804a6da813623ea0bd30ec36e0218bda0e743930579c066ff836e30e8c3e3119c026ed8eca82d83926fd80121199b6a248852a23e8cbd3b2c36e12f9bde1839b8201f8a2f2f0839d057dbfe0db8bd60e5839e007804a021807e6da9bf66e08a2e0578c3a30f8c467009bb612f9bde1769bbe35d8be62e74a2f8419bfd057dbfe2e888fa323902a3b58efe05781366ed84be6f785f2220cdea6f344470f884466ef8f261099bce17185ce1748a2e2209bde6e09c066ed846a0e284c683d9b6a6ff8f523d58c463b28ece3db90263d08f9e84185a6323867e2d483ba83b4ed33b48f4540cdb6a2f384aa6ff48830db85ce1749b822209c053c9c4466ef8f26105a07d3e7c8ea23ea0926fd4f2728ba0f928cd0323c94a2f0db85c617385d26f79b8270184be220c07e2f583a1196c82602d895e2fd8881111c36e1119b8201f865a2f083a11a9e0ae6ed465b83e84466e0836e196a05a35d9c0617da10d196ca2e6ed838e11a84466e0824601f83e26949a56187865a83d8f523b28ef23db8f9e84284c66f79b6a17d87d204d9c061698d1e1a982ae09c8a3628c9bf6019815e23aa11732aa1133148c562bf610b28b9bb6196a0f63d48eca3dba10a843c72a6f7610b6ff846a0f885f61f49c06169a10734d8dda702465b6eda07e139865a6fb61030bc8afd28bc4466e084c212f9bde0e386ee1bd844a115845a28b8d7670185f683e60ff3cf904a3db4a2f6f79bee1ee9bfe0dba05a0f29c0617d8e326f3840e1aa9bae13c98a10f2c36e8169bee091807e6949a5628b83ca20a8afe28c8d950f2cb9e01183ca2e7804637082a619c4a2f0dba05a091807e6949a5610386aa191864a1ad9bae09c84f228b92062a68b9e21f8045111c4466eda0aa12f9bde17ca0f982ae0aa6f386e26f7860e70186ba83f4f236da84a282b44473c8861e111a0fe701860283e60ff0db8bd635d83a200585c13c8cf22111c44683ec4266f3444711a843617c86026f79c061319b6a6ff813631184463d48eca3db84160f8a07e3769c0a34d87ea1694f231099bce17c86026f78f2270160f76daa0f304d847610e4f230f8836e2f58d760e8801e01280866da9bf61b5813611d9bee139843a3d48f563b28ece3d08f2283bc4166eb4f230ee8bde2f88f222e79c0223e8c4e6ff60eb0db83a1839c8220218bda21660e320880862f6885d837c36e2f08395836cb22292492f4128f51248c92e2b98921835c8d624960d340aa0cf4018efd832cab6831cb2229060bf111a0be3d460c33be8faf4108fad82fceca3c860bb0db839182dc36e0218bda0e660b34108f3582bc6e26f760ab17c85ce6f786e26ef4f233bc815d32fdb6a6de823207993e532dccb62d98cbd074d06e3c841cf073802207460a76e69bde1819b81828c1462bf4fc340f8fc181fdbae1389bb56e7c18e0c85b8b167856e5585b7f6df9b8a1789b9d6dfc5ea1799b7d22bcb3a81f489f22b889e2a6609f3198d0d31acc6a119609b1c1a0973878e1a2e760932088a362f48861318c36e2f683a1317cc623178afd823cac60ba608b403a0874168fe1820d05a40349c72ce886e23389c6259607f21b896d81ece1639f567f2338919345c7661db967d344cd162dd8d1181dc6be81ccaca0ba606f1198c6a0bbcc6e2bf42db0bb8a720b6606b0a5832d819c5360f7606309f82560af605f01f83a1816c24617060570d78385) (ReplayFast.packedGroup 6 0x36882e20ba971e09980e281697320f6973e3629fc67be86227dd611f8478f922d6a19e3808a72866619f867a11d842c28a8665723276896d466d722465919a0d183520d5961253f93a62b2a109868cdae380571b2d08b323678e5639487321d48cc65c6972e06f8329866cb42866619f2a18a96866c76a0c94f93855974284786ca1ac94fe5c797363e48e8a3b087fe5ce973e3828b0e2ac8d9e2cc834e0ce93a65848b420ca819a067971a5cb87522648e568508b4d3e4e11e5cd86b25c786ca53fa1565d0834e0ce93a65848b423e487321d4832a06697193e4e1565d08b5a84786b286497361b294fe0ce96125cf8e0a5c7827e367867a2cc8e5641d90463e486361da87267f585de80861971829e2d864d73685597423a4973d863c636862d0463e4618736a8da22e7615b0978045847d722847972285697365c8a1860d494fd861d722465919a84283564e9610b2d0828a0c883266e7818284182de03e804684282f5860cd8a5cc6157855a07e5c8617f2cf87860c9617b3848e0e2e761772848e0e36060db282a0d985ccb3e385879e3a1616f0678965290ca0a2c78a4185aca0a2904a3b20f8a39859cb2627388ce24761632ed8cad857ca0a28e501b4079019856caca53f83525cd61572cf97360d1835258494fe0a2a1531e78325853cb3e1eb8cea3a0412b21c8a99049c1260038129336cc163364f472f98bb63d1614b09482665cc8a062a88a29843ccf633f8b9d2d6d73685296122d6a10e5c84b5b2d6a07e5d0610f2d697422cfa10e465919a0d4835653f93a60a29b9e0c8818284182f5852cb5a5d0a10e0d197223ae833a53fa1231b2881982acaca0b860833328e591ddcb421dda0a96fbcaca6fb5b9f0a79b9d3f8c1820c84b5b3f897222d6a11d6edc3c68254f133c48a293e6cfaa3e650571c59bb53f8e1225cc97362a88a068438d8641582f60948a2a852a0823f8614b2d696125cd833a53f86ca843973e3828e9284a971e1d88805851cc5a1196143402a13f41b906984ecb32367873e3954b5b2d6973d84dcb420c986fe0a582a21704b5b84383028489732415a10e5cd8e922818d862a88b5a403905a3f88a2a84cc2520bd4b5b2a88aea3828a062cc8d862d38b5a84c906a41b8fde4148b262888e3623b97292d6cb4246583261bf82960a88b5984ccb321cc878e3958d9e5c761232c8a12184bc2660bf612b2cc8d9e1d58e55849c4622e761238438301847d6120d19735846cd9e1cfa0a5843d19646687265c897360d483460d594fe58493a62b2828a2d09b9e0c98322060a1060b780fa011a10b28586d60936107098825a01150572c5973d3f9d05a4154e3f3f98e3e411905d83ec89a83dcfe24168fb983bcaca1b2a05d82fd0463f960af1e3a0ab0a88325829cb323828e966ed8e56824d056820d05a41c4f133f8905a3c4607f3858da62cf8eba1db8e79817c28a0b85c072f98e756fde0824154cdb3698b3e3018b9e3848cda39d5bef0a482e16f3ca0a3648c5e2e75bbf0a48dbe19a5bb73a59b9b3828e3d6e0c28a0c943872ae8e0101bc06e0e15b7b2ad8b2228f5a532c7883e28f4f530378f3f3cf904a3b84f273198d093c8ce1636f8e79300c3723008f253c6cdaa3c844e74078f19018c062139415f11a8cad018c0626ef815e1729b99139dbce0189bbe0579b9a37a85e670140630189bce0579b9a1399bb61b8a05d1d7cbf26de44e7139a0926f744e781f9bee13986e60579b9a11b80626f383fe0d785fa17f9b82701875e69483863cb904a3d4a0f5695cbc632e5a530579b9a6949a566fd60930189bce05785ee6e6607f0189bce0579b9a1b5a05f17b9bdd6ffcac22a65bf72ec8ba66fd9bfe02089168245c032c9891d6ebcb8632b5b7b02c83dd6dac29281d502f07080ae2a6502b0d0959d3e8cbe63424f9f09c8f372c8830120ec81e23e88393bfc37a2d6cd761704a370de8d7e170489f2ed8ca91a9cae60c045a72da8b8632e44472fa8b9d04ec87201140630579b9a01883e66eb83e2190837a2fc83da02e80be0099a526958f9e17040630de86a6190813a6ed80622fc841a0f6406302c85a66de8d760189c0504ec6a604e84de190837a0579b9a6949a5614785161b89c026fb9bde125844634a9c0a106888104ec6420de813a169841a0f345a7190843b0de8026170413b190837a2de8d760f79c0602c9b7a0189bb61b88efd018c15e6e68bae0d784ea11b813a10e8f5a4108f36018444722787ba3cc844616946a76eb86a681f84f21bb9bed1a9c15e6e6835e1a9904a3cba05e28d8063018838528dc15e6e68bae37a9c05227c37a0579b9a0d7870e125860a7018d7640a889e6ff8ba60e1a0a6012806e81682466fd8a3681d8271227c37a35d902a0579b9a0d79a526958bc61d783868298bb28169bf619288220208a36227885d1d7c15e6e680630189b691a9dbae1d786a52d4c13207981511d7cfa23d48f3e0579b9a0d7861e40b863e0ed8bde2d48b5a2f89bee000800a)) (q (ReplayFast.packedGroup 6 0x83c43b71da8d150d8c3620ed48370dca0650efc3620ef43bb0d883b9110c366110443f0d9843d207c81e20d493f2cb893d28aca0628a4a232818a212d3cb2a2d34e572cc8e550c6cb360c64e5b2cc8e59394cb323944e632cc8e61251cb2e251493b2cb8939250cb2e2504f873ea8f853ffd01e4004eeb4108ee93ccd04e3cc4fcf40f8fcd3fed0463fe4fcb4168fc93e9cfa640d4fb33e98fb13cad0063ca4f0b4018f093bbd0063bb4f074128f052d7d0222d74a633ff8a613fecffa29850034008a615cbcb2a5cb5b7b35d824a19185c128ecab62c78a39397cb323974dbb2cf8db96c7cac6875506f1af9bed2eaca0a6de406b01a8ba91d7c3721d744bf0dc84bd41acb426e74c6b0dd8c693e2cb3e81e48532088851217c8222174d832848d81093ca16093439b0db83990f6c3720f643df0dc83dd0f5c3720f543d30dc83d10f3c3720f34a4b2828a4928fca0a28f4a472828a45239c82a23948572088855216c82221649672ce8965119c376119496b2ce8969258cb3a258496f2ce896d25ccb3a25c4e872cf8e8539dcb3e39d4e7f2cf8e7d170c37a1704f170dea0590c8cb420c84e7b2cf8e793a0cb3e3a04f132d0a0692d1c04684182860b7432b042823d0c9d52e2d697fa888833a0d3963a4f7832a0c98b4a2d18f165f286923c44f17701a2353c4cb5a30997ea0358b426e791c65f28f1229c832206697ae0f383aa7a882266e94f136008e8a2ac8e9287a98065fd8da62818e02361a0620958f110c9c32a54b97fa0ce963a0d393de2d6869e2d09b9e54b8b5a0c98c265fa80d66c743272d097fa2ac8b2a3ad98026018b0e3828f165f282a20c983221cc87a206797ae5fc8cd2396906a41b900a2d3898a87d97e93c5ceb6601980238297fa2c38ab22ca827e3e2906e3c3900a2d38c265fa80d6267a22d220c2520be432b5fe97fe0ca8ea6600432b54b8b5a1a797fa54b834e4f7833a58e8b426e78b5a3c597ca22097ea035832a6c7dbd6048807201ea20288aa1b67ea48835fe833a58e834e4f78f165ffa1b22d09b9e2d691c62209fba2788c0e22f83da6f5a23e60048835fe833a58e8f165f28b5a22083293c5d7fe2d08b5a0a883261e8a1c50cad7fa0ce963a0d393de09f98025fe97fe86c8b422ac8b2a2c38ec62d390124118f160af825288a97ee32d8c7a7eb9bd2089a1ca0ca48835fe834e4f7833a58e9802031a2425fb97fe2d08b5a4718c7a3b18cb66c79c06220a23d890c9e208f623f5ff97ee32d8c7a0fd9ea588ec2a21e8832f2d0832d88dd8063a4980188cc9da27997f25fb886a20c889588bd7ee0af825288a62235fe952e0ce963a82b86d13e2d06a3e28b4209f8d9e395a1761cca2225eb622b2c982f9889d7fe6009dca27897ee32d8c7a77461c326a8c7a81061b3264a1c286c62230668329887c072048a21b0098271885c8ce24962130ce9639883c19a882c796881cb420ca5c072cf82a21ea832536ecdba70162032c8826e0be61ff2a582e187ecb3a21b8a9987dce4e3098ec587cc2da031889987bc6021849e3187acaba47191ca3a48ea660197fe3698e023638cd93f8cb423f848a32288a99879cfee41961e32f08c35877c3aa7b161db83d8891063c18206380453efd0463ef61d70a2810a0b761d325e982d873d06e2cc906a395616f2d0886e275a16d872c7ae871c56a5eb61c306797f186fcfd23ed4a272818a2586ecda638061b75fb88325fd61b326a89b626497ee5fa89c65fc61af2ed8b9d86ac10a27a82393c8cb3e3c861a72a482dd3fbd01e3fb4fd341b8fd1867c59616493f5851c37685161771d4a149295e176336463b2958a5218e4a3b2828a39694ca0a694618329c8a963805b831e78b3e6e061572d09b81854cb420c9614b0ea863984bc9d222b46672338afd198c6622a58665849c2660a48abe0b860cb2ba86fd82bcb4282b4f231e48f21831c10a823608303e80e20116077282a0c95d0ca0620c8a215cfce0a84a573b41b8f895cdcb2284b4cf733d97295ccc86a3fdd06e3fd8a615cacdb236e8b9d5c9cb3e85f87862a58e795c7ca0a831571b41e8fdb40f8fd9584cb428544b5b2d6973553fe09684953a72cc875a820519b1d88f931c988052d6cb5a466973e2c38ec25ce8e8a3e4a1565d08b325c6971e1dd96120ce834253f93a60a4a0766fb810a09997265cc972e362901282fa1495c6cb5a466973e2c3a1565d08e0a3b0973a3a28b3286096125c6972a41a8ac241b9726402972d860cb5a466973e2c3a1565d08e0a3b0973a3a28f922cc833a0d0a12a53f93a641a906e3f7900a5cb9726042a1820b6572f2ab89b62d3572b2d6919a5cf8b0e85597423828ec25ce8e8a2cc971a41a906e3f7900a86794fe2ac834e2d393a626489b626a972e5c9972a06789c5867d73e2c38f920a282e2860c266860a149864ca122bf61271e286fe1c085be849611f2fc8c35465c1a60114b5b847961286497363e48b5a465833a0d094fe4e98aca3808a9636b8daa) (ReplayFast.packedGroup 6 0x9c631f02088618c6cd9e8c5ce5e8508b4d2fbcb1228a4beb2fb8bea2a663132c18a298c1caa22aa8aa656e62ef57ea3065c061978bba3128659f598c4c5de1799e5d8bbde8a8bba0098c3c9aa873e1ce2d3630b55f968e0cc94353e6cf9a3fc63070cc94b5289c83228963038799b998bfc33a5a662fb35e8f158bdcd763c54c6b1bf8c6a1be62f300484658bbc5d67dd62eb1d9a2e711287018b8cb260c062df1168b9d420cf9a4204f833fb8f818b6cd9e863e18e41d4bab04486b60a4a08d211c84609b8ba98b5ccea3a061cf87390098b4cbf20f762cf16f8d95046c01204662cb1dc8809868c6b286857cb2a997c98b1c13e01162c330c8a013b5cc5a3b562bf26b89ba60262bb33a8f898adcce625862b32f9a1798abcc4e2e762ab3aea1b9600cdbe33e98018a9ce161bf62a32c983058a7c5363436277830881d118c4621c058072c98afd600c77a85e8e795ffccfa33c8b9d5fecbca21657f706a83215fcc8d624a432b0a3811d03fc32a03f97ef099a0655face163a157af21b896158ec2920ba53df14aa09d472c10a0b6432b0ca9801471cda2360432b5fb825289d8e8a5ff832a5fa97fa5fd8b062a88e926018da63628a2a3f78fd23858e7633991c626297f1471c0fe47191ca3308ce633a97f25eb886a251817605c963a89b93dd8a6ca6e2a582dd8a4cbd221757ef89d8e8a5ff832a5fa97fa5fd8b062a898023a498063698d8a88a97ee26788322888fde3f4a2928a5ce1639d62933308ce65fca27f21a972189dc32a5fea27689f98018a3cb062a8899e20ca1d98a2c196011627f09497ea5fd8b062a880fe89f8a2a821900e2d3897626e898a26793de5fc97ee098a2872c9a166233a2832178bca249627f36297f589ec1a606c804520dc0b220d62770ca97ea5fe97f62c18aa2600a22a5fba26b26788322d3900e821a26959fc9ca59f62731b381060b6626f0a28fe241aa105818cda639d57ff5fe832a5fa97fe6008ea65fd8b065cb900e8218aa289a883281897ed89acd8a28860635fd8b062a89802818a229899c5be36062633678e55897cc222e7625b2f68861895c28a0c8432b3098329894ca960ba624f3f69015892c28a0ba62378258afd0cad7f65fe97fe0ca93de2708b062a898023a98b4e403a0863f9a06288a97ee31ea236891ce4a1c382f588fc28e2d16237362980188ce13e3f48e0a3318e5229689450cac0fe042832a88bc97608f432b5ff98023a980fe0428b062a88b4e403a086818832a0b697ee32d8c7a37a8df6362a051818c252818432b278832983ecbe6343552f20c8b1283e8a2503fc0fe4f7952e0d397f9889c27e1a182bd888e1e638d62133628e3587dc1b60c861ef2a5a15187acb16095a061875cc323088859872c79e86cce1639e412b02b812983dce0a3944cdf2b58e51236c8da337896181ec072046489b2268c5f83d8a21256cc5e25688e581ac86e2595b87235891d2cac86a24f48d301e88550c9cbc632b42a72348afd0a6c2a60a640ff2ca89760c9952e5fe80fe5fb899e25f97ea5fc810e6e1823903fc32681e97fa2ca897647191ca86c97ea26297f208f80e603fa06986cc3262ca8976043823d856e08a288607b54b97fa2ca97fe86ca21181ac8ce2c9a16624982360be8c9e062a15a2175b87067a2115c6d71a24e57cb20c8a263c3c8fe3f38fe92cad52e5fe833a58e8b2a6e182260c882a25f2a20681e80c681a97fa60087322ac86861e782be6018f0e3828e92367a1cd6e1e06a54b97fa0ce963a41a8ab22ca832647191ca600a1ca6e1a1d65fd826e09780460608229875d7ee5fea1ea30aa0f330c89ed6e1d52e2ca97fa0ce963a81aa1ca5fb98022c38ab20c9a0665fda1ea5fca1d60ae9b8627aa0f25fa8fba20c9bd16e1d7ee60097fe32d8c7a6e161eb2c389d627697ea5ff88323a9a1db8718a25875c93230a97ee60097fa5ff8cb627b8c7a3a9a22676a8de23629dcd872d8022c38ab247191ca27997fe3a98b4e403a086872a0625fd61cb2c9830288a906a2d08a0a09b825e01188d60608afe1b7a20581ad52e094a06681a61c7821a1b74038b4d867cb1220ca1da28961770a58045395ce0a39560f327aa2325fa607b09d827a0c8963981bcbd2216606b09597f52cad7fa54b833a58e906a47191ca2ca97f6880a06609780460608235819cb220be605b0a5824d2cad7fa54b833a58e906a0c991c6472a05a08f80fe04397ea08d819e06097f2011886a0a58a066008b0e2ac8b2a82b961236297ca6018a2a09f8d9e3fd8fdd818cd8a28a605b095952d6fbcc5e3435bd38218a256f3cbbe2165b9f0f08671318c08631857232328939416c082216504f2338965412ccca1d48e5d411c9062bf504338293a540fc07201e8a3d02ac0aa2a6429b0a680453f1c98231e88fe24e8fd23f150373639bcd40ac37681b5023367a175336ceb6336501f0cc9029401caaa8185003183a1ed3eac57a8674d172ce972101bcbb201b483b2e888390d9c366))) (q (q (ReplayFast.packedGroup 6 0x2c98cae963c72e0c0658b362a221961c82220a8929960dd9a76b85ca758657f342897195ec166031822995de576431833244665770ce834242265733338cc648c656f27aa56512cc37e12284b211f656b11b849e7c452cf1b188194acd2ce25f899e4ac52cf4b3898a4aa63eb2afa3e9405cfce405656720888260428ac6230634b276a349905cac69056543726847a71a634b20a88268ad478727a81150aae5423a68eb23a98b9e3a2929e1e1933a0aaa34a0be42ab2cf882236982aa955caba2c88a3d0aad18a36582aa2b2833a44a42ab95582a9958caba28f42ab2838042209802e2a68e021b282a91e1ce9a3a98d1e3a28785957caca283882636b82922a647872e7801e010933a369a55e099912a0d3833a434918a1e18e82881a432067a3a1957cd9609c86ca2b2a1b9956c6ca82a65571ac8e01954c34242b654f0ce9159950cb9e950928e3aa931d952c33645e65439508b9d951c76620465434c78e8e81f932594fd27620c928594ec18a237896594dceb681865339088caa3148e7594bcaa22d362232c5a22228a652b0f0878a19c613b3a5a139897c79a86c4e4b304a25d38ece3a2b38e4990ec13e319a439949ce8a2066523552a51f0ce9865946d77258687565d46517515995a944c9a6650650f0d09351942e4c245665070d0833a4dc5a7f0c59a7d940c00e00481d5489d22648a8b9d93fd99293ed6b60ce95a593dc37a0dd870593ccd822e764ef0cd951593ac35253464e70cd964d938c3360d19541937c64e936cbf20f464d76198ea261d51ab46b91aa82064d330a8ec5933cbc210a80760e664bb107a4b96a9ceee3ce5a436908ea268d5a4f69384026a964cb22f811d931c77220164c30ce910192fcbf20f65acf5aa88325a75a8b92f9a8a0ff9acd92fc3f20f99a9d92ecbf292dc0a60f664b366483425ad64af2fe83d192ac0b20f358db6368e923a398c9929d89205b9405928cc3e323649f1d2875661e649b3ab8e9663464976268e92629649301c811d91fcbf291f648f02983d5919c0a60f35a7b2fc83d5691cb3a07682020849a4669e8d5e919648b0778092036648722189ed920caae64f647f0f5802e2e7647b833815191dc09691564732fe83d50eec6260ee646f3ac8e9e3aa9a3d91ac09e075646722f89fd918cc4a110645f026850e915645b2f98b3a2cf8c4e3518d05915cbe20ef6453347a421533e45258894ce0d39375914e4520ce83424d0645354583324f1644f2fe84bd297c0b2075463317c85fa796462f18c8a5e18b644b2b08aca048644704f851a11960c3019881e8308155910c056815629f3138bfa35389528a7643f22aa0e590ec52a119643704d84e21105d8790d9d861819e1190dc5da1759d4d90cc77e683642f3348e5990ac86a262893d769ccce2648941764c33a0d19599756dd5a7699e3e1789f3966ed9ba66c898a6775d5b7569d9217e9e21756c5ca1739d59197c65e17e85ce789465f79085e27cf424b092865e17059a726a99a5909c98226399ad669c99226d99a566ec97e26799b9908cc4e32a641f0898a01870cea68704ce302882c212b491b3388876258484b2c788ce2728c9e2128919906c8b62ef807a217641704282de3068a9221888c1904caae2628b4d903caae902cb0e2d364072648cc69008e522948a5a2d3a24e24e640341e907e3f6901a24e8a4e2d363ff2ab89b687363fb01e8bbe22d88598fdcc5a2f384c232c63f30d094d98fbc4c28f063eb0998a3d77ede1a0c59ce512bc072048448b12284ae71b848671244af1249df9122dcb279584827c7447f11f848a12b9e0511fdc7611f9c55546d51a0ce96258f9c51e0f463e3794849a72b5dfb12d9df98f7c47672063db782847a7a063d771684aa7a063d31799dd58f3dc5e12a9e857e8dfa21729e6d77cddf211e846e7895df37c0849e77c5d9b8f39d9a78a86027525d9b17f85fa76663cf7d19d861849e118f2c47611b9c418f1dc661269df18f0cbce0e548372fe88358efe3be26b89c257463bf4da89aa4d663bb02080458edcb0a2d363b32c289aa2d363af2c2899e2d363ab06d81aa01163a701f808628f63a32df8b8a343639f2d98d0d8e6cb2285763972c8a3418e4cad624e51978daa066854a20609b829e465638f2ba87018e2cf1a0f7638727f8ab627e5a5323780452adcab6694430b2c8826e0c2571b334886a232971a398418f8da818e88163835ca8e818dfc186064804539fe17a33dce7a33d8e7d8dec726204637704382398dcc76a204636f27a96d18dac296854636717786358d8c9ea08f635f0a5a1998d6c44a13463573f4897e8d4c8ca25061770a7a175683c19a88158c76838cce631634f29ca17d8d2caea5c957332cb97318d1c1be88163431c982fd3e0c34e4e7461728a8f82185633f3228e418cee33a11b849a1259c6d8cee33a70f84a277e633b11d8472712633711b849a71e633309082a9886c00e886632f01fa32b2f5a0e98c9d6025c2833252f63230048032) (ReplayFast.packedGroup 6 0x2476783155858650662d304182ea10c828e8b4677f27989219decb6e0116777279823597cc8ce27389254aecfe64ae4fab3eaa5f297b93c95f8cc8a31e97e19dccc7e38e676f02c81c189fc97a89f5b8b6e2934a15c93699dac33657f676733aa7319d8e7623398cea62e67636848d02632675f20c99159d6c5925e4503f40f82e59d5c72a0c1675336f87925fa674f2f288519d2c72a0bd674721b89d696f674315e93c58cfcb1a1c6a33d9cfced23be62bb1e6a2b99ceca5a5c8413b2098139982c71a982673731c8e399cccdbe1e98e859cbcc7a38d672b0958e3d9c9c46e79760a382890299c8c74a1ce99259c7e71e15c858a5ef671f6328556618671b9c698ca16597499c6c56215c97919c5caea0c167135d285562d6670f1d28742634670b1d0873a62167071e2854d9c0c9d622b65fb260817697e66ff0cd957d9bede8a77585e27dd66f708f895208a66f393880fd9bbc33657e66eb0cd96019b9df8e1819e45761dd8678c9f361789da174ec1f674e66e30f788762fe89719a7cb629a766df1d7843195fcb7e2098b8a20aa57d9b6d9261d398d19b5c29219c62d71e0a2d58d8c10a8d866d354480d24d8625b021a2599b3c85602082f59b2cbbe21466c73538e759b0c07e0e766bf01fa6519aec87a2a666b70f383d202e8f199acc36e0dd84c99abc72e32d5bcf2299bcd9aace161c066a72f28c5632a66a33168ca99a7cb7632a669b01f82719a5c09e045465f1979daa75785ca765669315d98859a3d36615d955d9a2cb6a2e18ca99a1c8ca25f8cd29a0e402397667f0d3938199ec97e8ed66773bf8705994cbce83a4ebf1c98ebe994628b062a28999ccebe205666f115870199acc8a1c78e39999c33250466632f5839d981cd6208d607781da605997df261259e0d996cb222bf66570cc94b925accee0688969150c44a15066531db8811993c99e26b9355992d05284f973d991c72e0bd4c9b3268b9d990c34e4e8542726789ae509663f0d3937d98ec76e86c6637322814e240663389b9b1d98bc97e65c662b334a401989c19e0c866230d39439987ce0a873661b66396b20ce95a1985cbca8c7653b21ba539984c0a6047615b26788328568b4d983cb3e385a0a21c0660b3228e39981e0e629254772679475968cd866d3cabe96846ab1aa919969fda7e6d366031ca830197fc572162952597eccce8d465f7003801207065f33ea85862d665ef165858a2d665eb84fa129979c25e09b8045978c79a385a2e71caa2e5977c8262838a9988fe3ea2afa06e9684a7329ca23d976dce21799c8d975dfaa7f088fa72863db8f6849e11b9f2987fca6e87f40c30a380c1974c8de05265cf70c849e70765cb0de837219b61a729aa1a5971c7e61f69f91970c7e61f187da7de65bf230a5bb2ef886196dc3460d5939d96ce5b20cf83565bc65b34e483465294c5f26c89aa2609499224cc5e2245263499926284165af0a481061ad82e96e7c7a636f82921ad9b9d96ad14e4548045969c28e03c82dd968c2665c7659f1e5a15181ac1a2275a06936ccdbe36c85c1964c1a2340896d1e8c2a21e8a1518ddc9ea8dd4a272c48a2594bc29e0908045927cb820dc83762e38d06150643790d833e91fc3464d9643753b83564cf642b06480e608a64270dca47d691c1e669164073a6a40588cce8e88c495b2b9895954bcaa654b619f2a9a19d8f9c75a927639311da43566ed9a666e62eb264a425412cd9e41242970a5832118cc60218c61eb1c8a2e9410ce8e410501f0cf901d401c6864015f532cf9f5184ecb0694b5fe7382a1396e1cbfa8f94d7f2c99b850d7caaa87a406f0d7806d20ec06620e4d7b35e8b862de8d0e35f8e857e9ccc68e48e59694c96e25a887a6945027282902524ec98a21a89397dfca0a2c88afe256c1422564fc72328b1a3f15f67232a4297d4ca0e2098aca3698a997d3df8672488fa7df46c31c986c27d0cec220646c31c9a2e21b088228fa801e2db839e2e48d962e28caa13691ce7a5e59e7a585f61829e417a5df867ff85fe79546c31c988228fa8b922db8d969658b8a0108b7e00b81066da881a20185c23b0876634283de0c08b269649e967f986c21749f86724a5a27df46c37d49f4e34986c24cb5e972df88228fa8b922db8d969658b8a3429fa67d985f67a59f3e7d084fa34992217e9c5de1719fa57f9c8227f99cba9689ffd7d9c8227d99c8a9689f6d7e9c8228fa8b922db8d967ef9fa6727a5a31b088fa4b951cf47391ee4b98c824cb659f7ef9e8217b9ffd8e6c10630d6247208882a2c989e62474e3f3628e3e28a53071b288054aecb1a89152ab2aea3991b0e586473872e0bd825213688220078b6e8faa59e0e786c2041880620687323a29b6a30c83022c092ba4b792e24bb92424aa8e0a367a3fd4aecc7a4c593068a392b9473d1ce31e8c8a47951cf4b88c7e47365872c9a585967c01e2db872e136839e1b0a59b1db88058facb228fa65971b28aca8aa658b2a8a589964cb8a2db8caa)) (q (ReplayFast.packedGroup 6 0x3828d9e1b290c242f8ec252aa3fea06946e4fb80f284184560c08aea2c98706134a68a3c55487529a93a51490c242f82aea54a962a59a32252b833a4e4876aa31a1528d78b26832a52e17094863bf807ea5a8ec252aa68a31e8df67a5696ba4ea37251469670bda963a4e87265146953a54a0ae4e4695f1df8811a56c77e20162ab3ae8e828aa8e7a33f8bba85e69571dc8815a54c33a529694f3a494ada52ccd2232a40290b693ba4ea5b252983524d8a9470a2a59d0a9c2a62e7694302f83d5336ccda383a535a4ed40ea4e94aa1588c2a4f0693f2509009a4ed4a696c83524d8828a967857250369371e3a155823c7961bf40f30a380f282369333278b9da4bc2a2854692b1d98465a0ac51a2fc84bd9b4e82a66399963a399915dee6d25de80d6032946d9b4e6d256d69272ef885da48c46a32c4b772dd8c35a47ceae618691b3298921944cc020f680ba2a664a3944945512ec4c2933448f0b382f5122c022004811511fc48a11f84ba1239c3d793cb4a5155aa779383e67ad4d23348a4a13d8c05a6a980dd3d3cf4e3d883bf0ef800a11063471dfa3457e9e13e3f48cc625083167e9488382188810cac2e20ca82d98e5c2668e56917512938e0d19489a44e91217e85e27d2691376c85ca767690f03f834a0d493f1943e436537a50e567690ba42a90e75985da78b690f18185d6767690b7979dbe1789f5900cc02600c81c9a41c012a4168d31d9a8d1a41c13ea195aa76a9806da35cccaa2e67139c4856215e97bda18cc46134a0b99ded01a84e617f0a2a17d7b6c36e9de839d6fcdeda0fd83e66fc9e6e7d5c07628b48832208a25210cb2621041df024804e07780dd7d1e8d6a1843bb0fc83b978ae90678a9f5617b9f45a41e90679685ca7e3690717185d679169035a6834251068ff0ba8a7e2a28afda3ec3424fd68f70d09181a3ce83e6c168ef09882f5250cfd284f8941a3ae1560bf87f6817659384f8fd2334a59239468e73168c521c068e32b28e01958e56236568df02684f60ef68db75385ea79168d712784961269cb1a18e8d6129a861a35dc561289e55a34c72220168cf3678ea287368cb2828a1236568c71c98301250c9462508a5a33768c32a48321a2fc6ae83168bb1d483aa7b4440f193840da2dc4c2994440f14b840e0f368b302b80b62a682d62aea219a2bc1daa03994226f998d768dda276b860a75368ab362a8a738f8a5282968a331b8465a27c33a549689b0d180fda25c19e5ed68936288ea6627688f63c8ea663d688b48da5cb0a48dae97268873a498f5972c6be9725a33a218ea23ab9a31a21d9863a49989674d9d23a48eae65366a702ba3318c4caa28c44a3f2a88a3d899cdb6899490b242a6a5289caa628965a72b1a5a546ac10646a63ff3a6a3fd5c6c97a5c6489b2a9889984de7be84d62d73698eba8b5688335d8d958b2c6b28b2687fa1f8ea23ac94c5a1fd4623a69459a1ecd66356892168ada2a3ac9985a08e82258359d36528ea267468771a6868663d68731e697e9a1bccea94d686b2f58d95a19c4d231184c9a06c71ea06686312a9c49a17cd8a9dc685b2c38aa238f6857010801e09c669b091a6995ded3c20339779a14cbc23b2684f1b58671a12cbc6365684738d85f639068433828e41705c202705683f2858a121705fa73978a5a7e9683b30a86d1a0dceb63c868333758a99a0bc45e052682ba0a99a23a9999da0ace9a3a49999a09ce9256968233a68e9258167f71a490219f9e7f69f999459fdc9b69fd681f2738231a06cc7e3904a432ae8a419cec75a90b659325fa73994ec9d69644c1b275a539302cc1a3026767385a765302cc0a2e768172c38e41a03e80e51189c2651681324a892223389fd124de0e7a1849271766c7358a6c5a03c9ba26d9459a02cb0e6e6652b1ada52928fcb06288458716185922d6484b2828b3a23389ca21246672ce8665213c84e28f567f0338061246cb3a246a191236cd7e070484327288ce2468b3a21b88da8648c9e210967d864cb9e825a1911decdbe1de8e818adc8ce272a2b5a01c9da8ad45bb21ba7b1093c5ba09367e726da7e5a00e24e90467ff8df82299fec18684167f7264993921dc8762a666872c2a6859fcc382792662f09982d9894c9aa98b4a6f29ba2519fbc75a62667eb26d89aa64d67e726299719f8cbca21867df0ce958d292e0ba30e826e29267070f0a70597fc83257a60ff97f956215595450d8c5aa83f83619f6cfa63d367d701fa0b98a1c9ce8a167d327581d59f3e74606289c59f2c22a08f816625d893d9f1c3f691d67c397b857a5e4659321ba5919efc37a0dd86f99eec07e99867b70cd95b99ecc1a233b8d1588dcca6136484b212891a88d67af21a897a22567ab02c83d9852c2821d3a1499e9cbca2f1a15d413c9ce413635325f81768d467a30ce95919e7cb7632b679b1c9a2e19e5cb1638f67931de88159e3d01a904678b31c84aa95067731c7a7719cacb169ca491f278883e247678711284c98a0e282) (ReplayFast.packedGroup 6 0x9a1984947ad81e595a6f247a93fa0d59865607d86647aa2a94d8cec24d851eb61991ea607a9ee03f87821b297ee61691ee9e6983547bc99e92451eba7b80fe1b28782619a9ee03f8ac6042aa0209491ea5fb985aa81a9fe59591eea5ea7ce6128c2661b899284e900a403a0868c48d869659fa661d6a0b1ab9639a80c10aa7baa0203f6a07042a9ee03f8262a80c6ca0b669ffa7b80fe0a291ee47aa26e95669ef61991ee47aa9ee61da9fe595828a883a972a4da6265f198365f9984a3679259a7fc34661969ef6199b82a7b69fb2ae971da79c11298869c71eb9a0d882c1be88269b331ea04d9f2e7ae031a7c9a6ae9c623482d9a53e3a68ca48932a9883225e886a22462bf8af93e626793e1a47cdae2a642ef0bb87099fdc9da25866f384280fd99cc28e0ba47731dca48d98ee63a7a883e678f663b0ff83f277964e71da8815935c27e9fd47831e0a4d603fa4e63a2a3bb1c988196e9dba60f99b918d3c34e4f562d704ca94d8acc33a54f60c721e80c133ac10a83180f20b682868ee47831e0a07e03fa91e47a91ee3368c2a33a8b5a15897c58aac3424fe61ef0cc964d1e0e9e61e0a9fa30a8b5a369a63a5ef5583821a311479d7ee3654f8b3698f8a8ac8e791e0e4e687b95823a98eae03f8782369a2d62b291e2479a2a9560e1ee47691de5608cea336558347791daa4780fe369958187be4e687b8ea63ab80fe99c80fe1e0a4e655191e24798da68aaa34ea6c61ef9398e8a87ba91e03f878220561ef87ba6f259361ef3a287ae87ba14d9bce2d69bc64e73a2a9aa369a25ea6aa4e65ef97c6a7eceaea7869f72cfa4ae9ad8afa81864e7a6a8da69398b5a98ece8a98ea9f315880fda7bc34659569eb3a2990da79e91ea78e07e03f69df2ba8301a76c53292b69d7193a4ada74c07209c69c70208855a6ae9aa93580fda6bc33a54a69aba7186caa6a954e3a49549a6ae9c6a74a9aea71a9d23a4a9a9a74ce8aa73c76a8de484b2c78849a71d86661aa4e63a2a9c6a72c72695169c71ac97de1b2954209f8b5a5efa7f63e3a0860d79852a70cb22a3151971df9195a6fc2d60b18a99a6ee4aa88149d327497ad292c3ca29269b70cd80fda6ac33a595691fa4798663ac986da47ceaaa4764e73a2a9aa939990da6ae4d6a6a69b3618833a59464e71b186ce03fa9b2939835261964e71b180fe1b3a4d6a6c8eae1b180fe1e7a4e5935e4d63ab8e9661a69b303f954a3ab9541874e9b2262a1d1a6cd81625f9809a6bc33a59669ab1b180fda69cbb63518cada68d89e6328eae63542cb02882ca045699f01e97f9a66cb862f18d962c8a111a65c8f25196993041a62194ac29294a607b81e82f9644d912289623b066a239a63e1762a6698b36b8aca3d5cf5638066232b2a6219f2c86a232a7c9a61c10608a66731e0a671a4fc28a7d46637232a635a3ae93e84e66231b382e9295cda629561b739589ae41da1ce862863964be08628f592b2c882662afa8e9647c0c62b282dd646e412334900a3f4a13e337ccde24e59133f78fd289f590f369a1b1640ce0239286d163ccda687256933348e61560c7821b28aca8aa543b12a9be1496cea21d1a685495d25664a4e3f2c58aa638f5257647992e64498f2495925a2c383460d483565a4958250ea632a5c97ee640990e6468aae89a592f64498f23ab991d644e1b656097265a4833a647572786d9582647876a6448e8a64a8e9264b97263e28e12988a20690c819e83e591386d9582647a6221c9876a881a1b6560991e2aca2e20678f3664399126468b0a25f8b4e64a900ea60e0860d769772b0a1f9a52cb0a25fa94986de10a5a4a1b650e834264765bf2c9a58d86de79a64786ca2b2a8c62c8992a6468d8aa5d991a2a8990e2c2a15a640810a83191ca2a482520988bee96fa08625da1b5a5fc28682a697b29c82e9a5dd92a3a4a07e64b69732c9a26e0be696f2c9a601a5ae38e0c069670de837219869633a68e8e5e56953385879e1c0694f07f81510efcbe2312850a0ef693b8019f261429ec59e7d4563a494619b9cdae1af8aca3808bbaa20652f89e85228da61f70a3a1f5924c8322a98b122d3a28e40482523efa1f18b3c5ca7db61a3029a491852c2529e560a309882f93eacfaa03fa0a25da858e4ec60a315f85825165f370a380a9768cb629e75bff30d8dae6ff43eb7e49e5e0fa9ec552ccaa688854af9ad9ec552acbe631382a9529ce8e633500376890029b954871829e11177c5de78a546f51b85d217f9e1551bde321799f35514c7623c5543325781cd503c6ea8284cd713e8cd54fbcfd284f97222968e514f0c29219a53931ab919942fd4a6a4e945281f94b2a5390bd4d8cdae1d886ca0a4866a2b2a1a22eea2cd42fe93a51487260bda93a51494864d886ca466a93a51494864d8872684293921b2a07e52c9432367875652ba26241da18a42f880e1d9940e43092ce4f050c31a0a14942fd432a4e945281f94b21c994864d894ae84293921d5a26241c8fe65298b0e)))) (q (q (q (ReplayFast.packedGroup 6 0x458918a4648e923828e51152dd9a15283424648fcf3698eb68a54d4b03fa5e24a9454b35283423828e922658b8a2db91623948cd2452854a4508cba322814e7064d4b265816e9249162462a8d62c291923a48e0a3528e52330854a450a636322814e3f39cda4188ec28cf9159394cb0a232a4024fb8e524028a522d34d4b05b918a3a4a4922658b8a2db8cba352854b112854a1d99d11352cd4e35281e673450b742d89fa00b803a07190ba42689962e28b6e32a9d3274ba8f60d0a1eb4588c7a4625d3305b9d130d5915942dc9fa00b803a07190ba4268b8a2dfa07e34190b605b91624609a7f46490cb425918942dcb6e2e28caa2659d2e74c8d26a3d50b32be909a42c90b68429d1142dcafa42c929e2be835642650b342c909a42ea5960d38356448910a440909681f913142cd09a00e802e42c834e0d5a58244050b300e802e1da8726881a8da072509b8aa90b642690ca42ca07e4368ec242e897e208909295d90d21c9a3ea3a48e0a95190be84e909e9649009601c6c60f650b342ba2aa7b4509b42e90b64349096436a07e42ba2327b450972c288ca382a4052bed80689190d2891a8e62be9ed242b4afb2c3a246a39909242ea07e4368e92382a446429876242c900a403a13e3f9a73a427a5760a4a55e2098dae2b28afa81f90da382801e2dba52a87a90960e7909aa0683824328ec26b150b389190da00b803aa3981c642490ba2e28b7e904833a42c908a309a55e34190ca3319a7d911ce922c388225cf907e406833a904908a42c8c268faa44684e90bda39e2468aad0d288cc03a00ba5822c390ba00e802e8aa908a42b8ab281f876a436a2061c98e9205981caa36a4464328b4e88c9009601e24600e802e0d0834e0d598064389102a5b876a1c990ea88181caa36858e44868db3b0a95d601e24600e802e601a5824565807a5b88228fa98062c9a10a8d0919245b9142094918a3a48e0a1c7a859337cd9e33768d73698eb6897649305ba491a33ccc63678e51337ccc6337685730992219f3cda689767cb4628eae456525f4978e9249966f3369a1ca8e8a171961e5863a88eae4ce65874a78e924a961cb3698eb687262472e28b6e891a586a5b8cad601ce162cf882a2839805965c03a00ba583895a946072654b403a679948d31e4b9a94a4ce651f109a6c1924c17245262ab0d4a2a9911c99626490c98aac35642261bf0cd9119856c352448614f7a19cda1209f2d7d4e2464425ed30d18356424419b066a2557a4c3464585e47279a91977fc7328555daf0d3928d766c34246257271dd972575bcaa285644b30f784b1744c34e44a5d0775b9d9a17485e6a365c732c6931d700c6b2a554623262a8e912cdd06744862273d447f12c847d521dc7277f847671352ff78a92fa521946d4bede2a17d946d4bdc33e43152f31a591ad49fcd8a846524b0d590bd469c35295251673698eb685351132aa87169ca50bb42e9112469927e0d492f542ed2f6469927e42e92fe7d4828a45950bb4be8aca469927e42e924a36b9ed245950bb38288228fa92f22c18aa2469927e20a873ea33835625d90ba7009e91459c3464595d6f766a58217385e279151a7469924a1aca9c24bd9d6ea1586c21dd9dad75bd1a64929d6e41b91117acc42a7d55d6f2db8b92a708d964bc92fa362801e0959d6e758a64683a5daf7ac916575bd1a649286b2a7092f24be8d8a2db8b92365825676b85ee1c99db9469e9c24bc801e2e480422df8b6e00b861e86f911209c82562aa86864be8d96362835e76b8ff21b18cbe46983da0e7a22675b83ee75861bf1b2803a00b92f61b0a1be459828a85583221df81c986fc33a0d091121b090b97b5cdae7b4cb420a8a5dd7b3c25241b5eb30d090b97a7c6ca1b05e9325da5664ac4afb2be8af22a64beb2b78ae22fa5c73126846e71c5de3316a44571ac7261be58a765e8cce6295bf32db8b8a32a4c9b3288c996e5e1128584fc721a88323f15b7b7f085c67dc58772f5a88161cc34e42f586f07d9b75619dc4611b9c6924fc86a20c88ca9eba1be24f585b3b0a121612cd8a8c4583736286153edcb2e298c86a28188323fd8a623ed8fda9f251e30a2a62546fdb960fd9de146ecaa287348031da880246ea20e46f818e004a36a18787264788c6b31a84662e185c1478c726a5a48032d6861e137876aa6ea9ce4788eba0ea868215a9e9e2009eb21378782866a20647a818231a85b66de862e7b5a18a38c90767b3a262a3998721198d4a7a484ee7b4581f35e85c1478e9ce3aea9ce1d48b5a3b0856a61c51bb2d691e28668a960dc8b5a1e0a20e872876a46e91f21d49bf1478cb8e0dc8b823b08eba47891f2883876a46e8d0aa3557e70a2a9915f1ccc64fb56572648cc6a3a554b1d4a6854fed07a3f6a27d47ad3fa5f991ea55297c659598660d4877603f57c747aa5214fed1ea55293fa94796554fed86647a954a0d4834e03f93fa5f1a07e61d57c790c97c6367875290c97c61e0a79a1daa20660d819e) (ReplayFast.packedGroup 6 0x8b9858a47744b3071831245e8b8a2df8b6e393854a4a389461c98a5a250931634184b29e688064b78caa1ac8c7a494875680444b32e48b9a2db8b8a2df81c625093160aa8e4e3418a5a152928e0c4917a42e803a00b87661d8921a075817675087fe12c494329681c6152928e1c98e4e0c4917a42e8b8a00e8b7e00b8ec225087661d8921a0758d1a49483de05d9cf60ea92ce46b4943071854a250928d298cec22044a5b071854a4a3872642e8cc633493164868a4f3b0a54512ccb920108b7e00b925217084b1251c1c64c7454b071831245e90ba251931e1d2882215293028faa1bd152ce0a3a58b163629112415911a414854a84fa42e486494745e882249483360cf911a431a3ea89193024b79c724c788171c5927d152cdae1e2a55e94a86be4bc9b150c4c1c60c4854a9659119152c1c60c490c60d28549163c14e733454b071928e071876a0c4803a00ba206072854a1daa07e2e28b7e2508d05152c76a82b90c615291de16393161c9a8d9152cb7e00ba8d260185410c4c1c642e8b8a2df802e0c4928e842876a81f877690c911a4c992524868d1a0f78cd21d4a8ba46b86c61a19f990c4d0ba07183121528e4e2e28b7e82ba20e494921a3468d9e1cf8cd223a8e4e1ed8b8a2db931e3a58e0a5c692b6309931632a8ec6a6c454b89192dd0c4ca4e4c981c72be81c60c4854a2058946296a1ca30992ca2ab87b62c288220d491328fa930e961a26a4ce4a5b1528a4e25190ba2e28b7e4cc8d06883a57248c8b922e68b6e2e28b7e0aa8b4200ba0ae49983de0d491322b2828a5f9a5de46d868a0ea9eaa3749ef5251d0ba2328b8a2e48b9a2df8b6e2518a4e4cc92a60aaa10a1daa432881913248c81662ac9da6893a3b1293e20e9bc494787292a61da89433b0a379205ce4e2be81c60c4854a42e8942251881682b925d251ce92334a20e48a48171878e922e28b7e3a28e4e00ba20e34683de48aa5861daa8ba46c86c6205494325f8b0a23289422968d9e9a08d9e250894625f8b0a2cb8cc62988ab209f8b4e873900a2b48ff621aa20e2934a6325089462988aae21a897e2c28b2e2d3a1ce40290122b48fd27d98ffa0598276895832e1e590f1298ca62a5191223099105298d0f2488a56e4824a5b251a0ae88391fd250c732251897e2c2a20e881a15643c81662ac8b4e4028fd22509f663318a4fa159209251c97e2c28cd23948e0a23fa68664687321d4a206059894240292c299e8ac22ac9ed685590f923fc97e2c28a522968b4e8939721152d0ba23fa0ae88392429bc920e4bb8cd21d48d9e298854a397907a41f8fda4068b4e2938ab2251910a059a255298ce924b948ff42e89924ac8c264b8454b2b38b0e94843130718afa0c4854a23f833a0d18a6123fcb6e2e28afa071831242688fe3698e4e42e854a81f8caa42ca87233090b63ee88220d18d4a8fa92863f1926e30c858246850b781f90b542ce07e42e803a00b81d68e890b242dc3464a750b331e834648181763339d35426c8fe152a07e0d1929523fc54a23f83464a5833a7a79121418c7663e448ff2e28b7e42e897e15288222e48b9a2db82aa23f833a0d191024a9a3ea7e992863f5d00a84e4fbb0d1a4c123fc54a23f833a42d48ff42e90960ce8fd5152d0ba4589182152918245890ba4568fba418919236988fea1c8cce4525063432918123fcfba010801e00b803a23fa5aa42e916225f91822e28b7e2db8da6a1c8caa87a914a0f7a03e7ba89ee0ea8c3244e4fbb2e28b7e4608d063438e161e6a2e6162914123fcb8a2df918242e916223f915a4188d062cf8fb9418e75269f4fbb957835243848ff46090ba152e07e69f43130718afa42e8c264ac854a23f83124588fce4648cd24528c26457801e010803a00b8fba96a90624568ec2a7250633678aae2c28ea21cfa1ce38291893eecc264578822426915a0d48ea243886be8fa91ee45b431342e8afa0718c264ac854a23f88220ce834629890622ab83124269102957a3ea6da8ade4a1a53e03188823eea7ad426cec21ac876220543130d1833a3f3831242d92a50c4cc260ce83464188a623348311418d3ee49b4a6349d9e9e44243132ab886a0ce8b2e2988ec2418909a4028fd27d9831242ca9ca47f50b384f8d9e84a8ad23fd4a632ab83460ce8b2e208910248ea3ea0a08d9e298928523fcc263f388fe0d190b249b92762aba27e3f4900a961a67942cc33a42d90b24fbde9e44150b77a7913142cc33a418909a4028fd284f894224e83162b58e59426caae8eda40e4b950633a48fd77a7912923fcc26458915e4648b0a89f8fd240288fe904454b30990ba330854a458915e2c2a27e3f4900a904a7ca81f919223fce92462454b23f8346152927523fcc262c290ba2328cc24ac88220ce8346152926e4408aae89fa3ea3f58fd24a1a53e3f2a08640288fe28f8b4e388929d152cb8a2df8ec281fa9ca34641c72be90ba00e802e42690b207190b6152906281f8342744506333090ba2658342)) (q (ReplayFast.packedGroup 6 0x88a82628a15c732168a4570fe2020635c27821a549706cb0e3a9a8196efce161c2574f162857a5d35af317285d27a25aeb9439aea6bc834e0cc96ad6bce50e0d29ae96bbcc7a3aa8e396bae50e6ba83520cd93956bad4560ce93856b9c79e8a94f3f14a809e25482263cf5ae32e880662074f3f04f81c9036c0da3cfa4756b7d9c620c9a1d5b3c3465b35adb67e8e9667d5ad72cf8b3a3445ad3692989a6328eaa6335acb0dd86ee93c5a8f2ae8a996a0cbe63138d0a39ba45a2ef89169084ecf02b8ecd69ddcd207f9c09698cac22305a4ba248eae3ac98d539fc1c63438e7e34144c72f384c63b259b31468229384ce0e384a10e8e059af79285ce78b4e832ae8e81646dbf638d58672eea1813a0cbbe2eea15d2a3ca8e3a05807005811d3ecc292a2f4f2f132a33a1e042df82082dd29fcaaa185483720d9ec528bc07e28b4a671af9bbd285cd2630f88fa32344f30dd8a122838c5a86b43bb13c83b91f2c2e691e8f5d0b9c4ee918406b1f29a8e7ac87ca6a397420b99ad66928bc237a84265f29af28378c3a9b0804a698846a1319ae26a082026ba88fa01a892b3ec8f0205842e769287ca6a3867a3cb9a820ad8a6629f82e61028a161059a625d087ca6a38af62b8a0de30e84c66b8892a6ba88fa5434a1719e974228585ce6b44a172848a1629e8a7ea1385c1600c36a6bd45a36bd84fa0fd85a15f2c42628b4f2f2828a1629f8a6601f82ea09c47cb5f29ad61f29a7e61947cb692805666c846a5f29ad61009ada3cb8f320da8f721f29ae608798026bb8d2e6bd85aa6b284de14091b66b7580369287ca6b9821e01584026b68f3a3bb8a0a2f9980264683720069aca02580de221888ea499ae11f2da4a01584026b68f323dc99b20df87ca2f9980669d81ee66b9aca0dc991a13359af66c846a5f29ad613d85aa7069aea34d99ad706cbe65f29c266b5580769298061f28d5622180561009ada3cea0ce66c846a25489fe27b81da23a816269847cb692980622180561009ada3cb836a5f29ad66bb9af67069aca07b841a2fc9a766e987ca3499ae9601da4a01584026b68f3a3bb99b25f29ad60df980669d9a62133820203780966b2a29e6bb9c3e1f2da4a5f29ad66bb87ca66b5c3f34a99ad70dc0de70ac00a05447cb01584026b68f323dc8f2e0da99b211a97ca6b59af61f29aca6b7852e46d5c27646837a37a9ad21799af1600d80266c5c1b01584026b68f323dc8f2e0da99b211a97ca6b59af66b2841a2fc9ba66ba8d2616a84de14184be69d5ba72ed8d5e30d5af713ea7c56b6d9b211a97ca6b5a0562eb8dea6bc5ab72f9991969fca0a28582cea7459b366c849a69859b35f29ad61e099af37d9af5646ca122838bb68ab58672b882f9601c09207b80dd600c37e13357cb17b85fe1729ada6bc9ad21b59ade4b89aea69884b61ca87261f080fd5d0cae20c0572324d8f4b9178f4a3c2817d5c6c88e23c93ba30b9465527c47272c546f11a847a3b29c214fbe78a95084767c4533b4ce849a12a8476781533b4cc9c5611b9c754ccc47a1279c3d4bfc49a12a9ab54bce0e69eea15d4bbc5fe8b352e72aaa2214b8cbc6a3252cb2d88b6634252c326e89c266c52b3282a65949fcaa65d0526749989b226a9471499d46627099ad39cca8e39c8961400d002732a02e23da035497dfba7fd85f68125003400a04223c9cd9400c8ee23e9cd118cc13e070450b400850a18c9d5217f9db9177c5de51b9e29177c5de4bf5243a048a01142d00218c85ee17d9d6110fcc4a142843d486cdae36987b1481c6f22bf4db70138206037444736d8445452d14a15b859e632514b504857252d50f3619849a11d9df5427d21a427924248181c60d4834643c91e24525243490914a427921a0ce9e9e43c52434278a5a071509f486909e490834e0d090f28429149490d21a427835648152330e0979148ac04e9224ad32c68ad1224cb1222452233b092cd483cb0a75b4ed71308ed5482cb0a71c51ff14ca9d547bcc4ea6951b7106a4dd46ce57e071495b2bd895946bc146a2851a38d281c5462c56e15680fd44ee5ae8b4512327aa4151ded8021de5113229a6c943ecb125f24b1f3a4a809247cb1e24747732fc841e1dca4b9432c3c619c4edb386a2651f2c7ca3b648632c98b2221850bb14da44d42dc3f60fc9ba542cc5e217a9e89213cb1e213509b79084aa7114ffb2d08afe29fa1513f1dd667079d5e12a87813eec97e5274e5f2e18b663654e538ef936657e89b25734d4b04fa2052e9e64e4d989a656e4b2f70a9c361749c252becba69104ad3261a6352b3d3d24f18e924f34a973c18ef1296c76a251c19e8814943954928d205ccd21d18e5d152e1722a5961112cd0be0c4cb1620541c70c481c642e803a2df802e12c9326152879a1e4921a07583de45e925205da07e4a38e162cf882a2838afe2c893024c78b922db83364468d9619f8d8a73e9d160ea86ce46b454b07184b24c9a07e4a38da62e28b7e64397ea3ad8d0e4c58e16) (ReplayFast.packedGroup 6 0x62c4837801883674a652b5e3856262f416f05a816e9d8646391894b971dc1c60679c7646c6283004a2818e0e382504856e15893c5948c8fa800650f2f3a4218a0c8d68a064f303380d25484cd72f88cd5694c962694533312a93314bec67a4be5a43690a6d186fce1686f5ae323e9ae1103c0b2103495b2bb8959337ce9a3374ceb2088ce9937c9623364a573ad8a55503c72a50354ab2ed94a9930c37694b64932aaa72933dc7ae33d42df81682dd835c9e683548772ce8dc221d648b2538a9991de8022cac8ca2ca42df0a28fe20b74e13209882a4d84cf73848cf571cc83e2484a432909c710bbe0960bb8b9d59fc9ba59f646f357823d919c1c627689612cac97a2ca46a33a88eae5c5468b1a88689910e0829ff59331ce993168ce44268c8e96688403300c8f11918c5925e5644f167a759911ceb23ab94c14fecce694d42a782582a5496ccd24fea42d23fccd223f9259845ca0a9e9a115910da3268959ff9108eb23ab99fd910d9f23aa99f5905c7b64b49a1e3aa9a21903d25663283aa5e4640762c990a0ea9785900c96607146a31a386a25d5493f2a9897a24f63cf071a37d8f2c8327fa63c73a5970519ac6da1b886698e9cdaa3688c998e8c7461d296718e6c67e1a597558e0c59215b97498d2d22e4278045188ccd218862d38d2a2d18d9ceae52f634b3a58ea264862d364c8eae64962cf5838eae58062af61aa2ab15e97994f0cdae4f0629f3c6866d89fc28e03882e989ae1760c8626736ba5293c6ca9a3c6a94188ce30228a5a4391b9a41867cdae0a486be9b98669690da423ab8e9668e486b21a897a86747bf7f587be7e461eb11980120e661bf1e787091a2c68a55f50c74318352422468b1a29515772cb7a772610f34081c6843618f85ea061794c59e16593c5772cb86343504f067904d700cbf62fe8a9a37e867168bd2563ac8eaa6485a2b340a871682d7f606d804567bc79e88159eb0f99e51679cac6042a745670c9aa26799c1631cc7a81d496b2768969630cc8247a58b763198c26828cca62d58c76319a2d630ccd233198c1678c07613259d73698bb694c554b367954966ae64a6e659571ac8eba9e4530f1af8daea38530b4c3930a0115907042a39962bcec2700582b3a690495d3c8d6061a82d5b6cc96a4c55cb155974d4d8c9720714e873698e854b5c6c620152d368a8eae3a99981345d9e24b49956492a1be5b6a1ea67ba20e62b8d1667a52d367892d242f92d65b6a10a0d395c94b5d2d242f834267852d387a99ee67887264b496da1daa10a82ba152a31a43229695ca641827683299ea62b99d636786861d485b63828e92863a42d4b4d9e288c872687a99ee67892d64b48aca1b2a8ee418830262b99ea2c08e0a3a4936241c907e3f9901a7d099e65cb9c1a66a982a042a97a08a8c32a41536387a99ee67899ea3a4973e41099064d899e5497d25e7fd9fba17b85f279fa7ba77262330ce95c987ae1ea5b6a1be81f995587ae1ea6e095c987ad9e281f835265561bf0d199e1345e1be3308cca33499e634599d586fd9e23a58e0a4b592d22c38352572828a77fa6329898e5a66a99d69e3907d81dce0a36782821d5a12a41c90763f9a18a38d8e42a11a3654bce3a64bca66281d61af01d8c45540e1ae1a6867e54061af5d48686541617356aa826567615f68c997d812d7723a4976580fc35244b601306789da08d4d17067a8c23455e5b79684961269cb9796de5a1289c594bbe0127e6849e4bb601317285d28f55af36bc9f4a78b85fe7dd5d477519c1d7e6dc4212a9e256bcdaf279285e67f15f678f2a3c57c7df1e43c5f2392aa46608a5f1f17285d27825f177c885067405c7720a9c757c1c4167c1447311c9f261289c7d11cc47611c9cbd7c1cbf29ea5bd77c19bd692e83fe0f99ead7c1de4a10283f26e8a4ba77b5eff6f59e4a1029ba16f5c4020ff9bd53c2cf0a3df5ef799784729c94963209882a25881c57badeea12884a67265eeb72484aa7e151af209882a07189da46b5e137ac822946bc96290e8cee46b896549fcb1249f580f8749842609899e6035c772099e120715c6f71b84961289c5d71bdcbe1269e5d527dc6e71d84765275c7771b9f1e1289c7571bc4a612a847a71b5e8f13d9e8d784c9da25947731dc866d75fde121279f3d75dce9a8ec5d7375c9d767c585ea7bf5d7375c9d7e1739f0575cc6021749d7171edc7a12a9f297b5c47611e9c317aae94e8575e4311b849a71f4fa33138d463e85df795a9df5782dc5a11d9e0977dddf611e9e417a7dd6211e9d5d66be91266b9d656aec4aa6ae5e2b1739c416a5c5d26a55e0771784767835dbb12a9e4169ada6a1269a9d751c4767515d4f095869e7535d9b105a0dd75bc07682e5d6375e849e7515d4311d9c39705c21e07b9c15713dcc21279c4d74de3ce127849a73646fb19086f974ccf1a9235d173a9a821744d00e821a1328c453cf4f293ba31e93cd28dc6fa28d870173ecda639e5cf73a997a5734c0fa0b65ccb))) (q (q (ReplayFast.packedGroup 6 0x74aa2560ea81720339ec665ba4ae84b435b05a8c2a8e0416f3cd90bd05ac05e82ba68611a805e0c3816a076906a63ca6028839cbe3348ae62c88932067a16e9b39d2a9b89fea04c9ec69e2859201983b22a5416b9a1a68205b914a05a416f1e581be1128f1228d416ba73a709017c05e05b835a8ae83c605a878a7f5a7be1ef86ba14b874a4c9979a8aba536112a2e61348ca26ed9ec514bc78a1ef962215ea5365939ec611286f905ac3c605a835a16c8c2a8aea7227f5868a5cd852e5e1978e8d8a6ce3e9452f5cd857a94d9ec614b851686aa6ce7fa88369d28262a1945b38ae970a3cd968e5bc83125c143c70d6816a22c83c630a97650f1c78a193959e4a3928a16ca5367b183c619094fe1bfa0ca3a08e0665fa49266448b31938c2a1a4d8ee56797661a4a70d193d7368d88f4e9d643af2a98fb50d6e3e60d683ae30a864d20dd81660b8832614464f20da5c619386be93b48375d9864e16cdf9230985b21a7959d16cd736a6aa76115be7d60bd43af0d6a3e605a87b20eb8c2a8e69f921b48fcea769ec6901a7123398cc25cda3629d2a52a9d1977e09499125e243af1ec8fce339989a65b817674a8c2a877435b59c96ae30a8562588416f017816a0768d1e1ed88123afa5461d8816e61692229d197965d597865e695162c68e0a924a0765e38c8a2c8a6022d6416f1cc917645c96de59c835a5c297065a3883628c8f2a2c6a2627c98f7a41c86ee3f99f5a9979b9a35b8c8a3218c762d785b22f783ae0f883d27b1416b6d2816a05b9aea15b878a9efa55e3018c1653f456f30a856d164d90a9d798fd15bc16a05b856e6baa2ba164943652f94565cda4620c4a5b1164e2ba9c89fd6164833e5d9459394d9ec614ba72515bc16e4e596ae1648c2a588416f951816b6d19b4a05b9aea8f9816a1ec829248686be2b28c2a8a797369b9416b05b856e05a9d2a0d981cd15bd39659c856e5ab416f05b87621ac880910fc4c2851416f6d19b4a20692221b280ce5338ac294d94ad05ac16e05d816a52683673398fcd05bcd1e504816e3f3405f6d2a68611a843e0769cbe23484de112a35a9e19f262f381360d98f5e8338152012805e013806676f9be67fa905a98588b2218a115234c43e234a12289986ba30ca5c668648d310fa1228f2a3e61ec88d2385a12294ba266076a6860c0a74a9138b2220d9f263d6a06194be52e6564f5b72fa6d23d684da7fda69e4f7c9524f7644f626833697186ce55748d384888d289963cb5c0967215c96ad234dd2a0c0823608a8ae62c8810e03988d227ba6e27fa9ec613da789899e71a5d9998e15a9899848e68672f81da99188120c0876e1d88b2233492ce7c89ec69018f5a9b49ff679784da27583e69d3978e3e9e3ca5df4f5b23c88f67faa6168004f4f656997e20c9941312c336557443f9a1a122978a72a6ba9e52913843e7f5a2669c8443f79483e29a1844a7c984de9a0893211aa78e74a853a14ba0067b18c4a10f8be23d38f5a3e98ed23359af634ba6f19e3de529e394561b3a5c59e3c1fa07ba6f1913d7024e5859e5ab5e53794a44e663859a5d95e5352d9e52515672b951a1219c8e722665875663b6123848914a9c2d98e515857662663e77f5a72a8f98f228e8a7ee66563e79c2a3e664399959cad6725aba3a21cd8f225a366f37fd9be60448a01848e1228bb881a9bca68e0cc86c6504856a4f1672707d9d291a2c68a9c340cf9c981266f9a72a03280cd9c9c126545a7266f9678b62c98aa20c98bd877d8ee626a4aa8779765948dfea9489cbd9c3c6d27e462eb8ba99b626899d9686d95a6508f369b3a70d2a5c1522a5817962ec9a25224cd33348d128019a1a33298b9686da1a33398d19a0c9fa7fda68267c94b62619a11334da1268e8d128018cd2632668327e9ff6317a681541d35256380d254164a79e2a4a605a8176513678b4e196a605c966197fd5ce97f95b99d8d95a9c39941193c64e94d9ec59d6e6ce7fa674794d9f227b165370f983f694d9e5d9cad47203593c5033c0ce5df67274d980d256e670f8f2997d9bcd70259c85764e5483713884ea13b88359b4e25a7fa806623e87ca800668732d98c2800668352289fa676899a7fd665f2c6a8417a7d6a231e96b5630de9e68d98c267d665b0cd95e91f2ccb611aa3f62f39f2690881361f2a0057a7e65a6188c7a60b5baf2da9bad758de9e11b9d616b3dace5a8665b31f8c8a67c664f382a49198dc3f677b58bb33198b9824c4aa70e5dbb1269db975bdd6e82e807e0b650cb824a261370cdc243266271d4a261977e5de5818c8a57465df31f8c82575659771585e672165939648c7e3209961964d99a322995d960d94620c995d95fcd9e41290824306577249822e235a0811dcc6ca0a48daea82a19e9b9877195ccad643e656f362927d95ae56a4ec80d6511656b03380ca5d6589395a8cca331989195ad972334989d954d0768629021950cec220265377ac9be578cc49a78c63a39c3a3a25c2652f67c8572) (ReplayFast.packedGroup 6 0x523945a1fa9f4d24bdb666f89bc66f687ea23e995d017c20272d9cb20179c6124ac4d25278781234d43a6d948b30809cb120ec11e0498aca7cd48371fca619207d5163a495210efc92e0ef47cb92598a11efc21661b46fb3a497a10d6cbf237f835913bdf1613b84ea749468b0f18009161c516204452f14591b512fd1be10083e66ea42230889fed12ec4fa91544732099361110c886216443f146a76d07bc21e07b9d1d0f1df461368781017cc3e01741f334d8d2a7fe417f07b85a9024c09207c817d0e8c46a47b400b8b880090c1c09e0f1412f22f812d077c2ce12b417b14c8e7d04bcd5605e40cf14b808f26b92c101bcfba523405f6bda7da335400b0029fea8fe800a7fa808e01b8086a2d8472033800a7fa81de023806e0029fea021805e0f88c45017dbe672f82020029fea01b8086013808e033888601783a23df812e3be8eea36d809631184167b1412f058815226a812e04d85aa7c984de10f406f72f9be6013800a7fa808e2f280ce2219e5e71b8202100806e797a0562eba00a3c7a90a35d83062c88d950e8c04e8338eee1618151023c00a7faa3fa0029fea033808e077c8a67fd408f6f99cbe033800a7faa0020e884aa0779d2a0808bda0218862896836e013882222188f60588efa3ba839e31883e21348db604f808e97983050ffc46a31841df0029fea2f6808672f804e03388868b58efa3ba81de0f8839d0e8dbe6013888679784b608084022be806f3cea0ce3bb9c35002c0ce00288860ff9cbe0e8a00222f9cbe7fd806e0c2c46a933406f23c8212019806e0588b563bc892e12e830a7c943a32218ba212a83a10ffc00a72f80ce2219e5e2ec9c6e0e8c06e22f9ff501bc06608488f289d8161002c0ce2219cbe6f98202002806e80083fe0e884710ffdcbe03388866f9800a0ff820201ba0020198d5e1f243ff2219be6080806e80080667fd88f20588efa3bc8fae24b881e2d5830a7c983a38fd8c2e8fb430b04da3921109ec613784ea2fc841612f9d2901bc06612a88fa24a9ae1002dcbe08080667979c6e100806e3d88f3a002a4790b9c07e0bd40cf03382e68fe9fe90b9c0ce72f830a0e883fe01d82e6193c46a99442e70b9864d0f1c22604742e701983c63bc892e35184ba8019f2604d82e50ffc3a20c29cbe01980ce71b83fe3cea0ce0f1864f3579ff50ffde5e01b83fe0f99f927b1a4ba1908dea86543a30c29cbe01980ce0e8a3f67c984721939ff628081da1f2464f04d80660f18ef224b817a0b9a0050e8dcbe0199e5e71b83a23cea0ce2d49d2a0f1a41e7fd43c708483c605843a301b83e20f99ec62eda11d0c2dcbe01980ce017a00212a8ba223e830a7fd868a34786fa19381da089816274a82f63be8f0204c82523eb83a2830883a3248c8e2ab87bd193e0022e884aa019883674a864e2d4483701d809e10a811d1bec68a3479cbe80088fa2e884aa019805e136980a2ab86fa07681620bd8efa3c082523eb83a220e8c9232387bf310a7951bee00223e84aa08293e51a2c30a7fd9cbe80088fa2e884aa01980ce0178a0207682260589d2a0bd8efa3c081320948fae0e8a0c220e8a162ab8b0684ea006403a08628a868a05ecbe605e468b72fa00212a84da16ccd8a47a430b72fa00223e8ba212a8066033821234e85b2058a0063bea0b22f9830a7ac9cbe80084aa79784da01b980e0f883e633ba48e7b1430b60c84da05ec42a87840cf05e9fea0c29be605e9fea8399e5e1009c6e20880ce72f804e0809b466d2a0021368afa3cea0ce2d4815274a812e04d9f260bda6ce0dd80822c8825e8df902905ec68a7fd9be672f817a8008d5e72f9be61a2817a8009ff6013820227b89321bea3f67c9847204d81523bc892e3c182e6801895274a809213a817d1bedcbe6f9804e0809e5e71b84022eca0563cea0ce05481367c98693316889d05edff6013820201784aa2e888fa0588efa3bc8f023ba8f060e88a168018d5627b89322549d2a024813205e817e13784f613f9ec67f591b67e4840a0ce92291a2e22e03345870028db5033dbe601780ce1619ff63578a01161dcbe08085867faa0e69d38bca71b8b22416a7568af452f14b89aa51d4587223a995033dcbe6f9804e080805e6d19b4a80084aa1618d1e0339ff61a29fea8399e5e13684022be8f3a3cca0ce3dc815216a812e04d84de7c991122c890291a2c05e6f9858612a804e08088fa2e88162193cf020e88d56285a005033dcbe80084aa08088f68af9466136888e03345b3058a0d2348459311a8cb50c2e74e0c297f9161ca027fd820623d852f52389b651943c723d88f2800a99e7fa435b375a51105acc7a59040cf8399fe9017c05e033906a82ba20e05a83ce7b1835aa7383b363b989a0ea97650d6e20e63c9c760d6a7120bda6b289b435b1eda0ae1a2416b30a8169033c05e82b80cd05cc5869d093f1033c16a01780ce1e5a95e8558c2a1a4a95e1e5a15630a8689033c05ea73816a017835a51598ee6268c2a8779766)) (q (ReplayFast.packedGroup 6 0x3e899d624189122d78b3e0568bb62f99ab630c89fe3408a966b48b9213a92063e24fbb1bc805e0568c4e2ed8be622789ce34384fe7848f2d25ed9ba67199f225e9a110f1c3c63cb4d3f34f8fba7ae44e334f84e147fc1de0bd51732f38ca93e8e07e1bc4c8f313836e2f38e7d1bccc8e4b386f131dd17231d4d079c896ad323c6f2341815a0178c8e3e851675469791360d9a68ba4d07360805e0568c4e2ed8be63d18d062718ca91bccd82690468b1bc8689070e9ce0704e9f351805d360c05e3518159324ce924a646fb209882a900468b1be9c11056c68a0564c4335782351bec1fa72b44bf310a87e5158e9e52f411b008811907cc07232481dd056c1f201784be1be9a42056a3ed1bec05e1a4cc2a8fb44bf8b8805e07c84be1a446f308481e674744bf07c83760178c5a35789622ed84be3018b9e861881a37a88121bc86ee36044bf69084be01781f2357893245991fe329a3fa0589aa623c86f947fc05e3168bb68b88cb91bedc620f99c4912fd32e12f86c610c44bf47f84be1be53636a8849a69b532f69091ff12f805e30a8d5e080823e2b3493330a8d35080c93208482026f749330809b6507cc9324b381f23cb517347f8e9a45c49333cb9eb224c52f330a8c2604749330178f2e24c8bce6908da63d7e2e294c49330178f2e2f3836e30a8d5e3098c06258a18e34d892a3d7a6c237a8dfe8f08ca6058a0e62918d6e2d489320fd9bd94b2cf2e01789f72f389f54b0dc2e72a8a1e72e4f5f3d79baa1029e99499d94225e996d47fd4ca3a991712f7cbde47f8e9a52951ff6348ea66374273006803e09c51bf3a594b92ebc0722eb51770d394c945cd4be52d8e8e52e516767a9eb9444ceaa52e505b5158ea65174f632f08f62936441b106881940bc41622f80769844f632fc9a7a02f8f613cccf226904f273cc8f2516bc4fa16b9af53eec4f67474fb72218a01086c7ee0864faf2f989528274fa704880a302880a93dfc0769984f7b3728de622888393d7c3f60fc9bc5037c0960374eef0e5a0ba2d9a2f13accbe6827421b0869e4d1becf5e1be4b5f3bb8b5d2d5ceb22d54f6302e9bfd3d7e96273d97993d6da2ea2398ed3accf5a3aa8eb25e54f5b5d98ea65db4f3b2c9a5f13cccf226e146f72f086f53cae0ca0c043c73699ad631983762f98c220f18d0d3c1c34253c4f0374595fe3a3960111ccb9220aa10e11c4efb9558d953bccd2a40b4eef3bb8eaa3ac93193bbd28a3a9929926fc9be4994b5f4ca93123ab929124ac92a2d74eeb2d09ae9388d1666ba4dd726989ae5df4d3734da04a3ab8e965e64db717e9e161739d5117ec5ca17e9d8935bda32857481f207951d24ad9d224a8e966734d375e597a63a8976d1f2c7ca92698ce3a898dd321ca0a6a34b5335b883268c4a9733c97fe0aa8b5124bd9fe65799623a9995924ad9d2672489b2d5a9a20ea92551facde62a644ff34081c60dd85263e243873638385017e2e201743c72c988ce33e97fe85e8a123ba405f3218dd6017800a24ba7ce81f87ea8999a4a13f83c624a44ff3ac8ea615a976d0f1c3c61faa2666928b56158999a13f995e0f19a4a6438e6e08d8b3e42e8f22a239f7e0eaa25a7af9eba23b9eb513fe266158995e2c28c66226a0fa65789d62548a968399946660883274684fe13d8db647f9eb5226c976319889a275a0f9226d95e2a5a0e665199827d388321029fde388889924bc00a0178dd6321a7ce1faa07e7949a4a24b8eb215a85764ec492f2d5856628547eb4b3892a9f383c624b8d3634f9fee2f9842610593de7e19ebe74887ea13d9a4a626492f24b8eee04198f220d4eef24b8be69bda09d24bd2ce24b44e37c684e27ae492f24b83c5285d4b6911945924bceee30c842610aa0e62808a16080892d3bbcd3634fa2c27fb4eeb4818e79321cdd6017800a0f1892a3b39a4232192ca27d4ecf4b39a413afd41e5068e925044e834dc936e3a49365375c00a0f18c2a30589f536ddfca7f388fa7294d6f2d788328574d3b65e8e9265d4d2b2d0a98d348c7f2334432f85d832d335d7660d09619334e79e5174c930098f9d13ac4ea74084e273a4c8f14e881113ac4ea7a34203087820272b4c87149881107bc1ee6f781fa6dd4b575da97923ab979d2d4d2964cb8eae4c541632d58b51056c426206400705680060584c7753194c23a494b5310d45a5318e965304c3f10989f5017e2e20174bdf63698d52ece21a9124baf88681151bed79e1be9791037c04e0374ba3385a06110fc13e10f468ba77a061017c68a7ac805d2d7d9d26504b576b68eae3a89a012d4d9626598e926564a972ae8b224bc405f1a2805e07cca2e0bd405f30c868a109881a002805e076868a10584268398a961fa8bc207c836e30a8c124a58afb8639a412a5dbc67249eea7e29f4e7a6804e6bda73e0584a3304f85223b3405f1a28bc201789f79b082f524cdec27ad8a1e75a405f002868a105842630a8c32839881a07c892e285805e087820224c89f672b4a17) (ReplayFast.packedGroup 6 0x40252cf16685765d152cb2df8b8a3428961499ccca8c5520727b823d05ec9c205e51ef2659971228cdce228511384ea08a8c450b792a83213b3cece530403300c981d3b7d0b626a8edd42dd5d226495c5416caa260d504f36787525a44c6b31a8a35324cc924a850171e7851f152851ea544faf26097c51aecd1e1ae4f033478f013d8c4163d84f5f11aa7c1360c4aa3d749bf3a6965525ecd8225e45fb07689bd14ac52a3eb45ef17b85f93fec6be4f0438736883853eecc666b24fa336a9c01081c2065c64f5f51b93313cbd2e2a664f271afa9893c6e33678243a70e990b5387c1be071a279118ce1e1184edf25f95e13b3d43e532982a506405f3a2805d3a7c99e5114e730ce9695391c3365b74e431cc9a0d384c7524324e0f067a8c24134d4f0d1a4e934fc35651f4d237909e0533fc3520ce96b92e8dc7e12d9e0d2b4cad20d48ba12b4cad25694cf70cf94b5323c55e1609745310caa29204bff0d090a92fec37a0dda1bd28cc8ce28c46672c986666fb4ba30d3945d2d4c35253d4afb0d295fd2b4c3564db4a9757f834a52e4a8f66496b60d0945d29fc9ba26b9935297d0162b44a333398a3239ca29528ccce62a3a2b5285dca212a9fc1284c83256344ff3a384fd257cb1a25749f76fe9b7223e9c0d273ce46879835d257c8322a98d8a8c08a21256cdae0a486be19b495331f8c8a5b8444f113a5d122dc2921ad82e1046c11a00ba079046e07a046800e00a809e89a480b2c68a2643ea0be2b5905e39047eb1a098f51efe876569477b2c58d8a29f46f308581f60829b5d1aed892629468b04f851a297458f2c6a075161c20a0859b6114ed6b61d598f514cc54a1e7a1be147e43a88145170d790bd13fcc7a99744ef1e69bbd138c73e1d29695111c9b2320858d106ce161e7854a3fe895a88143c32c5a23107ec1fa0849b5d07be4f25e0417b26a9449002c05e002415b26b93b5017c15a05e81ee02c9a7a056817a07b805e146851d07bcc2a07b435b0d6816107bc15a10781ee056817a02c805e0f086c61ae83de2d88bfe3d79a410f0c1ee05e841a9b78f220f0441b10581590f0c81a69041ef056817a0f0851a7c18f2d05ec15a07b817a10680a669e441b056841e07bc51607b815a01784e205e841a3f387be38483722b38ebe13b8c5a1619a4e2fc8bb669ea4da90984f211180ba3c68de63b641ef13881ee81f84fd145c05e351817a106815a2fe83d600ba4ae0178c4e0dc8d0e34281ee2ed8779106c41a2e887be1388c2a31d441b1ef84e201792ce35183c50d6cb5224a41ef13887be0f1417b017817a3518e121068bb60568bf2138837230981ee029812692e92f21af930e01d8f2e31685162e78d764f041ef017817a35781ee05683723518e12336835a1388d210d6c41a05e815a0dc805e3518e1233684e2357a2ca92e81ee2b3a4be0038bb614c87820e693623cb9a4e145835a2024533106817a05683720178d463848cda1388d5e8b2a4ba07b8ace92f800e2fc8c9a28485323cb9a4e145835a9504533311805d12fc06e52d417b017815a2fc8bb60dc84be05e8e122be44bf05683720178bb62fc841a8b2a4be00b84be863a4ba13884ff1ef8c7512fe4be00b8bf22ed8c362b083723139ab6916a186944441b30a841a13f8e12056841e0178bb62fc84e20dca18e1ef84bd13fc41a056805e05ecbb63138179106c41a05644e31388c4201744e313f8ba2690853220684e214e8159161cc5a1308bce87a453b1ac9f2114cc15a16184e24b2451f27d8f2d13fc4e2056805e2fe84fe3538232923851e86b8f2d13fc15a13885320178c4e3cb8bce13f853a1a2817b05e9a411a2cbfa343a48ea07453b14ca50e3cb45332fe851e3c944ff05684e20178c4e2048bfaa7685323b744eb499899e25f9939138c15a10784e20178d5e08c44e31388e123b3815a0dc805e2fc8bb686344e33b3815a0178bfa3138bb6908817a34389ce107823105ecbfa0dc8d0205e42039609981056c15a3a7815a01782023d18c4e2f98bb63e884ea0f18b5e1bc84fe14e8d0e2548a962e484e23e244ff1a288be1ef44eb056805e0808f46313889e2788be61bc84ea343a24222da16513acbb614e84fe08c9eb23cb44e314e8da63138be63d19ab63438ac2257a1fa6a09a6228c9f563cb43c7285905a9119111080c05e05686f213a853a3e88da62d78b3e3138bb62f99ab630c8d0e1968a962e48e0e3e283c60808f2e28c87ea6b242030f1815a0178fa21bc84ea14e9ad23238ed610a82021388a150f1c6f20178bb63e88b5e0568be631384ea14e8d0e2a58b9222783c610aa6f514ecd0214e4c8f13a86f2017815a313895214e8d0e9a789120c0453b33f853a14a8c8e3cb44eb017815a47b84ea1a28fa24818a1633d8d3e6b44cf7017815a31384ea3e8868a4818a1622786f21be8bb62d78c3252a8da63ee84fe33d8f2e109838a0e1a9266baa6220b6828e35fa105481c4ea08d4fbb2ed842a13f8f2d13acfba01786f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1da9165394e13a403a0866124ba71008ba659b85765bd4ba73828d9e3a48b0e2a8a13a873900e1d48fe659a9676362a72d29ad0be2a8a96e3678566842934a3948752873456729a939a8c3938d0edc3d253381dea7083ea0ed8e8a93993610fac72e0779f410edd4ce0f4a96e0fa872e07788061da83b65ba96fe362920e5b58c32159962d0fad3a284293710f4cf9a0ce834253383d21cb81dea5b83ea3e394ca506949251e8d9e2c2899e2ab9f4231d926653043eba5b8b0e0fa93723a093564d68d9e38287562ab8ba687343eb1cb81de8e59f4245990be31d80ce1cca13a4028d8a84fa262525920e51f43d31cb94fe3b08e8a0f494cea5b83ea4db8ece53094928e5907e26aa77a42f43eb2c3a96e3b08e8a30c93d24f3a0750f4c30e53383e25028c0e0f483ea1cb81de7d08e710fac30e0fa8e821a095190fac3e21cb81de2cd9f4231d83ea1a09eae79283aa17594ae507540b0c394ce3b08e722c38e8aa5b94c650794166319409531ce8a15a94c61a094a953fc1de20654cf077872e96654a71cb81dea56548f31e991a8ec547751d9695519c5f2775537f03ba67129aca6a4df875253f51670778805413e6924954f9b077a8d13e5c9de71c4f8f1d387566374f7f3df87521d596713dfe6da5c24f039a2a84939ccc764e794ca506a57e5304b372b28f7e3808a937ac8a6d29ac75653f49d329a8a920ba481f2c28b0634547231b285171458f8252945174db916657f440326b9465040c10208a823e275a5010f9c3e6100a6350f9dba20f99bb1139d72a86c42bf678a865077c81e1ac8e721ac85169808b222c08ae62b88ade99187228b884e61b1a07e1b2948e1cc81de54596225d297965d5978e5e6827a2cd8a062aa835e3828d9e3f7a13e3fd90424138e6221997925e28cc29fd41df0778f9a53b41df886a3328c8825219e8b363c0827a07798ce64899f668f9a22367a4d62818aaa3e38f968218ffe28988666728ac2a0c41df07798d262198be5448fde3fca13e32fa2624018bde0358c2662a41df09e825219e81de64599262aa835e3f78ff284f8cbe41082be49580d630998fd077c25219e94ce38294aa367a4d60178e263a38f8e862a08641d8e624138cc25439a0668789da27481de08f550f2aa8a29533da260d78ff232f900603180d608f822a9f499cd3c0d57e57f95ce57a960255782824088d8a52a8f8e3c0a08657e8bee309a305523c6ca1c8a0ca20482463c58ec23e78b6a01f948d145c4e61b1867a9638b22547876e1d886ca54394ce3e6a6568c2a326999827a1459021547e58e2c884e61b1872219ea0ca16da07e1ac86ca54394ce5478f9b59c970a5c1968e5bca4d63e6835d547c27a995a30a8c98d9e1d58636145cf8e821833214555130d798bd543d5164d98566557443b0f483ce2de8439529e6565c144e71ac84e639cc7661c8844a8e39c6a8b98e1a3c5a341139c4e6207e9ce1da87223b0881ea77a135207e5be1b187222da94a60bd44e71ac881e5438e725438ab220786c619e827e81f833a59e962a5c5a4d63e5a18a13990760d3982a4e7970e99182520af80c6035a36e08f4f830ce8f81543c81e54386ca561550f207a07e543a6022c8a64609487228b886c619e82821b29566547960e57595f24088aa23e38f96821901a2899d7656f8c26581550f1b294f5529e6c252351670d094f5207c72281f881e529a2e2991a6020948b224598e928bf51672ac833a5a696865a28e0a362a28e88891665a054a72078ab281f86c61c894a68b8a64698082522c8950e3a4833a4f0962e5bf835e3fc8cbe88980d630996d5543cab20ce950a382950e1d49082898961ea609071543d66a59b8d8a8a3a2225998c7a3099675542cab22c396fe0d78ff28218cbe403a2262d380c688b54a71b1a07e1b2881e5298e920cea641529d4ce0cea642420a63d207c6ca81f881e562a96e3828e9255da64698082522c8957a2a88d8a8a3a22255c916731e8c26495481fa5b86ca81f8b0e1b1867a586a6469809f220948aea2c8a21a8cc94a6555950e2079522544a0768a38c7a4598c2654254a753e94a653a8e9255ae262556cd8a5609071555c6ca09487225d0a96e81f86c619e95563a2805e3a48e2638a881255a95f68c487320ea8fde5ce862e16d85d61c18dea7bb84c277a55575568aa2579973e52a9072555a0863628bed579caa22c395da55aa28e36295c228a8ac23f7a0865ce900e430a67a366a1fa579561b5338b0e58694d653e933e52994e60ea8e0a3a48d9e86d561b5468e92941551b941834254655c70cea67d556d4ea57d951252a9559546d34a52a933d53fd4021d6938152bc2821d5a2da5cf50839358752420a26152ac282954973d529d4da1d494d5163cc7a163549b17085dd523c4ca136845a32a447307181a211c54770d0943d51bc026601546727096e150ece5a8988cca59753c34d897163a6970d4edc2ce08f44732db84714d8cea63a497113dfe7ba3df82d94cbe356) (ReplayFast.packedGroup 6 0x3fa8fc29eb98428a2866a9744adb47691de20793f20a497ee6da906e038a1061af8dae90688962358d7e089866a05248970bd826609d825a098825220793f247691de2b28ada0a49b6a36b80c604283026058ade2b88b262a98a9a60b886620c8a263fa8fc22258976603a28a08d4adb59397de0bd826609d825a0c0a2e247a8b023628cca03f873a1c5831232f986a2b6a2a63bf9fd1332d1ea8b88782616a07e630a07661a4cbf0998276362878219f87167e48dea8024adb2b6986a81f879a3ad8c639c780fd2b6d1ea1e0831281d80fe3b098c12afc31247a4a6b37d83e5207ca6a550881e2af97de31887661db97be61a91ea367a10a593a39609d87261e08b165cfa07641da18a4308b5a4888ad9318e10a593a39609d87261e091ea2c5a07e1b2986a203a0763b08adb8b898c12afca6a5509392207c0fe2078a6a550a94646297bd29ac1daa43872629a986a1db8332147964d29ae1ee28cc7261e087761daa35ea3191ea28d8b222c98e0a35282761638c6aa3698c1253d3fa610484797b9861207c33e593472f550a9b617ec7621ac8f910f3cb0e987413b211813a4094277614827603f85fa0f3827709d964a842953e61c827659286c31daa2061c9a35e1dda20e0608c6917ec35254f43cf03f924a09d964a895816647591d21e0a632a5c819e6048d16207a47660f42770f3985e1e085fa5f6833a54f834603f86ca1c991ea5cf907a3f6834242fa79a41882767d08d165ee983e62da35117ee2b24e4a8990f3c346a78427747591d21b0981217e906e95682760f390625ee45fb47491d61b098126148aae7328d161e0899e8ed900a84f8aca89b964a41897ba17e995661791ea1dc90423b098551b0c0f24728c1a84145fb5f682820f3c4de47588867328d165f691d21e08aca614a27e2ab881e2678b4e402973a17e8b5a0f386820ea9eae4088eba61745fb89ca986062a10517cc9ca28c44b70d5834642343eb0dda2dd077cabe07743b704f90290c6cc629df42bf3189ea909ade8a81484b673841ef07b93d1077c26a40f41d30fa872e0778a6a074427b2aca409074c5fa9918252077881a3ae8e8a418a6029e6919a0af8b2207499f668d95fe68f98ce6489a22412907241da0868628a2693599ca30c9795074e6022c88b020af81de466a79a41885fa20187322068eba3a286c207485f241ca08609e835e64596f26319a1d09ec35e34541d30eda6022c881de466a79a67e9a3a5c299266898c7a09e835e1638fde3fc8ada0748cbe0c6a57a40146c357394ee58095fa631957d17ec5fa07788061cc881a3ae8e8a418a6029e6919a0af8b022c886c22ac833a5c596e65c3967a5a589aa332a3191b0d5d65839606559958625395f117ecb0e0ed81de201873299182522068eba3a29062980a79a4668b220af86c23508ab23a08ece17e96f655a925517ece0a17ea3b13b3d66a5a196e2345955a60a4e835429699350d4e653e94da53594f253a894f3678cca26a8aa28c546c399182520ce86c23508e82495894e57b4e832c38c7a3a0a07655e4e83382a589350d576345894f556973d1b0d5f6576960a2a8984a822a3b10afc3b69808ae69e681de418a6b22068eba991a8ee2b286c2096a27e0afa106253a906062a0f1260c9823eb8cc640e8d4139ccd8e3b649a7068a3cd0afe6b24b2823e011810611582bd253d1b239c804517ee14250e45f3382a26239692563329885033c22a08f894e075408f02380ce51c98ba52d45ef76185ee17c85c675245d76ee85d66e4408f02385fa67189a667c4e7311581492f7e5ca42143b70ed81de46643d384c8a250edce720ed83d251d9921163cd8a09592e50f4c3b60f48f9a50d872e0779f4241343d33e683b60f495c60fa8e0a3a49256163a3f22708e0a3a48b0e8e5a96e15d988261f8d8a84e8c7a646458f1cb93824d394024e9907e40697368b890be50a89aa84e43d30ed94cea4043b7077a8d20ed83d21cb81de7d09a3652e857663343d339c872e0779f42077a8d253383b6a5b858e3a083d20cc8bdd163c3d20ab83b6533a3250f4c72e07783d27d094a60eda10a9a395f90f4c72e0779f42077a8d20f483b6533a96e3a0858e2f7d67215d9701163cece62c98ca2f7858d3b3cf7e1cb81de949a26241c9076821a18a3b3857657e979267ca39630c9a1e95b99c53b3cd9e4304e834e58c7652d858e52243d3077a8d253383b668e94be15d98d10edc72e0778e827d094a696f83d22ac83b653391760d38d9e50694c231d94921d48cca2c289aa8c54e830f483b63e043d30f48e731cb8e712e9c9c249943d30ed83d2533872e077971653d939e7d0970e4f089c236781de8e5a96ea3496fa207967a2a88cca1d4a315159d0be094a8590edc72e0779f420ed834e2e983b60f481dea348e0a3678e922ac8b0e1cb81dea5b8a6a1594ba753383d20ed834e1cb81de4e88a6b1da88050edc3d21cb81de0ed9f42077a8d21cb8f363828e922c38a6a1cba96e2e98e73)) (q (ReplayFast.packedGroup 4 0x9d82562aa97de1a18b1636286161e7870e147431f20793f2097a20209d97de21195421e085b688391ea5ef835e3f7a13e989853261a425f21195425f7868609f881e4fc906a47691de1e0818e1cc831e3f88046225986a47a8d9e898907241da086862835e18d827616d825e8164897584831f477881e4fc91da063831e1e78846550986a28c8796318431f20793f2804984247691de063831e08da77627a982e605879e1cc878261a91ea382925a1e597bd211c81e4fc91da4778846a5ca63289ba2560a297ee60b9816059819e09d9842647893d211c8462b697de225964e1c997ee03f91ea09d873a19f8312362986a3698cbea35a25e1e698c232da0163789f9532fc8961c980fe5ef8cbe2d68c2a9c74cbf2258726a7c4847211881e4fc91da9e680fe32f97be9c78c2a1588b5932fe22a0968b26828894f2698229211c81e4fc91da477810a03881065fb8b5a2118b2688aa1068a089e6618856a5d397bd211c81e4fc810a60597ee09d8aa604180c62b697de225982e20c872603f91ea0c48d8a61a927e3858fea3f0a7ae25388452b6c89620793f247691de0a49b6a41b8dae1af97ee031810a03e80e2094825a09d98168418aa62b6982e20c8a26) (ReplayFast.packedGroup 3 0x52aa9ad225e89e097484709f881f1c9985909fc27e0948782097a28e9e6983109fc25e2a88b061e0a22a60c899e20c8b4e4048fbe09f96521cb95461b2a1f11cbc33a097427f0978b061e08aa288a98322678b4e402a13e281972683b8d9e47a9546989827e5f097328d1984518de36a387a2050c7e14a0bf425f097964e211a4e203f831e81f98690c7c846550831e5f78686097964e93880fe1e087269e691ea60b8b1a81d98c23b0a54648897be52a8b590c7c846097872e593425f82b884655097de097a20209d831e61a91ea0c48a3203f431f47a831e2119542097a202))) (ReplayFast.packedGroup 2 0x8470978782211904a9e68a5a5f490965f5484790c825e5ea876a337a896881427f225827e211825e1e08ec21c9a79a8dc964253482568a3489709f8ec2a72827e2118896204cec247a825e1e087262049f42488876219e8b5a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,18427031855117),(2,67205180),(12,1206420780084259341287056),(23,49349180),(24,27952979976),(26,55399466),(27,2217327442460668109328),(35,16520107335761),(36,4866742897996469257),(40,8670640303837831),(42,4439367835568378503),(48,6977933679333511),(51,3590998261305512070),(54,524607676662008246438916),(55,4758337235311401481),(60,27026076295),(63,25814925356),(64,13836010201733),(70,7754327135428745),(73,13766483845257),(74,4439367835581750919),(75,32132909705),(78,2272956225641032262794),(86,1847705899546810028072),(87,16524545476653),(88,17482177905228),(90,1884671939797924993054),(91,25270724624),(92,11842336374849),(94,3681702606172103232),(95,5480320963568475657),(99,6838846670840452),(102,23529861777),(112,4618488578794394758),(113,105667),(115,14179607584911),(116,98989),(119,7755223844334725),(123,2346345298502241243145),(124,3609507099540793993),(126,9776440549896),(128,2217435532710757042752),(129,2226512670303065217545),(134,6765312381055497),(136,8317830725400593),(146,32530851479),(147,24601241747),(151,45137964),(154,4620287245058893869),(156,28496965781),(157,28499290156),(158,12393711870976025),(159,3482839366757552684),(165,41756302),(166,6838365632402564),(169,1144938179531868030207138),(170,4367733418487251569),(175,15147331836069),(178,6520674013221508),(182,24736245896),(183,1995749427243638925457),(185,49367685),(187,586208347920316429988619426),(193,7367300248048260),(194,43323949),(196,8744173077047),(198,8495679029725841),(199,2032533067233792928316),(200,41757838),(201,16868546303148),(202,1995857725152438591620),(203,3501489495469528196),(214,4583130353958453829),(215,45666839065),(216,1033992067157398921222),(217,66970319),(218,199463),(225,34423548600),(228,13654562178339844),(229,30646816933),(230,15691170269828),(231,30645766788),(232,62773805),(233,12666431099431),(235,2616245391560315414),(236,3465180049303437351),(237,4006951485453719183),(238,20217232912935),(239,7017952859361398823),(240,1182883855357919393812),(241,16518482035216),(242,32928518309),(243,1182883855496567103550),(244,23389877344841),(245,15828877659782),(246,15829951401606),(247,15829952974470),(249,9018628735303721),(250,8530454177733291),(255,51726893),(256,4330644124899490833),(259,13150294198927),(262,34283296927),(270,12531015438503),(271,11773486375055),(272,15695472822345),(273,8317820650936849),(275,14248465210507),(280,31591069871),(281,16103756617354),(284,17549684982929),(287,16243074091053),(290,11565311006345),(291,25281507977),(292,4620001234596682276),(299,7048439730082438),(300,3824127777758801424),(301,11222518907457),(302,20218434833926),(303,4330717661055984144),(305,31859231381),(312,6414430475682367),(313,4620674144320191650),(314,7261750336723520),(315,34272272042),(316,31870002859),(319,13378805574179388),(322,16792833575060),(325,21246320764),(327,17549017307295),(330,16524807329423),(331,25684170407),(332,34272270495),(334,3465178944296222783),(336,16380782795430),(338,66968735),(345,1002518575387447474288656),(347,25278107813),(353,24731742225),(355,4512205964880409),(356,32274487341),(360,3909869264183305),(361,32677140652),(363,2021522501789294601),(364,23116163628),(366,16589229743761),(368,32528492178),(373,3320923432240312328),(375,16792833582244),(379,6627330270242877),(380,17626474847949),(382,98999),(389,1071571583011993445396),(392,1182882868063986015758),(395,10911423485731878),(396,6133853018201734),(397,13080231231108),(398,10913279717174822),(403,31852922925),(406,32130567823),(407,8316180130506860),(408,13081444705446),(409,2310174889756229999278),(410,8668368259077782),(418,14179207298191),(420,32408688293),(424,8947705527435806),(425,104124),(426,50687657),(430,4582918419581820480),(432,25949191825),(444,37294097),(445,16524804968613),(446,54625934),(456,13287730782332),(459,23096999449),(471,24473325199),(476,9022071166561945),(477,50687647),(478,2254794616010715668),(480,45154860),(481,2226604753794581728388),(488,48062111),(495,6767926819455033),(498,17480562573870),(506,6767923045626409),(512,3482842190580051500),(514,605617779863139998005268),(516,2226315501968748730399),(517,6886012573481468463),(519,63275673),(525,8457464687166064),(526,2272956120020000248452),(528,8493686172517538),(529,242535204123139493217003647570476),(530,8494098758861986),(531,14872049166469),(532,15696548434117),(533,14595962014340),(534,15695473642116),(535,15696547383940),(536,30659676804),(538,5851778945556),(541,8142461599575702),(544,28685572020809),(548,7982888557129),(550,2217074468894458306599),(551,32274502860),(552,4637526219186056329),(555,16383207117454),(556,8316445585842697),(557,14868013200020),(564,8316449343953416),(566,1922161243475599761030),(569,16108059989642),(575,2310318100881637935),(578,32274486981),(581,8812409389685445),(582,1140252706465952022758562),(583,14664816235153),(584,31730014916),(586,17481641034312),(587,16520105230924),(588,17487143961128),(590,11759152459977801),(592,13426105548831),(593,27832958609),(595,6168417304645764),(596,4330644128664934942),(598,24608591001),(599,2310320025832297020),(600,62496963),(601,14321487285390),(602,16589230005905),(603,16383207115918),(604,16383071587470),(606,16520376848465),(608,2310319823440092749),(617,6168417304649348),(623,4476193597595150),(625,27836912270),(627,1155123350046239914009),(628,26757640840),(637,4620003017544997384),(644,1848138525760841613336),(645,9023441780895789),(648,11970670340647492),(649,23376050819604),(650,11970670340647444),(651,44124821),(653,13081981310098),(654,32805067465),(655,23380216818244),(656,4403550145197713540),(657,16796599290004),(658,15146918432933),(659,32397162671),(661,8988814832395426),(662,27833745041),(663,12428683905358353),(664,32397163708),(665,17549015999641),(666,6520538316996649),(667,33200091784),(668,3500503713500958852),(671,3681987377532010513),(675,13215383746624),(676,33200097945),(677,10464720371777),(685,28642218644),(687,6060450798399020),(691,8948394743844880),(692,13214578440289),(702,10462028661265),(711,13378805574976060),(714,22962928652814),(715,8597655102957580),(717,17616926231193),(721,1995748863672387177604),(723,12393708111573072),(724,5569592818958878),(725,16518488326696),(726,23129511976),(727,32262669953),(733,16524275454120),(744,4617678648885140010),(745,310085840761616112213843473),(746,27025822361),(747,7470652195152009),(748,3916595128752738948),(759,12597579493392),(762,31062339734),(763,11970669802986004),(766,66930335),(767,6766620068577311),(768,26757124263),(770,8531210899129506),(774,27835835019),(782,51728549),(783,30651019941),(784,7472856573456960),(785,31853726340),(786,6132539005885471),(791,14175569224269),(794,3429362909098091658),(797,17486997160464),(801,16934843550870),(803,6767379208241197),(804,8950046561452608),(806,4367980190405057186),(813,32274487468),(820,8950044011298832),(821,6766965536346129),(822,17555875529890),(823,3529349403374287360567),(824,13766483585673),(826,3627838087874552458),(829,8454159963554335),(831,8950045889577497),(833,4582425149025845311),(836,17487022103726),(837,28507678796),(840,17615046115373),(842,1163698193149439382459524),(845,17480561001000),(846,4582918413537811520),(847,4582704008367738945),(850,25546276491),(851,6062590103159340),(859,17483251647060),(862,4602237942708659886),(863,27971127435),(864,15690886306324),(876,34290362002),(877,6626916070094905),(878,34426713319),(880,8140671397224086),(885,7048430181699601),(899,27836890769),(900,13414058937314863),(903,6168419049741956),(904,8988602092302480),(910,13378874294458428),(911,2310249450928633876),(912,23529857599),(913,7188482488304153),(914,16661571261090),(916,4512202603405332),(917,13449243309435966),(918,13449243308645438),(919,64345812),(920,13449173917031486),(924,63810231),(925,17626477227246),(926,17626477227198),(927,1211143742593697291271330),(929,34291178686),(935,1848138245111037591568),(940,16524806544555),(943,8948807060708368),(946,30646815381),(948,203559),(949,32274470565),(950,64087735),(951,4330717662125793816),(954,29980962960),(955,11980319314085),(956,156196369766274334317391816496260),(957,201485),(958,16868812359828),(959,32931145362),(960,16868546291916),(961,4329025233484001297),(962,156431),(963,6146716136868451396),(964,25543124622),(965,32528492181),(966,16790412388397),(967,32936921749),(968,67239607),(969,4620146100099960985),(970,49903794),(971,32945592030),(972,17624448724609),(973,109244),(974,31729752721),(975,16452051345033),(977,32140267688),(978,524902932689793821971462),(979,3826243865606654528),(980,5316783586016496644),(981,2365623243551979696296),(982,16518491996726),(983,16515248194093),(984,8459533256576677),(987,8670639495410326),(990,2263732745781706297988),(993,222005),(994,9024753373904034),(996,50691256),(997,16593125219017),(999,12939701855364),(1000,2374720197589355556502),(1001,1163753641890677153403524),(1002,16518489395344),(1004,13838566896273),(1005,16520779472969),(1006,1182864974176614953352875),(1009,4620001372040874004),(1010,213837),(1011,66970350),(1012,211791),(1013,28329629755984),(1017,213885),(1019,219989),(1021,7444104811786046486),(1022,25549431961),(1023,7732335187937758230),(1024,9023445019983949),(1029,34274891935),(1030,220001),(1031,25809665553),(1035,14384828326025),(1036,16317982808177),(1037,2264039697964074370210),(1040,13449174318341663),(1041,4511953608862442189),(1042,13449243306257967),(1045,13378805574973505),(1046,1154672144073722192916),(1048,50688175),(1050,41755271),(1051,48050836),(1056,2310320021797884441),(1061,4477020381945421),(1062,8316178223094308),(1063,51207214),(1068,9023988852352533),(1069,6415535501557398),(1070,32122162831),(1071,28491950096),(1072,10915271640109599),(1073,13420736840208),(1074,13414058937318455),(1084,12667243753517),(1086,1948551218563944980),(1092,4511584128114708),(1096,2226658904811106280068),(1102,3897595982427271825),(1106,16516066099265),(1116,16524545464485),(1125,7507628783387807),(1128,34288797329),(1129,26213909017),(1130,2761349873157849128),(1131,16587611526801),(1132,17487010552974),(1133,25684171943),(1134,605636479971047366762558),(1135,5075431464141328),(1137,33618519730),(1138,13837351069841),(1139,16520106039405),(1144,27824829073),(1145,32946899097),(1146,45152300),(1147,2217327018047162318865),(1151,7049818553782918),(1153,8458432946446984),(1154,51165773),(1155,4511584128113225),(1158,16999530716318),(1160,32397162665),(1161,4367733418490394670),(1162,9291426235685385),(1164,8455809230985765),(1168,4331774300477556880),(1173,32260022326),(1175,4619017311823659088),(1176,2346020511356527639606),(1183,23380213668425),(1194,64072388),(1196,33612737226),(1198,7517220278423836749),(1200,4402422312391178252),(1203,6767379208241169),(1204,8458843634057812),(1205,25953925289),(1208,64346835),(1211,8601228519961133),(1212,16580757228676),(1213,13419650515487),(1214,16792832002105),(1215,16246159464973),(1217,25953925273),(1218,2346560696264755838036),(1219,34423795353),(1227,12427655529667086),(1228,22860061229),(1230,31720032301),(1247,14868147417735),(1252,50687641),(1261,14318521625233),(1271,8460704181212815),(1275,16242537164845),(1278,34291180239),(1283,7826077123959979),(1289,3609293166261606966),(1292,8422763500478607),(1300,16656067552917),(1305,4620281192909929017),(1307,13766482534537),(1313,13079560617005),(1315,605618033157705097588813),(1318,4404040798364584082),(1319,31724753965),(1324,1182847721010468524564),(1344,6767928974275112),(1345,1848139093323991232521),(1355,2996179539601416),(1362,2310318100881632815),(1370,1182883854051840650772),(1394,16516072374829),(1412,66928278),(1422,14868151087752),(1439,7327708281582097),(1459,4330503389428617281),(1462,4367980190407951522),(1479,32805857940),(1480,524930602805904386298886),(1481,16518620176438),(1483,12393710260369481),(1485,55933081),(1487,13449243309403679),(1488,108220),(1491,27560583819),(1502,3826100923738925065),(1515,16383207118025),(1522,48581252),(1528,4329871034551671350),(1529,22724555409),(1530,34290130110),(1531,109209),(1532,16247378249867),(1533,27824827531),(1536,52239814153),(1539,7262026312229420),(1546,13449172703538735),(1554,23381424777748),(1561,34419863703),(1565,32939009701),(1572,4330716840452742720),(1579,32397160111),(1584,16520099977824),(1596,67239583),(1600,317508596054008583473405183128),(1601,8460085422793353),(1603,67239614),(1610,28639051417),(1611,28671616526916),(1612,4582069452442730015),(1621,66945719),(1642,1182883855358449708575),(1643,9019867572283520),(1644,12048903512712),(1648,4330928486095037005),(1653,17626474601164),(1657,3826349694823768708),(1659,66928270),(1666,1912738515754624294532),(1667,25547325073),(1674,34290114223),(1680,34154315905),(1681,16316483772941),(1684,4294759441364491396),(1685,16868142848172),(1690,15349182394413),(1693,9021511193108497),(1694,23398010502),(1695,28368513673),(1698,15349182973993),(1701,7436156620010020),(1709,32140273314),(1710,8318858279798797),(1715,1959036859198928617502),(1716,16518489899566),(1717,32275021486),(1719,4330928488111446597),(1721,34274895007),(1722,25811300496),(1723,6849877466760380988),(1724,9023991549872256),(1725,39489129993),(1735,13833995626641),(1747,64072345),(1754,48050824),(1758,4620002198548437053),(1759,8596276683761160),(1760,66928281),(1762,8456226929148440),(1765,8460565671421100),(1766,6849983777411741756),(1767,17548074373785),(1769,16317440954536),(1771,32677943980),(1775,34275419306),(1779,28105083524),(1780,14678217186379796),(1781,9019868109144105),(1788,32274487491),(1789,195425),(1793,66940575),(1797,27954520585),(1798,13378667732582957),(1801,12006680017542733),(1802,9432437527678468),(1807,7507628377325201),(1811,8316590541527564),(1819,17617462034477),(1821,17480965242513),(1822,8601227433630250),(1842,7473339381658257),(1844,12664957903493),(1854,34426713278),(1857,16792295131284),(1860,24283238679125),(1868,2051487102957728377993),(1869,17623904485421),(1870,8601223675566097),(1872,9017386928985620),(1873,5992633125324820),(1875,3320429744669083673),(1878,7331017712019536),(1880,8315216174537236),(1883,12667513293465),(1884,8597655108790314),(1885,12393641540890701),(1887,4257884226795365421),(1889,6627330270242872),(1892,7472301448931359),(1894,45174437),(1896,32274501292),(1897,6020791612624887310),(1899,13426084557329),(1902,8316178223094285),(1906,16731107859630),(1912,16309646347919),(1916,8315766739854381),(1917,8316179056717869),(1918,3429009824099616799),(1919,41759295),(1924,43328142),(1930,6274095885855244),(1932,3393192122308909581),(1937,16588959996561),(1940,16518488334432),(1942,16792828307501),(1956,7191033435953217),(1957,8601229867436140),(1959,3681703568247914526),(1964,84617),(1971,48050709),(1972,13421542163009),(1973,16237672551956),(1974,5922332856618116),(1978,16243077705773),(1981,9020141376438317),(1983,9019865685884969),(1985,24471489167),(1991,8597654033425965),(1997,4439367835569164935),(2001,31724750893),(2004,8492854410516504),(2009,12254926890029),(2022,8315765904661028),(2024,4618383715553279027),(2025,7444458926604590623),(2041,26267918565943),(2052,32400817809),(2063,8948052219445825),(2070,23932512403),(2071,14868144796308),(2072,34426713326),(2073,109204),(2074,14252096446097),(2075,16863704746628),(2076,24736246920),(2077,2310320028923227679),(2079,130753),(2080,3500503712831706249),(2081,213845),(2083,17205148868255),(2084,9017386945763860),(2085,17279518606498),(2086,4151347050875278498),(2087,8460704180427947),(2088,57750149),(2089,1173624208233972661308),(2090,24736246932),(2091,93855),(2093,26486067365),(2095,215893),(2097,7294593028132999),(2101,8495681051632267),(2102,32805062804),(2103,45174949),(2104,28506688165),(2105,27432946341),(2106,30646815364),(2107,25945780884),(2109,13449243309436014),(2111,8456229615600152),(2112,8811376984816277),(2113,6836921314907270),(2114,50675353),(2116,16318115461330),(2118,2292234641039718455),(2121,28636704409),(2122,13449243308617247),(2124,96277),(2125,17212399777951),(2126,24206461151824),(2127,211839),(2128,196449),(2129,16309915047562),(2131,4620001234596714541),(2132,49888918),(2133,49888921),(2134,8457670029787713),(2136,32274502828),(2138,16797136956052),(2139,14252096437905),(2140,8950045085040664),(2141,6836922120737924),(2142,8989294401258658),(2143,34276195993),(2144,34423795863),(2145,17005177570466),(2146,215863),(2147,4620674419475448994),(2148,2162420405603339437218),(2149,9023992086743168),(2150,50675350),(2151,17620690103961),(2152,7048441743351945),(2153,26749511816),(2158,17626475638968),(2159,34272269471),(2160,4620003840698401357),(2161,12006680018595920),(2162,66970271),(2163,605636479971047367548990),(2164,7191378908192300),(2165,27432145540),(2166,1182342260393806694420),(2173,27824829063),(2174,8670227180917398),(2175,33200091796),(2176,109189),(2177,49888910),(2178,54353567),(2179,45956753),(2180,6849983639568037973),(2181,16247379041997),(2182,28494080647),(2183,7472853366680201),(2184,1182847721010469317140),(2186,105108),(2189,16588957899428),(2190,24607800977),(2191,14664681468548),(2193,53839505),(2194,14868144796296),(2195,181071),(2196,4330716830105901632),(2197,41759374),(2200,13449243309407287),(2201,16518489919584),(2202,6836922118378628),(2203,6836922121267857),(2204,22722979985),(2207,14868143219335),(2209,7473339381654148),(2210,3735817411837107844),(2211,4510276845343252),(2212,16864778488452),(2213,34426711278),(2214,33191962760),(2216,53835924),(2218,8948392319287853),(2221,17555867409094),(2222,34426708655),(2225,3500820990655270020),(2227,8947293218177560),(2228,17479208567350),(2232,105148),(2235,8455127417544800),(2237,32931145365),(2238,33199580821),(2244,23380216818196),(2245,605636407631978352910398),(2247,15696548432533),(2248,28494080651),(2250,32928516740),(2251,32928516757),(2254,25277581357),(2255,6849983639559897645),(2256,57770644),(2257,27833753247),(2258,2345876149121395522606),(2259,3140566961284995097),(2262,31724756653),(2263,50675347),(2264,32399241873),(2265,4580732652745949712),(2266,49888915),(2269,16588416033422),(2270,67207870),(2273,8458914655447184),(2274,2051487103508289498246),(2275,29712021674),(2277,55935641),(2279,8460704186473646),(2280,8948808931115583),(2281,8707133160381090),(2282,3735817413582200452),(2283,12393708110518857),(2284,12393710260367437),(2285,12393708110520397),(2286,67207864),(2287,4330643718895084056),(2288,31854776485),(2289,5568012673384990),(2292,4620281192892877332),(2293,8601226628323876),(2294,8601227446249517),(2295,6486164060527147),(2296,7331290688813101),(2298,55937177),(2302,53578377),(2303,1173570164832963957310),(2306,12393711870980176),(2307,4329871177762783271),(2308,12393708111568457),(2309,16521162434625),(2310,55675529),(2312,16524814698700),(2314,23532479111),(2315,6886012574018337839),(2316,25949978257),(2317,10878116200984),(2318,32123213455),(2319,14389802781321),(2320,1792492405290978055300),(2322,14934711012484),(2324,16455824414833),(2327,20218434833935),(2329,32408962705),(2330,7259959083209865),(2331,32408674952),(2332,16447352950406),(2335,5357928894443536),(2337,16520780027977),(2338,2272956331818946997391),(2343,8953350883729059),(2344,3609645009848277568),(2345,3717733470827479055),(2347,16448428265639),(2348,13215378472977),(2349,15829951401609),(2350,47795849),(2352,6837817086647940),(2353,13288140271279),(2354,7365098001992836),(2356,34560639145),(2358,24473325735),(2359,17555875537058),(2362,3104046132817582110),(2364,4581578658210390537),(2365,65632419),(2366,6766277552030272),(2367,13215385843776),(2370,6874167943152192),(2372,2273100658525699920039),(2373,3681987383844184640),(2374,2346201676996749065768),(2375,30650223253),(2376,4620003024524319292),(2382,17551302418065),(2383,3826243522003241536),(2386,14645507924205133),(2387,6874167928717337),(2389,55937172),(2391,29847547545),(2392,8636831934548116),(2393,14320680120977),(2394,3609646665553687049),(2396,2219576780765041172),(2397,571653829645508573959627406),(2399,2310319197164163615),(2400,2217291276224692521536),(2401,17480969945697),(2404,8458293872984109),(2405,8315765922256908),(2407,45956758),(2408,55915125),(2409,27017947271),(2410,1681505132091699915806),(2411,14868013200017),(2412,14589773260865),(2413,10877037232705),(2414,28507736708),(2416,25550745665),(2417,17617467277377),(2418,48055961),(2419,8314801683179532),(2421,4620003023987448376),(2422,9023990731393548),(2423,8458288504265240),(2424,66936493),(2425,7507624615810182),(2426,14539958843371039),(2429,11978433175173),(2430,11759356201950751),(2431,3826243860237945368),(2432,112813),(2433,17693314196110),(2434,6849983638754591277),(2435,8987161403160715),(2437,16315023723157),(2440,22722981000),(2441,13449243309403695),(2442,1809849245807619275002927),(2443,28636689032),(2444,7085412153373329),(2446,7331016101371945),(2450,13414058937314847),(2451,4512343800444953),(2454,7469545150251551),(2455,6849983777409636924),(2456,32927468164),(2458,13378874294442541),(2459,17205419924107),(2461,8812954574738578),(2462,12393708110519885),(2466,32677944012),(2469,5921439236297348),(2470,14592597373077),(2471,32274501324),(2472,16524543891627),(2473,6414433838246543),(2474,34275424426),(2475,16524537594557),(2476,49371811),(2477,4006810749039628455),(2478,4439367835583327367),(2479,31854774933),(2480,30645766805),(2481,8989227832695505),(2482,28507738309),(2485,8668436978551961),(2487,3321064861379665544),(2489,17620688266905),(2490,8947292807660063),(2491,8454709719368223),(2493,32132375176),(2494,4620283259334492276),(2495,6414013982600223),(2496,16383071298190),(2497,16379843269262),(2500,11980318490689),(2501,65894548),(2503,16516073439297),(2508,17557083483823),(2509,13386365122439228),(2510,6886012574018330143),(2514,88724),(2516,66968759),(2521,34288791215),(2522,10462028661279),(2524,13378874294460973),(2525,32400286350),(2528,11976548844077),(2533,2310249451334432788),(2534,105153),(2536,3681703153774919711),(2537,16317309628629),(2540,16589228957329),(2541,7047332682039839),(2542,32927468181),(2543,49903779),(2547,67239599),(2549,23129574037),(2551,3609645559735943199),(2552,16315023723140),(2553,4330717392616596032),(2554,3681987379683697216),(2556,4618171230080490025),(2558,1792492405291380711046),(2561,8988604112669841),(2563,4330505730185798208),(2564,4331774299940685968),(2565,6849983639568040508),(2570,22995357327),(2573,66970295),(2574,16587212287128),(2575,55405747),(2576,6849983777409644604),(2578,32946903764),(2579,4438204548649929878),(2580,45173397),(2582,2310249452542392340),(2583,13378874293660205),(2584,12942122764932),(2586,32946890917),(2587,34291180207),(2590,34557237956),(2592,32943220915),(2593,3465176951424319542),(2594,13216057163830),(2601,158763983609865451238625671188),(2602,310085905487173550798829588),(2603,8458018987737105),(2604,4439367419895815815),(2609,112833),(2610,64342227),(2611,6886012574027259447),(2613,66970287),(2614,16587347287711),(2615,20217226874383),(2616,17625267663001),(2619,49361541),(2620,17620553760818),(2622,4329517264937441311),(2623,4511355059797308040),(2629,7190827289843728),(2631,7825802248416918),(2632,8460567284127789),(2633,28506688132),(2634,8246431608559242),(2635,49901215),(2637,48053913),(2638,2365477294646656792623),(2639,34276720281),(2641,45956761),(2642,1182883748497923013679),(2649,25549696675),(2651,105133),(2652,7226149641728657),(2653,16933231366806),(2654,1995749638349062213764),(2655,24736245907),(2657,22722978446),(2660,22722981009),(2671,4439367421650088597),(2672,109249),(2673,34271477393),(2674,67207855),(2678,16449638322343),(2680,34270642220),(2681,27022144150),(2682,66944129),(2685,4620672901190340775),(2686,64072340)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31009,get4 s31009 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31009 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4de965a0d5a9e109fc22e05a825e0d1834203fa07e4ff422f08b97ee097827e14c8d4e03f4533a70822d09fc22e2c8827ea3180fd09fc22e05a825e0d4954e43a90e61e79c3d08bc25e47a8b0e09d8aa2362827e03f83520d1871615a822e5349c0654a8532094a22a54d825e1e0879e152a2063308166067953a4cba67914cc67e09783460d494d22a8861616d853108bc59a09d91ea362825e09f80fe0d187162a8878204285ba450913e1b0a22a2788252096826208ba3129e58166269a28a3f78ad658c96463f49da617e46c3097827636285ba0d18aa21e096421b08252098a312679a08695296451b0c25e0d18b0e36285ba042835215a87162a8878286982fa2b986c22d3900e3f99aee17e46c309789aa25f9652a01964516ec25e0d483466e08569166c27647a8d8a097827e03f83520d1856a166963e6e09531166c27647a8d8a097827e03f83520d1856a1c58782483859a534953688a82528c48e3e1528e0e3f78ad6330953a3f48939166c78247a8276362825e483827e03f83520d1856a2c3859a2c99b8288aa0a2094a2868c49646821900e904459b6e0964115ac16a097878247d91f2553965aa5ca63260e920e608427f47a8276362827e81f816a09782762a887821c9a79a60e920e60882f621182526139c268c4427f81f816a097954e0ce86c2596418f1c99015060e346071919505ac18203f816aa708275060c16a09d825e0d483560d1827e060818d09fc27e82b94d109fc16a5fb8275063d7ee54a418305a82762c88a0a097878247a8b0e7f990723f9827e43a90e653493462d0a20241a8f36415818e1b78d861e58afe2ae952683f88c685a8562804a5e62d6953a06088d68dda1d298a427f0978b0e05a82766d38d86415416b097816a03f856a09fa0ae0d48abe54a427f15a827e05a80fe93a825d15ad1ea15a827e382816a03f825e1e087160c4a85a7b3963515ad1ea15aa0ae05a80fe09783120d593d915ae1561cca94682b816a03f91ea38283123939c76895819e097878247097aa5f5a972a5297d10b8c0fe09783520d5934509fc16a03f8346097416b05a827e0b8856a54c42e34e485b905acc2616685ba1ab8ac60a482e20948fb205a91ea38288020978aa21e08d8a9e5872e0d0870e8b893e5200e8fa097459b309856a551859a09491ea09787823828d8a1cb95362c9a3411cbcaa22c1948d166d5460978aa21e091ea3828d8a8888c7a9e6953515ac72e05ac5ba1dd827e0978aa22c1878258f816a4de856a59489c22d3900e82188960978aa22c186ae0a48ac616682e115ac27e16e8776309963d05ad1ea16e877609f963e05a856a17ecc26594456b1aa856a2d6416b38285ba1dd827e58f8fb2534878217e89be9e6816a16345fb16e877662b963116ec7821c985fa36785ba402a13e200881247a973e898a62683d8732330884224f8cc629889bf594a4325f0493f591a4325ed4843296a7020689631204c5ba402a13e17e8782204884216e900a84f85fa1c9825e1e0937a47aa2621cc834e4c194d1225c34e534484347aa10a16e900a84f85fa36787261e0a62683d8842549a34654e8cc6a369545210c5fa367878216e900a84fa0f69898726097a34e097a3460d393eaa368cc64fd480309f825e20093e20d0963e842834e54c480316e900a84f85fa09f8782200963e204d73e47a48031e0a43247aa6265ec45bb09f825e1e0a13a204833a0d3a79a16e963e4f88a5a60345bb0978782204834e0ce87262a885ba4de93e68d7876a881a67a4faa34606a8c6916ec78209788120cea13a2a885ba200a3b226496422969825200c25e1e0965260c8a5a24f45bb17e825e204833a1c98aa221085ba1da92d620045bb0978782590963299e85ba591484347a87824208c2e2d648131e0825e84e827e210881227f889626f49ff1e0825e84e8aa28ec899227fa79a60249ff1c98a1a8b893e6211982526fc7260978aa2286878260693f69e6884660c893f99e9845225c81e2044847a3b99e5204c27e1e0825e84e88422a8934654ca79a54d89aa99e954654e85ba296952620494d1210c25e0d089c226b8996211a10a43a90e654c953654e88425514847591913e58f9142594884259045fb9e697d209f97ce0978aa22c1878247a8e0a30992565f8a3b24038fe6884459b09485b228a427f17e88460978b061e0827e5cb900a84f8fd234788861c991ea24f889628c92d62d689be5cf8cde166a10a8d1812627f953a59f93e926fc25e17e88464f689be0d0963526fc27e0978b061e0972e402a13e21185fa47a889628c893e881a34605989be5f54897097878241288964f6a10a0d3952928cc25e1e097aa4f5973e58ca10a0d3952524fc7821cc876a1d9a26222597a9166c59a4de484717e91ea0978b061e0827e5cb900e821900a84f8fd2211889624f973e58c90621b2835e534493f0978b061e0972e402a13e22597aa09787829e690625f486ca8a3825654a48971e090424129635) (ReplayFast.packedGroup 6 0xf7c56a1be83461e087162c3803e006803600a835642383de1e2a5aa0d4831284690de96891690f7c4ee0f747831e5a15668383521e046fb15a88121be44ef0dd837a13b48134ca8b962e38b822dc881215c9225204c7968559a0e449834e433480343b9b4e48447df0ce85691eec35243747830d5908517bc5ee15a8eae1bec34646145ef15a8ea23ab85ed1b7c35243d45ef0dd837a86f933515ac56a17b83760de8e1693d870a1e6872a48586c315580fd17ece1693d447f0db837a11f45ef0aa928911fc47e761456b11c803a0aa928a4c8931a3a58b8e0dd836e2dc846a4ce8d223568cad14fd0b28f49d6514cc3760db837a14c447f0db837a17b8db511cc3760dba6b28ce80fd0f7c3760dc83dd0aac7260aa43df92781a214f42ab074818e0dd836e8ce42772d8a39d097e5e203f422f094802d071c01e1b381062b2a2724dfa7fa08a41c300783768b140c321e819603040438f0859900ec72a03f402f9d280fd007c47e070a24609781c62ce88220078b8a2e480422e6803a2df8b6e00b82764a5928e49d82aa08b9102957a3ea17099e64a1926e94fa28e483825218485ea89c9eda787422f2df8b9a2e48b6e2e2825e11f82764a582aa070a24649d928e2aca3b24038fe6821920a08b872a4a791ce0d7856a4a1427717e825e0f782764c543df0f7a93e097847209dc27615c909d16ecda65fa43df0708276427825e71d83de15c84730d191810f7c25e15c931509dc47e070a2460718b3a007882a0108b9a209a06a11c89a625c86fa330897617e82ae957a23e09d83de16e93250f7c6c248283de3a883461ee91522ab8d9e1cfa3151b0c1c28919e924b745fb08b872a03f858a1b0422f08b81c2097a2466fc422f07086de1e081c620a85fa0d1835208b89d6959a16e43845fb07086de891825e4c592de31e931d08bc1c21b7878289183460d487ba08b86c24428c7a44a422f070822e0bd8252136a246007804200e802e88f85fa7b697e6458a28e45b47bb07081c645791e2441478311f81c2891825e4a5927631e929d1b7c78207082f6094847e071882a1d1928e1b7926e275a56685ba5091b7c1c2891847e49d920a2df8b9a2e48b6e2e2825e4a582aa4a3972e8a3900e4a18fe61b7478308b82f6136801e0108b6e9b086ce3e747471f687e67e146df15a929d08bc47e070a24609781c6007882a2e280422e6882600e822e119847226989724738ec669085268009d3e683a01a1ee8316456422f03f801e2db822d1b0c47e0979296856931517ec47e0978b8a2e48b9a2df8b6e0aa805e1f7929514cdd6277c85ea8f6447f09781c28918b8a2db81d232c81c6007882a0108b9a00e802e11f846681a89a6418872608a86c647f425f14c825e20981c6070a7b24689c7617ea54e4a345fb070a2462e28b6e07491ae32e847d14cc25e07091a214c913220792a514cc25e14c911a207928d14cc532097882607181c29ec909e4689c762768b3a208a24617ea55e8fa881e1ec923a49da53e267a00e1d3915917ec1c2891853209781c62768b8a2db9f52440899e074818e3b08cba44a8e92322a04114cc25e20981c6070a7b24689c76309926e4ad915e207833a441425f0708826071a7b24689c76309825e4ad8346457425f20981c6070a7b24689c7609793260f7c346464425f14c87b620981c6070a7b2427874609783de20981c69ec91a271da2467a443df1ed853220981c6070a7b242787460978ea22aba46633091a271d8b3a482899e0d1a3164388d9e957915109fcaae8eb425f2cc882607181c29ec909e9198cc24689c762768b3a208804200e8b7e00b911a45ea55e8faa24609f925209783de1ec93024b782823988a0620c8aa641f9eca8038ffe0ea888a46a9be914cc82607181c29ec91a271d91a509fce0a4c741c314c827e07091024228356446456b0718b3a208882a4aa8d8638d8e064ac4533070827e14c90c642b4533070834a76b44d71daa38d070c1d20078b6e070872683a85b111fc1d2063801e2dba0ea4ce422f83a847d070c1d20718b8a209803a2db802e32e8cae8ad856a3b081c208b427f2db827e074801e83a8b8a00b85324bc84d514ccb6e2e488228fa8d96074801e83a86ca2b28b8a0baa1823b084d7858872616c427f09f84d6424853245644d725084d609fc8228fa8aca0718b3a9578a0e209828aa4f82768548a9a427873209f8d9a17e86c216ed2524c085ba4a346c396183564a1929e2c58aa20f38ba626e9296309926d17ed2a60d5932516ec3124c745b37d180fd166d49e134c4d203f456b07189ca33b896114cc35645e44d77b492f50b8c7e2017427f42f90da43490a60c490ad09dc01e0108b9a387a255097d252367932508bc1c646c89ca1be416b135847e03fc22e097818e03f835609f816a4ff9b820b8418f097827e05a818e08b93fe0d3954e64a82762a88b060a2a25647c91f61e0a0ee094825a0989a0a16c984e8c48996871418f063827f08b816a097827e)) (q (ReplayFast.packedGroup 6 0x7d1859a75b81c2a61426b09aa3d508ee4ba08e44db13685b1247d5021a086961a7956d235c88630d48971c787125db48939f9994265b898e663488b2f1a881216e80ea2b9455211c5fe6a69b221799af917fc5fe6a59abd17fc5ca17f9b01210db2a6b185ca6c2481311d9a5d1f7dd7220487dd20ae36a82b85c286f48272099c9e1799c81209c5ca17f9c89208e1fea38481f7d990f217285ce751481318085ea8f747df11d8b2d1eee36a1b5a0591e0c01e2e1801aa12a5e61b746fb699849a6a4427b2548279188c47a18885ce360462312a9c650ade0920ad84aa6dc45f34fb862217385f11b7cb863be45ef17b86de7cf85ea7ef46df17b86021739f6d188dc8611d9f0117cded675e45ef7739d961749da915ae85277486e21739f7114cde661269c4d12fdf9a1269c8512dc49a973426b126826911fcade0be44738409aba69743736ab9ab22bf43672bf8bbaa3242ab4bf9a5909ed70e32096e509cc49a09a849e965426b1279cd5066d2ee75f9dba72785e6711411f7889e7a1749e3d034df1e7d9403f034803e047898626599f1047c4be034cc5e03489922669489034cc5e520806f27099d900fda1201b89ae67740373cb9a5500ac01e640801b0de83760aa856a00f802a455801a86f8c91006c2aa00f856a00690fe09a82aa00f801a43f802a45580d2047a13e00d9299047d29a3f7835e8199281034c03e0aa802a455856a00690fe2ac929a2c382720d390aa066a01249e80d24029052904a67a49a927228ea2e23e58d861c3a73500de0ae48d811e00d419b4a6834e42a819a40280d3034a0ae48d419b4a48ab24a68b0e09e972e8ec899249a927249e88ce24740d3034811f1cc9a0e48087520dc40d384f8037898837100ac03e0aa801a1f790fd006c03600682aa00f856a00a8366324402b0aa803e4a680d200d802a2b2a88a15a8b0e0db837a0479156066847e66b870e3ad99aa4a8419b0aa803e4a680d200d802a15a8b960db8b720de825209992823658aa21779af21c38eb60f092a1047e1568178bfa1cc825209992a255a928100dc02a0aa803e2b2929a15a92922d7811e06690aa45589c200da05d034cd86034419b0aa803e15a8bfe047c01a2e38b72047a96e32b8f39047c2aa00f856a00a8b960db8b720de811e4799d05006c2aa00f856a4a6802a49e819a4a489922d78b960db801a2dc837a00d9d067568d968e1a556472a22a216403709480350dccbfa4a8419b00f82aa49e82aa00fa88a00a856a0dd836e0dc8c2a4678682309926a262a63a3579df6133411f0948b5e4a4929a49c89aa00dc266394928100ac03e0aa929a00a8b5e37a83720db86ce4678a6a0b38036034cd8a6d3928100dcdf6066402b00f82aa1b3919e2b2929a15a836e00683722dc837a37d8dea309802a32492a20f9a19638282ce1c38532290928100ac03e0aa8c2637a8df61b38aca15a929a00d802a03482664a0811e2fe91560d090aaa3585f2075a775047cd8a49a801a2dc92722168bfa11c9155034c03e0aa926a4a6856a0068b7229092822178d8a034a22a49c889211c927a8049155034d26a467836e006837a00a90aa04780d26df9bc111cc89226788320d0927a80a89da42a43df4328b1d09ac34e42a403f15a86220f786de00f82521e084721c385ee15a84b62a88d8a0f0872a09a46df15a87822c384721c385ee1ca80fe1be862215a826a0f7c3461ee426b03f803e18887820f785ee15a8b960db8b720998d960d1918e45a8eb63098c2a3f38d8a3d18269188c56a1e08b0e11c870e17b83760dea1be18886de1ca80fe80f86fb0dd836e7f990723f99332a1046df188837a0dda1be00f878211c872a099a94603f86de0c4855648446df155922d188c37a0dda1be00f82521e084721c385ee15a803600a862212da9362a88d8a0f09261188c56a82b86dd12dc2ae0998622493419b0db837a9be403f11c856a0d1819a0d483de17b836e0dc803e12d918e437a2723ada5ca44d914ea35872a45186fa03f403f0dd837a86f856a06683560d4878217b803e006803600a912e435a0666c7a22a4c292c64ba8803362920d066c19a819856a1e08e0a0d583520d18b0e0f785ee1888d8a41590529728bde84f90de804a23a0a8a15244390ee1cca42d188e5ca4454533362a85a42c9f75066c56a1e08b0e11c870e17b83760db819a8469fe636190723f9a84231c8532133c4ce03f419b15a83560d483460f785ee00f801a00d802a428a5aa43da0120669b1e895a06649191fa48f8166188924d1e0c78244984721ca80fe15a8b962e38b822dc8346461a94615592251e0c35215a46fb0ea838277b46c36d390bd13be96e03f43df15a83460aa85ee1be83de1c58b8e0dd83722e0837a13b917e487a1be3b18d0aa4e872a1b044ef0f783760de84ee86f857245144ef0f7803e006803600a84ee15ca34913bc56a0d486fa0f787162c38572451a0ae47e83128468d8620043df15a83de13b83564358346883918d) (ReplayFast.packedGroup 6 0x5d81d206393121df86360bd92d68b8807e67c8cb663092320539c551cdd8ca1ca9a3605d81d2063871e01787361d3970285f992a1fe9a1d1d3c72a05d81d20639a361c7805e1d3a3966878b1636288de1db99aa68e48df1009fd51cdc2c68bb872a1878176074876a866a2068d7829e31a8a3600481c11cac72605d42c705d872605d81d20639a361c7817607482c69e698c10b1c2c65c081761a6a79a67c469b0179a3605d81d223a8cb62e68eba68ea64a99742c705d9a36074a4328b898ca67c8cb6630869a2e682c63ae9a391a6c17668d81d21c7818d0b1c05e384a65d05dc92603f8ba268ea5e26638ba268e82c6584970205d8aca9bb41772e89a3a68d998e1c5869a495867e0b1892603f872a58497026328bd223d8736684817637d9d091cdc8f62e89a3a2cf9a3666387162f7869a495867e36982c624980fe1ca895629d8e164c4887a8e287362aa9a1e4ac971e23789bd23dcbd22e89a3a2cf9a3666387162f7869a495867e36982c624980fe1ca895629d96125c098ca385a29672f9d2a2fd81761999a1267c99d6252a00223d9ff52f4cba268e8b3e68d998e1c58bde1a6925619f8da60b1892603f872a2558a7602da38a2f4800a1cdd98e1a6925619f8ba268e9a361c5873624980fe1ca98ca3789f7a7a68e6a13e9f892f4cba268e8b3e68d998e1c58bde1a6925619f8da60b1892603f872a2558a7602da38a38593122aa9a1e4ac971e05089bd2aad98e1a68ba268e9a361c582c624980fe1ca96125c0833e52d8d8a0cd9ec257ea99290349573218a9a6879b466c38d8a3789b410b1d98e68d871624980fe1ca800a24980fe1ca8ba268e8e16663869a495867e68d87164c489561e797022aa95fa5fb82860a39a1e9d28d8a0b189627e3845699d495724980fe1ca869a4958736663867e68d871637d9f791a6da3666387162e89a3a24980fe38587921caa5e21bf98ca2fe97021d089560a4864657e869a7de495724980fe1ca8ba268e879268d998e1c5a5e26328f222fe97021d09b2e38586fe16fa6aa9d48dbe2cf8fa2007a09e19999f22f492b22558c852f4db2e6878d8a7f48bd23779fca87e9add2fecba27019a392f7c92603f9a3666387161ca805d1cdcba268e892603f998e1cda5e26324ba33938ec66638ba268d87160024ba324980392d6ce8a3cc49276638ba25c08b5a1e5a15668389252e8d98e9bb998e33d998e4c48b5a0718f5d2d6c46a9c7998d249c92657e4aab0cd998d299ce8a63c9a41249c34a52d47fb5c087fa6639a3aa4d92560c49a351feda3a1fea10a57e47fb074818e2aa825668d8d8a1c783c104ad7ee1008e8a0df998e3b18342516999a3698b3e0068aca66087fa88a8b263628252096984a821a0be403905e8b8a13a1c3897638e8c7288589262d6a7e62bd814204a89611fec4026669982362998e2a88e8a0df8342516995e48399461fe8252098984a679a08695299711fec4026669982362837e3a2998e0d0945a657920e6518df647246732c58d8a1d28e0aa294403100861b1c982f514cdc4e12a8531100c6ca3e481d206387fa8b88cb6a149f450dfc37e842837e6e08ec50dfd7020df96b23ae837e5ac81d2063970e3a2871e5c484022c9861a8e596f5186ce0a074818e1c7a85a094a341100d70e16c939a074818e1c996e2100827a99790665cd901a84e96f50dfcba26e08e8a5c3837e19c925618697023698a665fb96f5299d70e1c58d8a2a8970e68aa5e25bb80fe299900e3f98e3a88a8279299e67a2f7461b5c0917e09482665bd871619f8d8a6128ff20d58f864e6a5e218681c603f838258946735c08b0e1e99b9e41b8a66589825209985b61a5871641696f50dfcba26e097023698aca0df82921af83564e687929d4a5ae89fa47219c437f2e89b8259d97025c38aca495837e0d5939a89c85625894bdf88a96e10dfd6765c0825209996f61c5867e362984a0d58ff24e68f86158861a589837e1b391392e8c7b63b14b9f0068961122cb9e12884a67319cd62879c310efc48a2db436b0da83bd2e7d2c212a9db67f78a1e7ff4b9b017a0012e5ceee0104b93178849e12f4b8b31984910facdae0a68671007c01e0fa42df00782dd2e0c01e8ea44e700784e52dfc01e3bc4b730078d292dbc01e89a432f007832d2d8c01e8634b5b007a5750a9c01e0a942ef00782ed2d3c01e9104b47007a3a52b6c01e5b64ac7007a1852afc01e3ee4aaf0078c992a9c01e3e24a73007a979295c01e8a24a43007a17528cc01e9304a0f0078a55282c01e33649ff0078c09278c01e864491b0078919212c01e21249cb0078a7126fc01e979429b0078299265c01e392498f007a26d262c01e2d14987007a081258c01e84149530079035250c01e85e493f007a09524ec01e82644930078b9d011c01e011448785384921218ba10f4e0860f448cb232927e20c8c8a3c3481b27a89da27999ca68583ae67d45b31b287260bd8726206825aa3ba79a074818e3b08aca32da27e))) (q (q (ReplayFast.packedGroup 6 0x1af90f1077c1c606081720d182c61af870e1a5979a5e581de19ca1265e341c71eda4d207141df0609ece05c41c706081727b3817206086be0d182c600e829236b824e3268562071930e2eea8ca1af829236b824e2fc801a1c38c2a309979a5e5977e3828e3e5e382668fa8b2239c81de6a182a681b45631a5a7f10b1c7b63a28f2200e8b5a30a857a34d424fa13866d061cbc21aa417305c87b600e83460618e8a8b48f5a8ae8c2a29d418705c81820d1992200e870e06199260cf94365fb991619c825289c857a5d541c716282c5061c1720d1803a0608186071833e50d41c700681c6206418705c834600e855662141830608e8a0d18ba23c8a6ea3a5a769060c1860d1a65a00e8ba206084de0cd95fe09389a60eb424f2c58d8a1c3874a19c9b9a82982524198a5288a8fee288a5fe30c824d060c1729bf818205d858a00e4183a0da6ea0c3a3a21c3833657a955e57f833e3628b1638293666e6a0a64149066294a13e3fba73a288856257795160608c3297f41870d188de30681861d287420cd89a7580a766557418730688de0d1830e006833600e95fea0d9602382a43606190723f9a33e5738c4a30041870d188de30695fea0d96020c3a4363828e5a3308186557856230a9515061e20200e801a061a706093c57a5454187064818626989be0a6824d312e22a5d3a77606489bd306c3462e8c1729bf48df00e83460eb44838448bca132417305c803908ec10a2b289d621b8c1a2308df633a41730d1823a162817230a817508ec23a00684822e888de0cd96027f98e96382831241c95ea3f9a33e15e95ce545a22a5d3a42a26f4c03155955d2e8c3aea3588df12085563124483006848220681c630a88dd206ca76a358f5d120c7b608e867e1ce861e0c3881a0c48d8a8aa801a07186ce89c87b26c59b1272582f27e7940e1d39f0e1209e35206c01a5fb857a155978e07198bd08ec23a0ebc58a05d423b0eb823aa359a3d153ceb673e423b08e83af15598cd08ec33e52e833636782821ed801a1628ba208e8cee57f9a160eb974e9dda22a06489610ebd9f68d88c56672423b1ed858a2e8833636782821878c0200695fe5fb9a22206823a0648186258a22a67da3620eb99c908ec23a1534c0300695fe68581c69ec8c02068854f15186da1534c575fb83ae688496b2768cee25a8d6a3158c9730584c9296c3a24ce491b3a689927e98fd523dc9620be48cf1e58635213c26e213482b2f3815d1ebcac6321454b3198d19147dc8e70e85ea738441b9e984c9060c9da00688ce2c98f3a3258c9e246414f1068aea0608cba53c814e582825e1e7803a6b9851e84da2060678d79147c1821528175106c51e106454b0748a59147c18213b441b32e94f2053841a582413b2908139060c51e06087265684183053960a05d8cba53c854aa718181152c14e5828cba53c879e336854a881877e0679bbe35e8829147ccbe053960a32e94f214787ae23d95a1147ccba53c814e147960932fccc6053960a8b88cbd331ccba53c814e582870e33196061c695a21da851d336d36a332c35605d4cc758181d21c595a132eccba29795a132fc5929778eba2e64cbb053a07e5824b970d081751fec71619c414f05395a21fe94f2297c34605d47fb05d814e5688a5e82b92568839562581831257b8b2215587f9297c14e296d5a2060c3564da414f581a79a053972653c92561c986b293195621d681d2164a5de1d8871e7f3414f05381763a481d29778b0e060a07653c418305d81822968edd060cd9e05d8e92074a5de1c98b0e382818253ca4323cd956257b875246e41833a48b0e81d414f05d936a3c181768ef95d2074936a05385929778e921da818255887527304183074911e060a34657b95e2297a13911ac46a2e545a711a901515ac46a15a444f11a85a5010c46a010403711a80350edc46a0ed40ff11380fd292c46a292401f00780fd0c6c46a0c642bf11a82bd32de66e03f41d307480fd05cc46a05c4c6b11a8c69147c46a1474cb311a9da115bc46a15b4caf11a9bad2d1cb4603f4ca711aa145328c46aa144c9b11a9d99324c46a8584c8311a8fa9318c46a3f14c5f11a9b952abcaae03f4c0b11aa7d52ffc46a8374bfb11a9de12f7de4603f4bd311a9a550f2c46a0f24aab11aa929150c54203f4a7711aa711255e23603f494b11aa3290c9c46a0c949278d680fd23dc46a83f48df11aa71d203c46a9af47fb98080fd1dfc46a90e476f11aa3c11d3c46a8cb472b11a8ec91abc46a82d438b0e280fd1aac46a83a44c313080fd114c45203f445b11680fd0e5c46a0e5439b11a83991a6cca603f44cb11a8cb9119c46a119438f0e380fd115cca203f444b13280fd100c44a03f418f11580fd05dc2c657e818e495817607497265c086b26559a3a1d890629e686aa6328cb663097921d6869e7e542c705d872605d818e49587621ab8402203418f68d8176074818e1ca82c65c0871e8b899f263086991cdc05e7e442c71cd872a0b194b6) (ReplayFast.packedGroup 6 0x14ca262989873217fc63650145332c3907241f8fe6406a8167068c8a516944a2128c26513a41251142bf0e983de1c3832a39383521cf803a4db83b63829fe642f8aba41c8b223f982bea058c724cc86da14c455715583de0e993860d4933d155c3de0e981720ce93510f7c03a17f83de155939e0a2a59e9e045570e9870e0ca8e0a15983a61c3861a0f78b0e84685fe00e93820a2a59e15594010f7c5fe1c983a61c3832a4e1945ea4da15618694221cc83dd17fc7260e9870e0ca8172517861a2c7905217fa13e5cf9421186cd8636286c117fc72605c945e38283a61c3832a159c6be41ba12615943a70e990be52e872651586aa0c4851782b94350e9c03a52e8e0a0ca801a1c994561aaa0ae50d9fe641c8fe62aea33e522855621388ce504432b0ca8ea246f432b3938cd21c9832a0748e8a017871ea7284d6145432b3a28e4e2b28c760ca87723938c7630a8e4e31d8c263a28e4e2b385fe1b281d20e98a6e87fa1a20c283821a09dde0eaa9ca3af43a73a28ace31d86ca3018aca0748e0230583ca1868262a3283821a09a9e20ea5120e99ddd17fd4363a4943d0cac6ca2b282668faa62e30a807a3098329008c72600885fe31681d211384ca2f38bc62aa8805008c6c6074881217f8c5a1328bc679685920bd8922008813e25287fe1da9c6e0178e261c885b208a878608d492317f8922252c1d22988591204c5fe316894a07445ff1c981d217f86191f7dd7211d87de2db9c9d1bec6fa11b88112dbc7de2cb85ce7224ab72ad84a278c4ab77248496711450b14282461774aab14294521774a432588aca4df4a178da8b8288140f303c8961261e1523528a41255cc5a05740a30288115252cbce13249233168781241c44e17048ff2ed8ac5203c80e0bd4043010874d1ddcd5e13644d78d78776074a8c61da84d63528c6922bcea223f483f04f8ca5209cce693743eba5983e9077c726077472f3a9872d0f3ce920f3421ba18874d00dc03600e41af0dd8219030c0e203040ff06b80fd14acd5614a44cf4ce84cd0c9c32600e47bf2f480391e0caaa074474f8ce8449192c64a8be45bf1e2a7be24f86fe11885be124437b0de8d7612446df263828a85482de1b582f507cc2ce07c46676b58665198ce0a1c5a8a9189c01a895a3222db462320f8ba22ad45ff166880e8ce45f32f7a0e225545d31a6892115ae56a54144df02781c10ffc8ae51b9a5107edc1607e80610adcbb613241c70258f526bd40131d383ca00482b661da86a2e181c619e8bd60db83fe0c985f21b68dda2a9856a1c984dd0ffcc2a0f242b70ff874e95540130ad801210583c9119d8fa05c96990adc1c62f586221d38d760ff85d1004c72625280121b883ca01d81c619e83fe1d38bd61b686de19884660b68dda9f38c2a13782b6053858a31f87bd071c3ca10981c5174e556a1a44e771f847a73641c71c98dda07193ee0ff874e2f5836e17486da1b784e5174c1c628583ca137cc2a69041fb70581f90edd34e4dc83124db41c70ff894a004800e2f581c62c98782132421b2f98b89055c3b619e88260559d061f9821a33185fe4be801a17480d20bc825a08286da503a156117898625893860279df90edc21a19e9d06055807233188264be85fe00680d27e682f231686da5038cbe1ba84de18d91c66ba83b63568ec616485ba241877e08d43b719e801a6bc8bb6327821f3018491086c7264be4157336823e19e8826336811e6e38cc64be815606687260868d5a78b415719e8826336811e6e3821e1028cc674185fe4be82f206685d203482ba1f9815673983b62fe852277684321989e1a18993ad055c04e04c922a3b98ef605588ea9ab88dd336c826331867a74185fe4be80d27e68cda2418cbd336ccda7e68c5a3578bb6a484cdb19e80d1331c03a4be48274be803a19e8cc5174c8261744cc7126882532fc6ea8404cbb3bfa2f6a5f4c9f690a7ce6b447bb1ee8efd326c6961a7a171174dc421749c59312d0be51188325124b730a8878e19d465b1968b7102ac4ae33880a929dcc4a4dd4a5329d8a5110ec64210e4c1b306a8f1315c35252e4c4b05c93b1306dac21799b55295c9ee2958229300c9a26504bf309889627cd8a712e8cd7e26f49cf1c38d8a2c589cd2d6db0a6b185e66d6491324490451e1c0721e184ad1c2c93e1c2453f6bf85ca6c641b314f9e2e06c9f7529dca7679a85ea7864a7718485e27d74a537639d561799dc1269e02279b861277148f77ce9e3e1799fb506cc61276741a789581b206988f5264e4a226b8e9d237c8de51589b205d48df26b89aa51647b71ed91ee516481b58881725d947b71ed996e26694551edc9c2264944d1d0c176894995d1aad39605c945519be5b242f96aa0d0997d19ad58e4d5835656e456305d833a05342c79e8995909ed4ea0d496f1077e59205c8279071c74e0be41833568ec505cc17206082921af8dae19a803a07187926da830a43c87c252141c7060817200e86be0a48dae19a81c60778bfe)) (q (ReplayFast.packedGroup 6 0xd597051aac88a13345ef26a8c01179c66ea4586aa312a28e05c9389173c5ce1799f6e1789dcd179c6121799d95173de8275785ea789427b09e96a9139cafe05184850e8dfa27d8419b09186d636c8e79055c262734411f490a812066808e05585ca047419ba0484e5060c03a0e8818217f801232885ce1f784aa17b8d5a3b541831c983a2006819a0608bb63568cae32c8b3e37d859237688462c982a5066cdf60e88dda06643a31c983a120bca1e42f43a300e882e1b886d616e83a21338ca218d482f06086e200e8ec63058c2a0e584cd11ede7211e9e011acc64a8a6465f17b84aa173c82e2cb44e7280808e23d418774d84e612a84a211da0027cb8012814818601f86e21ac44e71399cda1299cbe004818601f86e214744bf3828c7a260449f127865e4269f9a12a85ce973449f126849e72685ca12f482f20b9c8a1739c9d20bc60217a9c8118dc01218d884a7b5847a20b9cd5212c01218d9c7a708882f18085fe4fb463711d84aa18d4813126846e1849c211edcf1a7d985e617a9d451ebc6da64347a33b19a4206c470b3cb832519dcec6690848518ddf2a18d8ca275e46371809f1217fc4262ff4563053817615883525ac456704f84cd11cc2aa11c44d71338bc61c2437714c817213541a71e881a61b4429b0a6867501ac06a11b847669642c70b196a102fc01a3638d921eb887e12440bb02f80baa47a6b505ac36e0dd816905ed7725db97625d68e0a36294b103bc9620a380ee988403305e9aea107879e05e90aa872884a2618a1618d803286f417b1cf9456517817a5cd90be1599d120f1945a515973642f8aa28ec884d159c41e6e08e1636994223ada8d64fe8c2a3f3854e501a4a607393b2a7683aa73a9cfe38a8b4a73ca6c673b417b00e841e369873e515945e6e0856651683c69dc90664068fee05e8252099984a42f417b516841e6e0945681990be2a8a40a28f897605e885a1ed882e9699a2a23689c5159c41ea358c2a501855229d441f107a0ae17f441f14c9aea107973642f441f107856517fd4562049422517946221285fe51582fe2ac8d9e14c83ce8b8944a23388dd17fd0aa1cc875217f481351894223678cd214ca1565cd873242f8b062a8945e1cf8e0a89883ce41ca0863f9984a2888e3609488ee204456714c856622590bd159d42251893865158cd214c945e5cf907282182f60949849107ccd2518841e82b945e38294566ba82921af85661c7a0aa5158252612a08613b900e512a13a233cc26264441f23390be82b841d233c8ce099a0ae6ba48cf14c82f5107ca1a5169386518841e513891a515441f2ce9aea3b18aca0a486be58e930e867a6e62ee878a256a8ca1079d31225d7366ba484f8b89449212daea0bf884a213944a2c982fa09b90be517835e362a0be872905e13b945a0f1a771213c2fe6ba945e212884e0bda06642f835e362a0be41798f200e8e8a99a484f21294562ac826e42f835e821900e63ca1ca3a2a3b2516484b51585325188cd28b8944a0bd945e094826e38290be362a28e1cb94463099459204e2a251241ef375815a26793c5032c1ee204947e03295c1056d77e0569775204c1ee93c80d60bf47ff0d294711fae7161bf453b14e99a1142c50a52647870d5835205b47730cf8356588473f186945d1c8c7121c787ea225470f119a12686746cb29fa5151b0d9960d096b9119c466a2198ed1acdf7217a9dd1155df0a76085ea7cc45330af9461135c2be4e843df2c88a490cacc6631381690bfc3a60ca93720bf8e220e993520ca93720bf814e162825d0e9c32a81f93710cac3a64d481d24db871e0e9935207482be0bf936e0ca8c7e293814d0cac3de414a13e0e993524db8e0a0af832a0bf8766135935e201a20a1ac934e84a933d135c2fe0e993521d983de414a13e0e993524db8e0a0af832a0bf88061ac934ea33a12a053a8da4cf43df4db8e0a0caa8164d943a70f7936d0bfd36e0bf93720e993520f7c16e4d943a70e993650edcc8a80043a70bf93720ca936e4d283a64cf875a0ed84d60f790521d8a13e5cf934d135c3b60bf93724d283a64cf875a0f787624d382fe4dc832a4db83a64cf973e41da18a36781d238282be4d29c1a430814e48893410f7c1d20af832a4db871e7f543b74d281d23b0855e05343a70bf93720af84d50bfc2fe81f93528729b890bfc2fe81f93510bfe47e4cf41b77019ae905bc7160e981b60af8e4e0ed816d06dc3a60af81b68b8935906dc2be0e997420d1933e1e8934a0a8832236b90860ca88ae4d797f606da9764d5895e42f8b2226f82fd0e9c3a6382832a1c585650e9c3462c383a64e09fe641c8fe618690550e9c2be5cd90be2a8a1561cc828a2d08b0e382832a1c5861a0c4831e2c7a0a62b88b262b29066366942a4068a9a8eda67a509886e50b42bf0afa0ae0f787266ba42bf1c983de0e982be50883524d342bf15583de1c3832a0af9352517a64e42fa0660ca83de4d4870e0e9945e99390be00e8e0a006826e) (ReplayFast.packedGroup 6 0x1a488290d9c182022990ea0e9a410bbc1827239c5e1789c390b7c3a605d42db2a08bf625442ab13f9bf675d42a701f97c9093c71e1c4999907fc7121c79985077cbc625541b364c971505cdfc61839db1055cb6a2de8c35051caba2ec411320d8b4a30040d33268d35022c0d20608146022811203481821b5990e055872605c837603e803a3bf801699886e20dc41731c9803a3bf801699886e28bd8d765fba84a88a818219d855a121415702280d2055a2f61ee41570348182051d7ee9b9411f88a8035034c08a37a80d20478182369801a0228bba2a986da8a58112055803a9988a59047c0d20448aca89f811e36b8292093819a69e411f022801a03497ee397803a2b2a27e044815699886de16c8146258811e1ec86da5d387be1334147055a6625fb85b206099ae472a22a34da2920d683820519e39047c1b2022801a03497ee397803a2b2a27e044815699886de16c81820bc81de21081720478c060f681fe1f09bd694641ff0609eae7d29e4a18a83825d496160d18819077c03a03481560068aca022811299886de16c9a4234d8c060e081466a79a9a21f84d506cc03a02281120348156998801a2b286de16c81820508d360e09e361fb86821c3414306083a1047c182690832612186ea13940d306081122cd87260348aca0608112047a05e66b837603ec0fa00e411f1c980d22b281820478c06022801a09882f206ca24a0ba8a720dd8a8a61986f215981423cb89e106cc03a0b0826206c82c20bc82621c980d20478c0602281121b686ea3fea4b607783662bd8f79077c1822109a8a34d41b302281120f2806a1be8f79066c78a3fe40d3047801a060808a2ee8aa62828d4600e808a04483ca03441730609ac26c185ca6c9411f00e81121c98c81034c6da133408b1c9803a02285fe047408b00e81824c381122b2808a03486e63c586e21b5819a368a15638082ce1338cae3578d2208f82d9034c03a06080d274d80d2058808a00e811234d838205c8aee2bc847105cc03a044816234d838205c80d206c8c0602282620bc9b4e0068c16309a92624f91c60bb82a61b6847905cc0d20aa8039034c1b23018162022826200e9b4e04481de34d838205c80d213c806905ccc060068af24718c26a498ada0d69aa9034db4e05881de35b811234d808a098825a0bc803a07f80d23c682ce362817215487c9069c2be53241730bc801a069894e05c8a8d07fc03a00686da503845e2618b4e0b641df058808a098825a0bc803a060930e0068c1a6bc8b5a0b381de6e89c5e07f8d221b6940e261894e0dd41df06081de00e41b3058808a0bc803a060930e6908c1a2d68c5e06c41df126a5d906cc1820589a4274d8039058c03a060990e369a2961b68a59022c03a2b2801a060808a11382de88a816228399d607785cd058c08a00e811206081b234d844e88a81626d38d6e1e88aca00682de4c3a3621fc855224a87ca25a84ea1198a521b687b5119c4662c48d0634e853e36288c9113c18206c81120068c822838d3615f8531022c6d68558182643803a044808a0dd82da269857e1f18cd50b6c37603ec57e34d408b060811200e86d6643a1560b686e26d3930e88a837234d8382113855a03e808a309a6c9156cd360e09122215847b0d68479113cd6e11385c2005a7e2448835a7989e761f38d8a119853f66887565ad43730608d210b6c182690a22a16481de7a1a0521849dd1051c6961a08465047c1822a4a8e1044c1821b3811220881121b382da060803a0c2810604486ce2b28c2a22d8cba66b87260608c9e15683c5044c2521b38aca00681820bc825a0988266290811298898668608c2a30c885e89281823978d960c98d725fca8fe23d8726280808e05086f20f185e680b411300686ce290826609682f20608aca04181120478c2a380a41a7ac8c22a32a8823978d960c98d7213397f249081460238afe14f8371047cda236b85c23688a8629e811204186ce006856e0478afe05188e223f84cd15be86a15b411f3688a860068c2a9068dca2658c52047456f1b38182a38842a29b44a7a7a9a4105cc1721a8a3c65c243a70d3814d040c102246830a0744103060894a13681d206081021b1856d040c1820e98806074895a08a876a04f87822d98522129810230c8399129c9220e9823e3b089ee060880608a87621da85b23738df20bd97429a9884d0e9c3a61bc8182074894a12982fe32882d9129deea0ae84a623443a725683a60608806252816a04f876a97d81ce18c8b3a21e97423738df22df43a7060880625685221bc81d22529eea2f083a6129872a0bf44a70ae84a61289b6d0e9c18220181d225685221bc894a7ba8bc21ca83a60ae88d11cac72a0b6495f39a8d11256c1822528599246c91a252c022248c1828b8491b06084d918dc01219786e218d48f70068a5608f48db212817209e8d8a233cb525c1484b93f8d8a212827921fc14632f484f2cea48914cc57a14c484b764997d11bc49a11b9c21211c91612047df)))) (q (q (q (ReplayFast.packedGroup 6 0xc28089001c0120228152001806623aa43e7f740e7004808a039801216683e2022840a0fd9f867af8bc214ba51e0e583e2100801210e87e909ac51a013843e1d7826a1ea841d09ac0121d187c614b9fcd08ec3fe4ef409b026850e3d24227026850e5c840df004a131036c0122f08c3d013c012136804e78440572ee8379013c012037859a14a801203782266f89cb2013859a13680560769b366ce9ffa2f080da7af80960ae82b27e1a51e76d40db1468f61025c3f602584fa03640df00480de8b8a3fa08f40df00480de0409fee08e8d2e7fe826a8b88c3237d90ba7e187467af83f25d789aa5d9426b0049fee08e9fde0378012040a2e23cd8df61d1a7ea3d3423b00480de7fb816a015826a004810205d82728b88742067823a15842730d183520df814d09ac0127f780de0409fee015a2e205d897a06785620df8346657a5825fb99c1037c0122e6405709a827201580de004859aa0a823109cc0127ac84d9015c01213680127af8056039deb26f840570fd8012037805609c88860af9fde00480e683984d90afc012223826a7fb4057004805a0159fde30e9e5509cc0120768b9a0048d520719ff9037c01203784d9095c7c67f340df004842a6f882561669cb20f880e60768c2e105a0e67af9fde09a9fee08c888e1df80de7fe98023b8426b0048d662e64257004825610a9be1095c01207682562e640e700484da004836e0c68bde0218bda0e78b268a8a0d609a810e03989be17c426b00481da0c68bde0218bda0e78b9a6f8825700483e23478d5210984167fe9f867af85a213e809619f8361087c01216941ef004a3e212584a271441df5728c8e62785525da411f004805e0b8811d056c1ee05693ba26e9785060c9620b3a0c5058d2d265f41476908e1600484da05186ae302848a83692d2905997d051c1421299a423698e761bb91c63198b5e26541430048599049e7de5a74123004871e0ed411f1c7a4fd046c01217741172b48a9666440fb664945e26e994903dc0120b84083020a925034c0128b8408b00484d901ac0120b9403b00482f500dcd6e06140131c9803a00d80120608a660228c9e157883500dc03601a803a30a876d01ac06a00e40ab6b38f4e0ce8a12764406b00d85fe00d8ca218d80371c9803a00d816200480aa819825611b9d4500dc72600e80aa00d806a03d403703e8c5200481620229a4200e80d200d9aea08f89e632540f700e80aa1be8012058808a03e803a0bc9a4200da1122bf884604587be4aaa32223980f6276823d045c0fa00d891208f80f70229aea034c162034801203d87f61e39a4230a827103dc726034a92e0d9801102fc0720514037034842e1c980120589a4200e811e0bc80be0349a7e0b380aa09ca0ae13386fa03d80361208f1a4aa88d903dc0720b3a7760278c2604840bf03480f6074811e69f80aa0bc86fa133802284480720b386c604981162eb82ca02f8a3903dc11e0349a7e01c82ce05880aa0bb9aea0bc8b4204684ce84480f600e8c72004801a0dd9a420508ac20d3834a665999238289ce35b841a2778621047c1de02a84ce00e86fa04741df07780aa133a22a00841df00e80aa07788127518162004a9fa09541df02a8f1a00e41a7199a061057c9b226b8175034c03a02280aa13390f21be80d2207821e06940d302a86fa01a84ce0bca11207780d205741df02a8bb613340d302a90f21c98c2a00481820348f2224741a73c688121809d45050c01233482be8d981a503ec0aa133401300e832600484c60504013004803a02a81827509d81004c03a03e80120c940fb09a8382094803a02a818234880fa07780160bea0ae2c9890509ac382094808a00e872609a82fa2c99aea91b85910e0c14200e4373893827d03ec0aa06080f9087cf2e2f1821e1c2432702a818234880390bbc01a6baa6960ef421f087a88109cc08a1b4426b00e826a02a837109ac07600e81df1938143060818503ec55611d851d02ac03a09a83260778bc63168c7209c87261b682ee1b8825200481820228dea309821e03ea21a02a84ae0509efe1f1817903ec26a0c98c2a07740ab2f1801a2b1808a4b887be0048d3603480fa154857a33487ca279a77637a823e0648c2669a807291280a90c9c2ee09a80121c9818274d9a420228dea30a8d360348382426427309c82ef06087ad09cc26a00481821b8827237a99ad09cc272126826a0bb87262f18c5a1ef8b261ba92e211f89169588d8e35b808a0dd83260048dea30a9d4e34d42ef1b8826a00482ee12742570228d6e095837785ca2ce3a58ea257f42ef37a826909cc26a00482ee1b88dea09c42ef1b8826a00482ee2e484b50bbc38209a80121c98c5a0c986e224c82ed09ac72609a42737119e2a707421f00681820e1821d09ac03a1b886ea471801a09a8c5a2ed821e324426b0dd86da00e86e21ba91c6060990e00682727e69d3609a9a4217a8c163018c621248c6e11c437700e86e20dd83a21098ca219743a32ff80390ddcc5a) (ReplayFast.packedGroup 6 0x2b089ee3698e8a8a58cfa33c8e161298b5e05181de1248de647186ee05041df0088e8a6908da68a58f222b08de62da8c221bd843d051c0223a29a42369a2963c88e162b284a61b48dee0518142022838e2af41832ba822100ac02a38041630089ae9040c02292c402f0088e8a327809e00b85760f1402f0088e8a6908da68a5a7ce2b297ee2f9802e86e8e5e2ee99069bd8d0d027c0226908da63a28102058809e9f39dca09d97ee365802ea38409f0089a4202784a5058c0226908da63a2a295040c0226908da63a2a2960089a421298e6e05d8b4a04041571b49ea5040c022129879e15880223a2a0623c884a61e796b22e583c62d78aca67581021b3810689ca1ba89fa2f6258822a04f81e9040c0222b28cfa340805e6668e2a3698e8a92b889a7b889d600b8f55030c02293f402f00886be3d686ce2d58e8a32783aa369a296330802a37b84a61e6a9f63858d861cc867a5fb8e5e0588be634380c200b81ea61d86a900bc0221af8f5a1b38b563a28c9e0ea84a61cc8b5e10d85120778166063818200b40c3008805e3d98f6a821a18a18e862e176a31228a8e2e664402b00884a600a8c3203087921b440c3008802a30c84a63a28b5e3078c0e2d88da62cf879a03499d6051802e0138a2e21ba09e133402b008805e1f884a600a86be1b380c26648e261c7879a13b91b60ec9b4e9b28f4e7b740c301787e200a8102008802a1b3845e01787e236984a62d78e8a1e68e1663ca29646d8dba2a38f461bd8d0e030814600b84ce0638961040c0221b386be01784a63a98e261c7879a13b97ee46d889a9b282027b7402b00884a600a809f1e7856100ac02201787e21298b5e3a2802a1098c223048b62250832a26591c602799921c786ee084409f0088ea61e7a4f900ac022055845e37f8da61298e8a1e48029008c1028dea3ba9e680220278089117cb662dd4013004a521113c0121cd444b004a08d10fc012142443b0048ab50cac0120ca442f0048895106c0121bf44130048775103c012123440b00485bd0ffc0123ca43f7004880d010c01201043f300484890f8c01211a43db00485f90f4c0120f4431f004831d0efc0121a943bb004a6a90edc01232d43a70048461017c01201741f300481f10e8c0127ba439b0049e590e5c01249743830048a35086c012086437b0049ae50d9c0125d0436300489250cbc0129ef4327004a4f50c6c0121344317004a60d0c2c0129714307004a5c10c0c0127a542fb004a38d0bdc0123cd42f3004a1950bbc01284d42e70048f9d0b8c01224e42cf0049ec10b2c0127fa42bf0049fd90aec0127f842b70049b3d0acc0127fc42870049cb509ac01280142570049e5d08ec0126cc42270049dbd088c0120c042130048449083c0127ae420b0049cad081c0127a641f70049f8107ac0121c141d30049f19071c0127de417f0049ff505ac0127b141530049f9104cc0126f940e7004a009027c01207487661b18469026c4a212a8001025c0121c040930a1804501dc0121d3400b0048009014c0127bd8c5a01482b5016c01271b40530049c6e1a6404f00482f60c08ae2a6f404b004816a35a89fe27c40071e7832d000c0122e6810200480027fe8b9a00187c67f38e6a3548ec5001c0122e680060009ffa0139b366ce841e39a9fce012a1564e18316748841e39aa15639980320a4805214d86be9b5405339994322b28a99012c41e06d8031001c012012801200180027fe81423cf88b26f8404b07d9d21001c0120884003014805a004804a00080067fb80e60228cc20138d6a0c284166f886ae72ca87a0819fdd016c0120019fee34b804a039808a01384164f2404b00480067fb80e67af8d2e014805a6f885ae095801201d80067fb9ebe34b805201284fa01381421488c2a50540770049ebe01480067fb80e6748822604c9cb1016c15200040530048006088404b00480067fb804a0849cb1012c01202280021ab9fde0019fee0398bc20c2839a6f8804a22381c5000c0120019fee72c820e00480020149ebd000c01272c80067fb80e634b84fa16a8f763dc8ed23bd84ba0009c29014c01201481d2039808a013859a146805a140826a7f3405b10593a9014c01272c80067fb80e60228cc20139d2204c893607a809a7af80526f88d2e141817e3c28091014c36e01d841208e4007004809e0019be225d80e6022804e085805e08282b24ec93c61f183460d49fce4dd82fe895973610390be7af8aa22c1a13a025900e014805a6f442b3001809e079820b0049be2085804e7e187460ae82fe6da8031079c426022409f004809d001c012001809f0408b99001c0121668012039808a0549cb20ac9ebe2f8809e0829d22a3781e604c8f423bd8005082c01201d84229989ffe01383069a588ba22a82ce7f79db6291820a20b42b3022804e40b409f004815272c82b23d08ef60279d220798132001409f0228076013809e10aa4c90acc01213e8be27e180e601383ba9179fce74885221d1820a5014153)) (q (ReplayFast.packedGroup 6 0x8959911fc02263a447b008997d11dc02265d4473008999911bc022664446b0089985119c02265844630089769113c0225d8443b008976d10dc022564442f00895a5106c022567440b008956d0fdc02256a43f30088ec50f9c02266843df00898a10f3c02262343cb00898950f1c02262643c3008989d0ecc02261e43af00895510e6c0225ab438f00896b10ddc0225aa435b00896610cbc0225ad432b00894dd0c7c0221ec431b00899810b6c022667415b0089995049c02263b4117008842d035c022045408304c8126309a21e0778c060208a2e10485d2008801a0228aae3b686d20359bd6056839504ccc268878a2e027412700d81de0498c269eea21aa128b7a0f5869a985888a094a21e008805aa128b7a31c9ba637a80d60f981320e5817a1f485d62239fa9049e7ba02240cb0088bae9ee8e5e00da21a0068252365a8822b18b7a386841a0f587320888b022c9a31e0328b726ba40cb00886d2049891e17580220778c26035977a032856a1988115052c04606381490b2c10a01642772a8a1d9084c71a00041ef2b78221079d7ae01641139818089001c79e0cb865a00140fb050917201d405b03e81ee01682125b381de04440fb079805a03e879e4b182120c695c22b286de34f424b2ba8e060c740fb079805a85582120928e1603e424b85581ee079831a570854e05341ef0168276008824a07b81121e7a15619a41ef07b824b04482ca097824a347805a0aa857259942cb162805907bc05a09281ed0aae9c6385879e0de894635e82ed044c212079805a34f81e64b1805a04496d600e898e03e424b0928059079c1e608482da0b2805a0d482f605395b60348aa21c582aa56b42db0b2805a0b6831a07995720c482f656d41e70b2805a5fb81e50c6c27601642cb0b28059080c96200e41130d1805b08081de008831a6388112084994a2c38202653892a3828d9e0ca94460bd80d23109936804805a13a954a8738e42622432b008831a638994e367811265282120d3958e5fba15631087320f380d229f431b82b8113008994a080821249a969e04483420779446653892a5fb8e0a64f8c4236280d264d822e6389b6a41b80e2094a85a888871e31c8962063831908bcd8a2c3973e1d58d9e81d90720f388ee64b4203008994a08880222c9993600a82126518b22310a3b2403a08664f82020d7958d080c0226528022651802a08497ee64f82024038d8a8218fe6612a77208b4203008994600a821264fa13a224885a732a7e9079c0222b2801a084834639387860ca86de0a48202088a5ae0798ec62b888763c9432b0068aca1b796c60c496810b2c2120d183525b495be4af8aca1b782c90b6c2120b6a9360ca83465b4432ba4d834608042db0848352092a0ae53842cb0d5947909dc352084424b0d1821300899420b699ce0d698fe084824a56e421300899420bd99be0ca98aa15c81760848fde0d799c9084c0220b294720b699ce0d698fe36799420ca98aa09d96ca084a13e205a01201642cb00882c90d6c02265082da09da0ae5b2432b00899420b682765b2a9461e595ba68387fd0b6c0226508e160b6825ea1b83ad0b6c1de62a8022650857205d42cb0d2994109de7b66738212672824a63f86be1d2822200ea1262c0825219899bd092d9ca0c497ee66f42130088929080ceae5fb81de5b1906e5b58aa21c58d8a09483c107bd38a0d596c9079d6ca01681ee5b197ee07941ef07b80d25af41ef2a88eae99e900e8218fe63628bee982822d079c35253840fb0d495c1016d9b6008993a01696c24ab835256c83562b286de51a405b008834664e40531f981f5010c212080403700881de30a81e60108c3a30283ca0f7876e0fc8035010c1e630a805201680420228c5a2f18249016c05a017839a182860e1289c1d014c0220798c2a3098c16301808a0148d5e017871e1c4840a1c8843a07b86d24ed80f904cc2ca04c888e05f41e730a8156079425796d94b9035c02234d837624a835a035869e6f2417305c85f6519421b086806a01d411f008811d092e22a1324213182860677542037a282561839d65079c40201d41df30a801a2828d46061c08a055ca2e00e414701683f60614127008891e1b4844d044c022049994103dc5c67da40ab008891d027c41208f402f6e9823500ac0d20088e8a690892e675814605783c600a80f6027802e17b89aa34c8c3294e959e2d5869e3c883b2936815500ac02202a9a423698b3e1298b5e3a28e169f3a296772827600a8d962c882da321811209281e900ac0226908da63a28029051c0f6008814600b9a42129879e93f4147008802e3a29a4267581463c881e61b441470089a423a280aa86e8da62ee802e0278ea6567805e38a99d62cf8e163c8a7ce327a29636e8f5aa3286867eb808a0508f624f79ea613d9d0d044c5263ac40ab00884a6690892e1e781462ae8ac22b2805e1f8a4fe044884a02aa6ca38aa02a3c0a025051c0226908ac227b8e8a369a29633c889e0089a42) (ReplayFast.packedGroup 6 0x4280e2088825a0b082d20708bea00b40370bd800e00e9eb20228bb60868c5a04c80d232a402706d95cd008c1820ef80222d092b200a8e8a00e800e01c821a18984de28c825a0098081008c02a3a2803a003807200882222c8821a137825a0478081008c00e7ac802200a841208d402300d802a017801e00e800e01c801a001821a05887e204e82660b082d2159854e3628e2a088840206384ee2b78ae274c80f2008803e0228d5e98e403f9ee8c4674e403700d805e1c7871215940370888b22034802a017803a094823627689ea016871e07f8712119886a11d401f003840e00e8072006821a139836636b80be07ca0ae00d80ea00781c204f8242091a97691a868a148829900dc1ee028401f22f8235003c01a00e820200d8b4208880d22b8800e086813e01384e609682620b5a1562588e1e2e086eea2c80260de8da236a8dd2116854a007803e1b7800500fc1da012802a27e803e69d404b1158049013e0ae00dc00e00d8b3a080803a013821a04f852208880c22b88b22139a21a195865218c80ce3db404f00d8202006803a086813e01381a206e8962058404f080821a04f80362ce803a09480c2139836608883fe191864236ba9762c8a69a886808a18c80ce31c823e276a6f62a6802a16e8dfa29a800a05e87160274037003820200e8036096826208681c202d80c2148803a08883fe2b7864a01340c3080803a096826208681c202d82222b7804e1ac80b314183fd00dc16208f820200e82222c88b26086a21a8c881d61008c0a02285923588035027c116030400f0038202086852208886ee2c88b260098186130809e9a2a84a046409f080821a0038522009818613086ee04f801a04684562d182222c88ae22b7803a379809e3568bf203240270f8883e022400f080801a00e821a04f800e022802626f8962092400f086800e09540ab3a183f1003c22a080821a04f800e0558285003c00e02c80ae0faa07202a4287080821a04f822a006803a25880aaa4b809e058422b080801a00e8586001823e00982f60a1822a26381310a1c21a055808a095cc5a034889d092e69a0ff422b276822a04f81d600d8d620e8836108acd5e050402708080ae81c802600382e600e420308a8201081d9b214682031bc8005071c43631e842d04ac17609c812906dce4612d41ab0d482c505bcdf681c413b1dc8579045c8ce0cd95fe0d188cd035d4e60d18435029c2ba23c8285023c2b21f59fb100cc0be028400700180320ab816100cc03200180d60bf80a604e82fe029808e00c8006035943652f831204590bd04ec16e0d193a1029c03204e834607780d604e80a6001811642f81aa4198fee037984905ac08a9a8807504ec032001939602394361ce80d619f81de04e86ce144413b1c581c61e69149029c03208081de00a408f04e816a00c80060359396058871641b86be094826642f867252f808e1e98305023c03204e816a00181626da906e09980d61c5939609490be19c94be077817606d80a60349a7a1408baa31e805a023880906dc6be36b87929b5416b00c80d63aa8202077817504ec0320d1816a00c813a03541ab00c8006035939a1c58d8aa179aee13b938d05ac03206d86be1e4830504ec0061e193a100cc0d213a841e129803225d84aa154897e209848d00cc4aa00184a216b8032169906e12b403316984ae10784aa09481de00a8032099856a44490bd00cc1b6107400706a861e00c803a05a837a09182521e785ba06a9b820bf868e16d861e035a83e36c8716001877a42f40070de82460f6879e2d08b2209b8aba0c5813a001416b06a80d608082560d487860bf816a034949505ad7ee42f8aa22c3816a1c5867e18680de185416b16d97ee42f8aa20a2861e1c5867e186824a483844a016941ea7993d242d83aa05a820637882cd095c1aa03594be0bd84b1080c0d63a5a36506ac0d682b84ae14583521e182fe6e09441035c5be03590ce171941a09594ca12794ba034949222b94a287da25606a8201171e946035425717182fe1279b8209545c7315849d16fc25612745b321b805916bc33a0bf45aba5d8059084cc7e08445a71878031154c55212d84a627084b9008c0221b2453b0088539093c02209341ff00881fd166c022341427b008827915fc0224b3457b0088cd505ec02205e456f00886c1158c022158456b008873d0b1c0220b1441f008841d06dc02206d40330088031159c0222a3455b008a839155c02293e455300888dd153c02219b453f0088ee914dc02233f453300886b914bc0227a7451f008a265144c022794450f008a591142c02262445070089219140c022a4544ff0089d9113ec02240744f7008929113cc0225d944eb00890a9139c0221b444db00898f5135c02265944d30089951132c0225a844c700898e512ec02265744b7008995912bc02250844ab0089455129c02251244a30089385127c022517449b0089969125c022565449300896a5123c022513448b008996d121c0226624483))) (q (q (ReplayFast.packedGroup 6 0x3540fb03480fa035414b05280d5055c15603541fb03481fa03544071cb80d503cc0f203543fb11180d50fcc53203543ef034852e03541f307c80d50fae57e03541ef03580d207b41df07780d50f8d82a03541db07680d50f5d09603543cfa3380d5070c0d207080d50f0dfa603543bb9dc80d506dc0d603481b50eae5fa03543a30349bcd069c1a6035419f034819e035438f8ff80d50dfe1c2035437b03580d291441d707580d50dcd0420354367034a1d50d8d72e03543530348f1d05bc16e035434b16780d50cdc596035432716080d50c8c55e035431b16280d50c5cd26035431331f80d50c1cc7a03542ff034903203542fb03484d50bbc0d257342e703484d10b7c0d267e42db0348d150b5c0d213242d303496dd0b3c0d213142cb03484b50b1c0d24b642c334b80d50aec9a203542b726a80d50aac9b203542a327080d50a7c0d2676429b26d80d50a5ce8e035428f3aa80d50a2c0d21194287034843509eccce035427715c80d509cc576035415f05780d509ac0d262c426703483cd095c0d25b9421303480d607e8211093c03a03ac28a5fd80e9089c602089424b5fb8375087c4020be822102bc21e1e78e160ed80ad035c0d6003400700180c202742470dc8b29090c18200e81ea09182e505dc176003423f03484360ce84c908ec0d267d42370cc839908cc3420d3832908bcd1e3ac4193347819108acd1e257421b34788d5072cd1e0724207347a48506ecd1e06e40ab34780a901bcd1e01b416b347816903ecd1e03e41fb347859107ccd1e14741ef347850d077cd1e14241db3478e7d075cd1e3b541c3347889d06dcd1e9a741a73478909067cd1e9a2416f3478d11035cc2a035415f34783f1024cdf605b937e02440af58499ee02b81b504fc172039413321e8196259407b01e85420bda41a021807604c8522057407b021813204f807a01d851a057c1fa02f413f2ef813d04ec53a138819d04cc1320578bca24384428808139057c08a021cbda021813f218822100ce206057813e854829e0a8824285581c206f80d2060803201f82ee069800e156a6dd069cb6a05a413f04f815f01d807e854824285582e504fc0d2854829e0a88242855804a881813e070803206d807e081808a0038c5a10c855a227406f035815e266806d038c28e03841932f988d505dc10e001414f06a9b69016c5b2047805904ac34a012412316c811e25b41070648201038c1062a640d70388cca03540eb87d8b9d037e5ba01640d703880d682b80dd038c04a03540df49580d603798f20b68d9e0b680d600a81760d3814e85597ee1cc831a11c8b162a88e0a87389ae03484b9037c0d60c3837e0b740d703a856203886ce11880d6495812a0378da611c802a9f3a2965fb83c292b831a0ea8d8a37a9ef9038c0d61588aca04a80de36980ea11c84f600a8b3ea388cba2eea8ca2a9879a385a29636e81ea069a42212e81220638bf200e40d715880ea11c80d60389b69073c5b225941cb0768fb506ec1da27e41b707681c906cc1da073400708f8005047c11e001410f043800506ac2ca00141a30688005064c19200141970658005062c18a001404b0128005067c1b20f941873a587f905edb7a00041632c18275055ce8e12f414b167857d04ec886214405b230805904cc8a6016411f2758059043c10e01641173038059044cc1e016410b22f8059041c87201641032b0805903cce9a2e940eb29780d705d838e09c80d5037c17603780ea0d1847103ac0de0fc817629782da0ce8a5e05d802a05380e26da800a5fb9256093831a13b8aa208b84b9038c17600a8342001810a5fb80d2016831a20084b9037c3f2035c38e5c3871600240cf0ee81ea1e48f15032cc3201640bb02e83d5030c10600140bf08c800502dc142070820102cc27a13f95ea0cd8479028c0a27799e7e0fe8df678f40a310183ee7b98df67a840731148075012c072077804901cc2aa012c04a02880d201c819e003842a30c920501cc2222c8803a02d81820c982960fc803a00a83be41a80d202c814a01c820102dc07e18940b31649d35028c0d20228bb605a4083345848611e847e126954a0f2405f040833e1f7404f2b289ca9ae898900ac02a012cc2a0034047037886900fc7da05f403713f837500cc03a01c82e500bc23a6ad8d2e0ad4027009802306a80d5007c17e34b8269003c03a0038072008801e0d980be00b83f22cf8da63e982e609088a100bc00e00e801e0888b22309a21d007c01e008821a00e800e01c801a038825a070804600b8112302818d00bc00e00780d20428156117889e022401f008801e003803a00b82d20b080720888ade2b888a220e401f003803a01c821a007802200b825a13782c20c88dc636b8da2170843e302840202c402f00e82f62eb40230868022007803a00380720069eb20228c5a2ed8ac600b803614f836600c40370019eb20228bb60068c5a2b1807209682c2a3884dea328f7a6919a7100bc00e00e9eb2022821a01c8036) (ReplayFast.packedGroup 6 0x36404f01380222c2802a0d883d2403404f013807e012805a0bd80820ce848211a80c2005844e0c980d9020c04a079407f0088b0a00a836240382b60d080d20d3806e81083d20578062009c79e00940630928231013c0220ad804e034806101bc02200483060fb81c66e083e5018c216018404f0088b0a00a8362403a086012805a0f6804e01b802201282220ef803a02f8b2204c8252062896228980b101bc04e02f80222c2802a0d8900e8218166091822200e8b220948a26126404f012805a369820668a804d016c0222c2802a0d8900e00483d212185365fb83f5013c02238582062ce8b0a00a8362403a0863f282b601381ee0f4809a0c889020f288c64ac404f0088da60f682062ce804a088803a050808a2b88b22094807e0638a2601380b1015c34e0fd404700e801a25880c204140370118021004c036004a946016806e015832d01bc0120168036a51805d015c012393803605780560088e4e00a805a004846e0ad97ee11aa13a4028aa22818036a518b321368d9e0a08ff6219813a0f08476068802200a82b684e900e2a88b128c58cc204889722b98881016c02200d8012393815e01597ee3828b1aa51806e11e837611f83d60d08d9e1d5849a0e3805901bc02200d82960048e4e05780563828b1a0c1a9463628e361019052049a5ea0e640130088036004802a10b81c60208b1a0ca806e81d8409020c03688280c501bc78a010821d015c2921e286be066930e0e98dc2015405b06a806d00dc022393805a0ae8082012802a05780360239b6a0c780a21b3801610e83de0cb83ea13640a35fb8aca29b82ea3809866a2083fd023c02200a801210b83ae106832a09fa1420dc4083008805a0ae8e4e00a815e02380a2034814a05f86b67ee97ee9b980f5016c022393805a05b83f202e804a00a815e03197ee05380820c7a01e166809604e40c7008801210b841a0f5849502ece4e00a815e031405b393815e0168976047808e02882924c38dae044a8ca16a40a3023802a03980222c280a20f784da367875203c97ee2a88469028c0222c2830638282720ec80a241c907e3f9901a38da13a3619b4e0f240a3367973e3959dfe0d6408f00482720eb405b00880ca0458b3a0408e4e00a815e07c82b66d480ba05280360169c0a01b8c3a0288439004c0120238012012834e03940c700882aa39381ba077816e811408f1e5802700c8039004c02a00482ae0278022009808e0ce8489023c156008402712483d60e640133938012008832e057839a0ad8ab28ed900e009803601b83d2079406f0088102047805a069837d004c012009806b0478175004c3320088e4e057801200882ba00d800e0808bb60bf816a316806a03140270d38235008c0220a28022009835608e402701280260088239009c0220d18255008c0220ab8026035812a008c0220bb802203782c6035828e005803a1c5825a098833e0b4a25685580ea387806e0a781ba09a827a05f821a02340df00897ee0b680d6084804a0b4803a094801606180da0b74023035828e084802200580da0578309036cda62cf803a2b2801a06082222b88bf206380ce2e180f9008c0220d580d5008c04a00840d700e80d60368285035c01609480d65fb826200a82ca0b68e5225d829a04081aa27480dd036c0d601282ae00940d70b280d605780da0b59b8203b40db0d082c9035c0160b282a200a80da3618d8a03582da09b92aa0d983a20e540db0b280da2a88ab20b697ee0a140db0b282a200aa40a402900e84f8fe60ee80da0b383420b598f20be8e0a0f8a2620f382661cc82e610081be3c48381036c2ca0438286a4d80d9043c34e0b240ef0d38285039c2720f140db0d082d5005cdf6005409736283060ada13a394900e09492b9010c1fa0c48041005c02a00540431c78001005c0da005830631c8dea133803a06082f219286ee00c8e7a01080e636282da6d38025010c3060c48e321c5a02210083ee099875a0be401737a804281480e606d819e0708bb63168c52005404337a80ee06d819e0708bb63168c52002801700682e2025863e3c585c20108016109839d03bc002182860e7a182a677440d705c813e0898151031c36e062803a03b8241004c1420228086400801280d831680e852a04b8201004c08a0218012400814200680c673683160c19cde2f081ae035811e20c8192109a5d60e187d211a40d72f98c66035852607640c700388fa051808a0219002004814204389f61099fc21f480c5043c97600d84220c240c72f084261059fc205e9ef217d85a2814a04e35d81ad00dc04a003803a04380c209482222c880c6058803620c823d058c16202c40c7031847a54b82c9079c2f60dd41a72f281a60de81e5035c22e035419306480d5086c22a03541cb08680d5034c0d207280d5081c0d6034820506ec0d603481b902ac0aa035406f034806e03540df03480dd00bc02e03540830348081007c01e03540230348021009c0d2009416b03580d205a41c703481c6)) (q (ReplayFast.packedGroup 4 0x42807610a81c9015cb3e9cc8546105a511010c0220c180322ed800100cc71600440270d5801300e801200c8042009839a11b801609783c63698e162cf801a0168792018a2f607a818e01540630088032004846e0c1801601881264aa847a362806a7efa0321a0883203284f101ace160678f1603381d60464063021835204683020678f15016c01200c8042009839a11b801609783c63698e162cf801a0ed80570888022094830600a8b2211e8d8a0158a9e040a2220aea571015c0222c8847a2b882520c1802a2fc841a13e835e1638fde2b58fd20ea848a01a82ba43e401300c80120564043010846d00cc0320708032067803a07e8056385845a033405700e8022094802a00482222c884868a3804f032800d00cc012013806200e803201b80ea015403300e805a1e78031016c05a013406f004856d016c02200a83420164063008804e00a82b606e83420d3806e810815e00883fa733825e07880ae06c9d2d016c05e0258061013c022016802a0ada13a403a0862a8803a0948bee004804e36283e5013c022016802a012804e01f8096155407f36982222b88ade00e810206a825a038826202d405b008804a00482222c8848611a80b20c1801600081fe) (ReplayFast.packedGroup 3 0x2be4007000804a0019186006800a005401f0c68011002c02200482ba00a803e1f687e6002401b062819600e896202740170ef81cd002cdf607d4007000800a0c38006003400b0cf8011000c01200580020028032014801200882760cd82ba0ad80ca5d240030048022002830600c800206d828e084834a0cd801a2ed81c200b837a3148c5a01c807a00780aa0578dce37c87a60159f0601082c202940430ac81d20af820a0838136019836a0e4400b00280d2013400b0038022004830600c800201082fe31681b6016820201d800a37c8b8e084838a03282060628092090405b))))) (q (q (ReplayFast.packedGroup 2 0xd8041000c032002805600a804e0d8900e00097ee0088019016c04a000c00202740230f48021015cb0a00840130d28011014c00268540430009a2100fc00257f403b09d801100cc346004402f00098cd006c0025be400b0009705001c006002824e005c002017400b00180120008356) (ReplayFast.packedGroup 1 0xc00200f800600e802e00597ee010800e014801e002400f00d804d000c0260128001002c0fe011800d001c04a01397ee03480060098052)) (ReplayFast.packedGroup 0 0x82ae0048059)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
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
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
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
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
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
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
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
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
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
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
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
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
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
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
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
  have Z2197:=zu 41 1 [43,57,9] (by decide)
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
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2451:=zu 47 0 [45,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3473:=zb 15 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3538:=zb 22 1 (by decide)
  have Z3539:=zb 22 2 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3548:=zb 23 3 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3606:=zb 30 0 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  intro h16 h24 h26 h70 h78 h88 h90 h93 h112 h116 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u52 := (R u116 (m.sepC 51 (by decide)) 116)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u77 := (R u109 (R u93 (R u78 (zu 12 1 [13,28,44] (by decide)) 78) 93) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31009 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 42 4 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u24 Z1001 24),(zp true [7,22,26] [] 0 0 (by decide)),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1664,(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),Z1664,Z1664⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z180,(zp true [11,31] [32] 0 1 (by decide)),Z180,Z180⟩,⟨(R u24 Z1157 24),(zp true [11,19,26] [] 0 0 (by decide)),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1967,(zp true [26,35,55] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨Z2833,(zp false [6,20,29] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u24 Z365 24),(zp true [22,31] [16] 1 0 (by decide)),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1323 26),(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2101 u112 112),(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u124 Z3101 124),(zp false [17,20,33] [] 0 0 (by decide)),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨Z2329,(zp false [24,57] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3380,(zp false [20,24,53] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 2 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1065,(zp true [7,26,62] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1769,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),Z1769,Z1769⟩,⟨bk49.2.2.1.1.2.1,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.1,bk49.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,21] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1196 u88 88),(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2020,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z2020,Z2020⟩,⟨(R Z2861 u52 52),(zp false [6,54,63] [] 0 0 (by decide)),(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [26,37] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1388,(zp true [14,21,37] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2204,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z2204,Z2204⟩,⟨Z3182,(zp false [17,27,53] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨(R u16 Z786 16),(zp true [7,11,19] [] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1580,(zp true [19,21,62] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [29,57] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3500,(zp false [24,27,54] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 62 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1101,(zp true [7,37,38] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1833,(zp true [22,26,41] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2750,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),Z2750,Z2750⟩⟩,⟨⟨Z328,(zp true [14,55] [32] 0 1 (by decide)),Z328,Z328⟩,⟨(R u24 Z1214 24),(zp true [11,26,55] [] 0 0 (by decide)),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2052,(zp true [31,41,55] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2942,(zp false [9,20,63] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [31,41] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u26 Z1415 26),(zp true [14,26,35] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3262,(zp false [17,53,57] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨(R u26 Z894 26),(zp true [7,14,26] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1607,(zp true [19,35,62] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk113.1.1.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3569,(zp false [27,29,39] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z139,(zp true [7,41] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1128,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z1128,Z1128⟩,⟨Z1885,(zp true [22,41,55] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2787,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z2787,Z2787⟩⟩,⟨⟨Z347,(zp true [21,26] [16] 1 0 (by decide)),Z347,Z347⟩,⟨(R Z1304 u90 90),(zp true [11,35,62] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2069,(zp true [35,41,55] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨bk107.2.2.1.2.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z593,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z593,Z593⟩,⟨Z1456,(zp true [14,35,38] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [17,63] [40] 1 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨(R u124 Z3308 124),(zp false [18,29,57] [] 0 0 (by decide)),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z967,(zp true [7,19,41] [] 0 0 (by decide)),Z967,Z967⟩,⟨(R u16 Z1631 16),(zp true [21,22,55] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u116 bk113.1.2.1.2.2.1 116),(zp false [3,24,57] [] 0 0 (by decide)),(R u116 bk113.1.2.1.2.2.1 116),(R u116 bk113.1.2.1.2.2.1 116)⟩,⟨Z3656,(zp false [27,53,63] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 47 2 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1018,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z1018,Z1018⟩,⟨(R (R Z1675 u80 80) u88 88),(zp true [21,35,41] [] 0 0 (by decide)),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u124 (R u116 Z2663 116) 124),(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),(R u124 (R u116 Z2663 116) 124),(R u124 (R u116 Z2663 116) 124)⟩⟩,⟨⟨Z187,(zp true [11,38] [32] 0 1 (by decide)),Z187,Z187⟩,⟨Z1174,(zp true [11,19,41] [] 0 0 (by decide)),Z1174,Z1174⟩,⟨Z1983,(zp true [26,38,55] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨Z2837,(zp false [6,27,54] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R u24 Z369 24),(zp true [22,41] [16] 1 0 (by decide)),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1327 26),(zp true [14,19,21] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,24,27] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z729 16),(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u26 Z1530 26),(zp true [14,55,62] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk45.2.1.2.2.1,(zp false [27,30] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3433,(zp false [20,27,53] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 61 0 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1072,(zp true [7,31,41] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1778,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z1778,Z1778⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z268 u14 14),(zp true [14,26] [32] 0 1 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u24 Z1202 24),(zp true [11,22,31] [] 0 0 (by decide)),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2032,(zp true [31,37,38] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u116 Z2871 116),(zp false [9,17,29] [] 0 0 (by decide)),(R u116 Z2871 116),(R u116 Z2871 116)⟩⟩,⟨⟨Z459,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z459,Z459⟩,⟨Z1392,(zp true [14,21,55] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨bk43.2.1.1.1.1,(zp false [3,39] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3232,(zp false [17,29,39] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z796 16),(zp true [7,11,31] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1590,(zp true [19,26,31] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.1.1.1.2.2,(zp false [39,63] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3517,(zp false [24,29,54] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,14] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1105,(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),Z1105,Z1105⟩,⟨(R Z1858 u52 52),(zp true [22,31,38] [] 0 0 (by decide)),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨Z2760,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),Z2760,Z2760⟩⟩,⟨⟨Z332,(zp true [14,62] [32] 0 1 (by decide)),Z332,Z332⟩,⟨(R u24 Z1218 24),(zp true [11,31,37] [] 0 0 (by decide)),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2057,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2057,Z2057⟩,⟨(R u124 Z2986 124),(zp false [9,24,39] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [31,55] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1421,(zp true [14,26,55] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3267,(zp false [18,20,30] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨(R Z930 u90 90),(zp true [7,14,41] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u93 Z1611 93),(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,17,27] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3575,(zp false [27,29,63] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z160,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),Z160,Z160⟩,⟨(R (R Z1145 u70 70) u88 88),(zp true [11,14,21] [] 0 0 (by decide)),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨bk109.1.1.2.2.1,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2807,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),Z2807,Z2807⟩⟩,⟨⟨Z351,(zp true [21,41] [16] 1 0 (by decide)),Z351,Z351⟩,⟨(R u26 Z1311 26),(zp true [11,37,55] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2081,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z2081,Z2081⟩,⟨(R u124 Z3085 124),(zp false [9,53,63] [] 0 0 (by decide)),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z606,(zp true [37,41] [16] 1 0 (by decide)),Z606,Z606⟩,⟨(R Z1460 u90 90),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk45.1.2.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3322,(zp false [18,30,54] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z984,(zp true [7,19,62] [] 0 0 (by decide)),Z984,Z984⟩,⟨(R u24 Z1636 24),(zp true [21,26,37] [] 0 0 (by decide)),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨bk113.2.1.1.1.1,(zp false [3,27,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3680,(zp false [29,30,57] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 48 4 (by decide)),(zp false [30,57,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1029,(zp true [7,26,31] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [21,35,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u124 (R u116 Z2669 116) 124),(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),(R u124 (R u116 Z2669 116) 124),(R u124 (R u116 Z2669 116) 124)⟩⟩,⟨⟨Z191,(zp true [11,55] [32] 0 1 (by decide)),Z191,Z191⟩,⟨Z1188,(zp true [11,19,62] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨(R Z1992 u70 70),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2843,(zp false [6,29,53] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(zp true [22,55] [32] 0 1 (by decide)),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1362,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1362,Z1362⟩,⟨Z2176,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2176,Z2176⟩,⟨Z3169,(zp false [17,24,39] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1547 93),(zp true [19,21,31] [] 0 0 (by decide)),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [27,57] [40] 1 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3460,(zp false [20,29,54] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 61 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u93 Z1083 93),(zp true [7,31,62] [] 0 0 (by decide)),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1782,(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),Z1782,Z1782⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z273 u14 14),(zp true [14,37] [32] 0 1 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u24 Z1206 24),(zp true [11,22,55] [] 0 0 (by decide)),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2043,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z2043,Z2043⟩,⟨Z2880,(zp false [9,17,57] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z496 78),(zp true [26,62] [16] 1 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1407,(zp true [14,22,31] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3237,(zp false [17,30,33] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,11,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u93 Z1599 93),(zp true [19,31,41] [] 0 0 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3525,(zp false [24,30,63] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [7,26] [16] 1 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u24 Z1109 24),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u116 Z1873 116),(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨Z2773,(R (zp false [5,27,63] [] 0 0 (by decide)) u70 70),Z2773,Z2773⟩⟩,⟨⟨Z336,(zp true [19,31] [32] 0 1 (by decide)),Z336,Z336⟩,⟨(R u24 Z1222 24),(zp true [11,31,55] [] 0 0 (by decide)),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2061,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z2061,Z2061⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [9,27,29] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [31,62] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1430,(zp true [14,31,37] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk43.2.1.2.1.2.2,(zp false [17,29] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3274,(zp false [18,27,39] [] 0 0 (by decide)),Z3274,Z3274⟩⟩,⟨⟨(R Z934 u90 90),(zp true [7,14,62] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1615,(zp true [19,55,62] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,17,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3606,(zp false [27,30,63] [] 0 0 (by decide)),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z172,(zp true [11,14] [32] 0 1 (by decide)),Z172,Z172⟩,⟨(R u24 Z1149 24),(zp true [11,14,35] [] 0 0 (by decide)),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨bk109.1.2.1.1.1,(zp true [26,31,35] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2819,(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u16 Z355 16),(zp true [21,55] [16] 1 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u26 Z1315 26),(zp true [11,38,55] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2088,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z2088,Z2088⟩,⟨(R u124 Z3091 124),(zp false [17,18,29] [] 0 0 (by decide)),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z614 u80 80),(zp true [37,55] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1497 93),(zp true [14,37,55] [] 0 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.1.2.2.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3351,(zp false [18,39,53] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z989,(zp true [7,21,35] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u16 Z1641 16),(zp true [21,26,55] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3708,(zp false [29,33,54] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 3 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R Z1036 u88 88),(zp true [7,26,41] [] 0 0 (by decide)),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1742,(zp true [21,37,55] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R u124 (R u116 Z2674 116) 124),(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),(R u124 (R u116 Z2674 116) 124),(R u124 (R u116 Z2674 116) 124)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,62] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1192,(zp true [11,21,35] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1996,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1996,Z1996⟩,⟨Z2854,(zp false [6,39,54] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(zp true [22,62] [32] 0 1 (by decide)),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1382,(zp true [14,21,22] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2200,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z2200,Z2200⟩,⟨Z3176,(zp false [17,27,29] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R u16 Z782 16),(zp true [55,62] [32] 0 1 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1572,(zp true [19,21,41] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [29,39] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3489,(zp false [20,57,63] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 62 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u24 Z1097 24),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨bk107.1.1.2.2.1.1,(zp true [21,55,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2734,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2734,Z2734⟩⟩,⟨⟨Z310,(R (zp true [14,47] [16] 0 0 (by decide)) u112 112),Z310,Z310⟩,⟨(R u24 Z1210 24),(zp true [11,26,35] [] 0 0 (by decide)),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2048,(zp true [31,38,55] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,20,24] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z509 u90 90),(zp true [31,37] [16] 1 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1411,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1411,Z1411⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3255,(zp false [17,33,53] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,11,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1603,(zp true [19,31,62] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3546,(zp false [24,53,63] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [7,35] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1113,(zp true [7,41,62] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1878,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),Z1878,Z1878⟩,⟨Z2783,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z2783,Z2783⟩⟩,⟨⟨Z343,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),Z343,Z343⟩,⟨(R u24 Z1227 24),(zp true [11,35,38] [] 0 0 (by decide)),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2065,(zp true [35,37,55] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨bk107.2.2.2.1.1,(zp false [9,27,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z576 16),(zp true [35,38] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 Z1446 124),(zp true [14,31,55] [] 0 0 (by decide)),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨bk43.2.1.2.2.1.2,(zp false [17,39] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3284,(zp false [18,29,30] [] 0 0 (by decide)),Z3284,Z3284⟩⟩,⟨⟨Z953,(zp true [7,19,31] [] 0 0 (by decide)),Z953,Z953⟩,⟨Z1623,(zp true [21,22,35] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,18,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3641,(zp false [27,39,54] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z176,(zp true [11,22] [32] 0 1 (by decide)),Z176,Z176⟩,⟨(R u24 Z1153 24),(zp true [11,14,55] [] 0 0 (by decide)),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1956,(zp true [26,31,55] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2827,(zp false [6,18,53] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z360,(zp true [21,62] [16] 1 0 (by decide)),Z360,Z360⟩,⟨(R u26 Z1319 26),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2097 u112 112),(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 (R u116 Z3095 116) 124),(zp false [17,20,24] [] 0 0 (by decide)),(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩,⟨⟨(R u78 Z716 78),(zp true [38,41] [32] 0 1 (by decide)),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u93 Z1507 93),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.2.1.1.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3372,(zp false [18,53,63] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R u24 Z994 24),(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u24 (R u16 Z1645 16) 24),(zp true [21,31,38] [] 0 0 (by decide)),(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨(R u116 bk113.2.1.2.1.1 116),(zp false [3,30,63] [] 0 0 (by decide)),(R u116 bk113.2.1.2.1.1 116),(R u116 bk113.2.1.2.1.1 116)⟩,⟨Z3715,(zp false [29,39,54] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 4 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1003,(zp true [7,22,31] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R (R Z1672 u80 80) u88 88),(zp true [21,31,62] [] 0 0 (by decide)),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u124 (R u116 Z2659 116) 124),(zp false [3,39,57] [] 0 0 (by decide)),(R u124 (R u116 Z2659 116) 124),(R u124 (R u116 Z2659 116) 124)⟩⟩,⟨⟨Z184,(zp true [11,35] [32] 0 1 (by decide)),Z184,Z184⟩,⟨(R u24 Z1158 24),(zp true [11,19,31] [] 0 0 (by decide)),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1972,(zp true [26,37,41] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2834,(zp false [6,24,54] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z366,(zp true [22,31] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R u26 Z1324 26),(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3105,(zp false [17,20,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(zp true [41,55] [32] 0 1 (by decide)),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨(R u93 (R Z1517 u77 77) 93),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨bk45.2.2.1.1.2.1,(zp false [24,63] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3382,(zp false [20,24,57] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 8 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R Z1067 u29 29),(zp true [7,31,35] [] 0 0 (by decide)),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1772,(zp true [21,38,55] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,22] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1197 u88 88),(zp true [11,21,55] [] 0 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2021,(zp true [31,35,55] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u116 Z2867 116),(zp false [9,17,20] [] 0 0 (by decide)),(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [26,38] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1389,(zp true [14,21,38] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨Z2205,(zp false [3,6] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z3183,(zp false [17,27,57] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z787 16),(zp true [7,11,21] [] 0 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1581,(zp true [19,22,31] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u16 Z2451 16),(zp false [29,63] [40] 1 0 (by decide)),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3501,(zp false [24,27,57] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [7,11] [16] 1 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1102,(zp true [7,37,41] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1837,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨Z2751,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z2751,Z2751⟩⟩,⟨⟨Z329,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z329,Z329⟩,⟨(R u24 Z1215 24),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2053,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z2053,Z2053⟩,⟨Z2946,(zp false [9,24,27] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [31,41] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u26 Z1416 26),(zp true [14,26,37] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.2.1.1.2.1.1,(zp false [9,63] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3263,(zp false [17,53,63] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨Z906,(zp true [7,14,31] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1608,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),Z1608,Z1608⟩,⟨bk113.1.2.1.1.1,(zp false [3,9,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3570,(zp false [27,29,53] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z141,Z141⟩,⟨Z1139,(zp true [7,55,62] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨Z1890,(zp true [22,41,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2795,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z2795,Z2795⟩⟩,⟨⟨Z348,(zp true [21,31] [16] 1 0 (by decide)),Z348,Z348⟩,⟨(R u26 Z1308 26),(zp true [11,37,38] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2076,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z2076,Z2076⟩,⟨(R u124 Z3079 124),(zp false [9,30,63] [] 0 0 (by decide)),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z594,(zp true [35,62] [16] 1 0 (by decide)),Z594,Z594⟩,⟨(R u124 Z1457 124),(zp true [14,35,41] [] 0 0 (by decide)),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,63] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R (R Z3314 u112 112) u126 126),(zp false [18,29,63] [] 0 0 (by decide)),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z980,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z980,Z980⟩,⟨(R u24 (R u16 Z1633 16) 24),(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,27,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3671,(zp false [27,57,63] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 47 3 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u116 Z1019 116),(zp true [7,22,55] [] 0 0 (by decide)),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1676 u80 80) u88 88),(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u124 (R u116 Z2665 116) 124),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R u124 (R u116 Z2665 116) 124),(R u124 (R u116 Z2665 116) 124)⟩⟩,⟨⟨Z188,(zp true [11,41] [16] 1 0 (by decide)),Z188,Z188⟩,⟨Z1185,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z1185,Z1185⟩,⟨Z1986,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1986,Z1986⟩,⟨Z2838,(zp false [6,27,57] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u26 Z1330 26),(zp true [14,19,26] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(zp false [17,24,29] [] 0 0 (by decide)),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u26 Z1532 26),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨bk45.2.1.2.2.2.1,(zp false [27,30] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3434,(zp false [20,27,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 61 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u93 Z1076 93),(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1779,(zp true [21,41,55] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z269 u14 14),(zp true [14,31] [16] 1 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u24 Z1203 24),(zp true [11,22,37] [] 0 0 (by decide)),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2034,(zp true [31,37,41] [] 0 0 (by decide)),Z2034,Z2034⟩,⟨(R u116 Z2872 116),(zp false [9,17,30] [] 0 0 (by decide)),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u26 Z475 26),(zp true [26,55] [16] 1 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1393,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1393,Z1393⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3234,(zp false [17,29,53] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z797 16),(zp true [7,11,35] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1591,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1591,Z1591⟩,⟨bk49.1.1.1.2.1,(zp false [57,63] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3519,(zp false [24,29,57] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [7,19] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u24 Z1106 24),(zp true [7,37,62] [] 0 0 (by decide)),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1859,(zp true [22,31,41] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2763,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z2763,Z2763⟩⟩,⟨⟨Z333,(zp true [19,21] [16] 1 0 (by decide)),Z333,Z333⟩,⟨(R u24 Z1219 24),(zp true [11,31,38] [] 0 0 (by decide)),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2058,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),Z2058,Z2058⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [9,24,53] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [31,55] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1424 26),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,24] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3268,(zp false [18,24,27] [] 0 0 (by decide)),Z3268,Z3268⟩⟩,⟨⟨(R Z931 u90 90),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u93 Z1612 93),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3578,(zp false [27,30,53] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z161,(zp true [7,62] [16] 1 0 (by decide)),Z161,Z161⟩,⟨(R Z1146 u70 70),(zp true [11,14,22] [] 0 0 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨bk109.1.1.2.1.2,(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2810,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z2810,Z2810⟩⟩,⟨⟨Z352,(zp true [21,41] [32] 0 1 (by decide)),Z352,Z352⟩,⟨(R u26 Z1312 26),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2082,(zp true [37,38,41] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R u124 (R u116 Z3087 116) 124),(zp false [9,57,63] [] 0 0 (by decide)),(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨Z607,(zp true [37,41] [32] 0 1 (by decide)),Z607,Z607⟩,⟨(R u93 Z1493 93),(zp true [14,35,62] [] 0 0 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk45.1.2.1.2.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3326,(zp false [18,30,57] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z985,(zp true [7,21,22] [] 0 0 (by decide)),Z985,Z985⟩,⟨(R u16 Z1637 16),(zp true [21,26,38] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,27,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3682,(zp false [29,30,63] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 53 0 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u116 Z1030 116),(zp true [7,26,35] [] 0 0 (by decide)),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [21,37,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u124 (R u116 Z2671 116) 124),(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),(R u124 (R u116 Z2671 116) 124),(R u124 (R u116 Z2671 116) 124)⟩⟩,⟨⟨Z192,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),Z192,Z192⟩,⟨Z1189,(zp true [11,21,22] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨(R Z1993 u70 70),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u24 Z2844 24),(zp false [6,29,54] [] 0 0 (by decide)),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z386,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),Z386,Z386⟩,⟨Z1365,(zp true [14,19,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2177,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z2177,Z2177⟩,⟨Z3171,(zp false [17,24,53] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 (R u78 Z1548 78) 93),(zp true [19,21,35] [] 0 0 (by decide)),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [27,63] [40] 1 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3472,(zp false [20,29,63] [] 0 0 (by decide)),Z3472,Z3472⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 61 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1091,(zp true [7,35,37] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1784,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1784,Z1784⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z300,(zp true [14,38] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R u24 Z1207 24),(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2044,(zp true [31,37,62] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u116 Z2883 116),(zp false [9,17,63] [] 0 0 (by decide)),(R u116 Z2883 116),(R u116 Z2883 116)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [26,62] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1408,(zp true [14,22,35] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3242,(zp false [17,30,53] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u93 Z1600 93),(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3538,(zp false [24,33,57] [] 0 0 (by decide)),Z3538,Z3538⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [7,26] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u24 Z1110 24),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u116 Z1875 116),(zp true [22,31,62] [] 0 0 (by decide)),(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨Z2776,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2776,Z2776⟩⟩,⟨⟨Z340,(zp true [19,38] [32] 0 1 (by decide)),Z340,Z340⟩,⟨(R u24 Z1223 24),(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2062,(zp true [35,37,38] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [9,27,39] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [31,62] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1438 u60 60),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨bk43.2.1.2.1.2.1,(zp false [17,29] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3278,(zp false [18,27,53] [] 0 0 (by decide)),Z3278,Z3278⟩⟩,⟨⟨Z936,(zp true [7,19,21] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1616,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1616,Z1616⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,18,27] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3613,(zp false [27,33,57] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z173,(zp true [11,21] [16] 1 0 (by decide)),Z173,Z173⟩,⟨(R u24 Z1150 24),(zp true [11,14,37] [] 0 0 (by decide)),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1939,(zp true [26,31,37] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2821,(zp false [6,17,24] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R u24 Z356 24),(zp true [21,55] [32] 0 1 (by decide)),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 Z1316 26),(zp true [11,38,62] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2091,(zp true [37,41,55] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨(R u124 (R u116 Z3092 116) 124),(zp false [17,18,39] [] 0 0 (by decide)),(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨Z615,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z615,Z615⟩,⟨(R u93 Z1499 93),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk109.1.2.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3352,(zp false [18,39,63] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨(R u24 Z990 24),(zp true [7,21,37] [] 0 0 (by decide)),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u24 (R u16 Z1642 16) 24),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u116 bk113.2.1.2.1.2.2 116),(zp false [3,29,63] [] 0 0 (by decide)),(R u116 bk113.2.1.2.1.2.2 116),(R u116 bk113.2.1.2.1.2.2 116)⟩,⟨Z3710,(zp false [29,33,57] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 54 5 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1042,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z1042,Z1042⟩,⟨Z1754,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1754,Z1754⟩,⟨(R u116 Z2677 116),(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [14,19] [16] 1 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1193,(zp true [11,21,37] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2006,(zp true [31,35,37] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u24 Z2855 24),(zp false [6,53,54] [] 0 0 (by decide)),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zp true [26,31] [16] 1 0 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1383,(zp true [14,21,26] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2201,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u126 126),Z2201,Z2201⟩,⟨Z3179,(zp false [17,27,30] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1577,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [29,53] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3491,(zp false [24,27,29] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 62 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u24 Z1098 24),(zp true [7,35,55] [] 0 0 (by decide)),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2742,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2742,Z2742⟩⟩,⟨⟨Z320,(R (zp true [14,47] [32] 0 0 (by decide)) u112 112),Z320,Z320⟩,⟨(R u24 Z1211 24),(zp true [11,26,37] [] 0 0 (by decide)),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2049,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),Z2049,Z2049⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z512,(zp true [31,37] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1412,(zp true [14,22,55] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3258,(zp false [17,33,57] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,14,19] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1604,(zp true [19,35,37] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3547,(zp false [24,57,63] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [7,37] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1114,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z1114,Z1114⟩,⟨(R u116 Z1879 116),(zp true [22,38,41] [] 0 0 (by decide)),(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨(R Z2784 u126 126),(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z344,(zp true [19,62] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1254,(zp true [11,35,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2066,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z2066,Z2066⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z579,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z579,Z579⟩,⟨Z1447,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1447,Z1447⟩,⟨bk107.2.1.2.1.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u124 Z3295 124),(zp false [18,29,33] [] 0 0 (by decide)),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z957,(zp true [7,19,35] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1625,(zp true [21,22,38] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u116 bk113.1.2.2.1.1 116),(zp false [3,20,39] [] 0 0 (by decide)),(R u116 bk113.1.2.2.1.1 116),(R u116 bk113.1.2.2.1.1 116)⟩,⟨Z3652,(zp false [27,39,57] [] 0 0 (by decide)),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z177,(zp true [11,26] [16] 1 0 (by decide)),Z177,Z177⟩,⟨(R u24 Z1154 24),(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1959,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1959,Z1959⟩,⟨Z2828,(zp false [6,18,54] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(zp true [21,62] [32] 0 1 (by decide)),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u26 Z1320 26),(zp true [11,41,62] [] 0 0 (by decide)),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2098,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2098,Z2098⟩,⟨(R u124 (R u116 Z3096 116) 124),(zp false [17,20,27] [] 0 0 (by decide)),(R u124 (R u116 Z3096 116) 124),(R u124 (R u116 Z3096 116) 124)⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 Z1510 93),(zp true [14,41,55] [] 0 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk109.1.2.1.2.2.2,(zp false [20,63] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3373,(zp false [18,54,63] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R u24 Z995 24),(zp true [7,21,55] [] 0 0 (by decide)),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1652,(zp true [21,31,41] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨bk113.2.1.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3716,(zp false [29,39,63] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 47 0 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u24 Z1006 24),(zp true [7,22,37] [] 0 0 (by decide)),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1673 u88 88),(zp true [21,35,37] [] 0 0 (by decide)),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u116 Z2660 116),(zp false [3,39,63] [] 0 0 (by decide)),(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z185,(zp true [11,37] [32] 0 1 (by decide)),Z185,Z185⟩,⟨Z1161,(zp true [11,19,35] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1975,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z1975,Z1975⟩,⟨Z2835,(zp false [6,27,29] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(zp true [22,35] [32] 0 1 (by decide)),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u26 Z1325 26),(zp true [11,55,62] [] 0 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [38,41,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,20,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(zp true [41,62] [16] 1 0 (by decide)),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨bk45.2.2.1.1.1,(zp false [24,63] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3388,(zp false [20,24,63] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,(m.conC 0 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),Z35⟩,⟨(R u93 Z1070 93),(zp true [7,31,37] [] 0 0 (by decide)),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1774,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1774,Z1774⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(zp true [14,22] [32] 0 1 (by decide)),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨(R Z1198 u88 88),(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2028,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z2028,Z2028⟩,⟨Z2868,(zp false [9,17,24] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [26,38] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1390,(zp true [14,21,41] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨Z2206,(zp false [3,20] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z3184,(zp false [17,27,63] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨(R u16 Z794 16),(zp true [7,11,22] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1582,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1582,Z1582⟩,⟨(R u16 Z2455 16),(zp false [29,63] [46] 0 1 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3505,(zp false [24,27,63] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zp true [7,11] [32] 0 1 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1103,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z1103,Z1103⟩,⟨Z1844,(zp true [22,31,35] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨Z2754,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),Z2754,Z2754⟩⟩,⟨⟨Z330,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z330,Z330⟩,⟨(R u24 Z1216 24),(zp true [11,26,62] [] 0 0 (by decide)),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2054,(zp true [31,41,62] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u26 Z2965 26),(zp false [9,24,29] [] 0 0 (by decide)),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1418,(zp true [14,26,41] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3264,(zp false [17,57,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨Z921,(zp true [7,14,35] [] 0 0 (by decide)),Z921,Z921⟩,⟨(R u93 Z1609 93),(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,9,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3572,(zp false [27,29,54] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,(zp true [7,55] [32] 0 1 (by decide)),Z158,Z158⟩,⟨(R (R Z1142 u70 70) u88 88),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨bk45.1.1.2.2.1,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2796,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),Z2796,Z2796⟩⟩,⟨⟨Z349,(zp true [21,31] [32] 0 1 (by decide)),Z349,Z349⟩,⟨(R u26 Z1309 26),(zp true [11,37,41] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2078,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2078,Z2078⟩,⟨(R u124 (R u116 Z3080 116) 124),(zp false [9,39,63] [] 0 0 (by decide)),(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩⟩,⟨⟨Z599,(zp true [35,62] [32] 0 1 (by decide)),Z599,Z599⟩,⟨(R u124 Z1458 124),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [18,20] [40] 1 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3318,(zp false [18,30,33] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z982,(zp true [7,19,55] [] 0 0 (by decide)),Z982,Z982⟩,⟨(R u24 Z1634 24),(zp true [21,26,31] [] 0 0 (by decide)),(R u24 Z1634 24),(R u24 Z1634 24)⟩,⟨bk113.1.2.2.2.1,(zp false [3,27,33] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3672,(zp false [29,30,33] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 47 4 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R u116 Z1024 116),(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1677 u80 80) u88 88),(zp true [21,35,55] [] 0 0 (by decide)),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u116 Z2666 116),(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z189,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),Z189,Z189⟩,⟨Z1186,(zp true [11,19,55] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1990,(zp true [26,41,55] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2839,(zp false [6,29,33] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u26 Z1333 26),(zp true [14,19,31] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2155,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z2155,Z2155⟩,⟨(R u109 (R u93 Z3150 93) 109),(zp false [17,24,30] [] 0 0 (by decide)),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z750,(R (R (zp true [47,61] [16] 1 0 (by decide)) u112 112) u126 126),Z750,Z750⟩,⟨Z1534,(zp true [19,21,22] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk45.2.1.2.1.2.1,(zp false [27,39] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3437,(zp false [20,29,39] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 7 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u93 Z1077 93),(zp true [7,31,55] [] 0 0 (by decide)),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1780,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1780,Z1780⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z271 u14 14),(zp true [14,31] [32] 0 1 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u24 Z1204 24),(zp true [11,22,41] [] 0 0 (by decide)),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2038,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z2038,Z2038⟩,⟨(R u116 Z2877 116),(zp false [9,17,39] [] 0 0 (by decide)),(R u116 Z2877 116),(R u116 Z2877 116)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [26,55] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1397,(zp true [14,21,62] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3235,(zp false [17,29,57] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(zp true [7,11,37] [] 0 0 (by decide)),(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1592,(zp true [19,31,35] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.1.2.1.2.1,(zp false [57,63] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3521,(zp false [24,29,63] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [7,21] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u24 Z1107 24),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1863 u52 52),(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨Z2764,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2764,Z2764⟩⟩,⟨⟨Z334,(zp true [19,21] [32] 0 1 (by decide)),Z334,Z334⟩,⟨(R u24 Z1220 24),(zp true [11,31,41] [] 0 0 (by decide)),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2059,(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),Z2059,Z2059⟩,⟨Z2999,(zp false [9,24,57] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u26 Z1425 26),(zp true [14,26,62] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2241 107),(zp false [17,27] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3272,(zp false [18,27,29] [] 0 0 (by decide)),Z3272,Z3272⟩⟩,⟨⟨Z932,(zp true [7,14,55] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u93 Z1613 93),(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk113.1.1.1.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3579,(zp false [27,30,54] [] 0 0 (by decide)),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z162,(zp true [7,62] [32] 0 1 (by decide)),Z162,Z162⟩,⟨(R (R Z1147 u70 70) u88 88),(zp true [11,14,26] [] 0 0 (by decide)),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨bk109.1.1.2.2.2.2,(zp true [22,55,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2815,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),Z2815,Z2815⟩⟩,⟨⟨Z353,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),Z353,Z353⟩,⟨(R u26 Z1313 26),(zp true [11,37,62] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2085,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z2085,Z2085⟩,⟨(R u124 (R u116 Z3089 116) 124),(zp false [17,18,24] [] 0 0 (by decide)),(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [37,47] [16] 1 0 (by decide)) u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1494 93),(zp true [14,37,41] [] 0 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk45.2.1.1.2.2.2,(zp false [20,29] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3328,(zp false [18,30,63] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z986,(zp true [7,21,26] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R u24 (R u16 Z1639 16) 24),(zp true [21,26,41] [] 0 0 (by decide)),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨bk113.1.2.1.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3684,(zp false [29,33,39] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 53 4 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u116 Z1031 116),(zp true [7,26,37] [] 0 0 (by decide)),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [21,37,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u124 (R u116 Z2672 116) 124),(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),(R u124 (R u116 Z2672 116) 124),(R u124 (R u116 Z2672 116) 124)⟩⟩,⟨⟨Z193,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),Z193,Z193⟩,⟨Z1190,(zp true [11,21,26] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨(R Z1994 u70 70),(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u24 Z2849 24),(zp false [6,29,63] [] 0 0 (by decide)),(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1371,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1371,Z1371⟩,⟨Z2178,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z2178,Z2178⟩,⟨Z3173,(zp false [17,24,57] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 (R u78 Z1553 78) 93),(zp true [19,21,37] [] 0 0 (by decide)),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [27,63] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3473,(zp false [20,53,57] [] 0 0 (by decide)),Z3473,Z3473⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 62 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1095,(zp true [7,35,38] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z308,(zp true [14,41] [16] 1 0 (by decide)),Z308,Z308⟩,⟨(R u24 Z1208 24),(zp true [11,22,62] [] 0 0 (by decide)),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2046,(zp true [31,38,41] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R Z2890 u88 88),(zp false [9,18,29] [] 0 0 (by decide)),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z500,(zp true [31,35] [16] 1 0 (by decide)),Z500,Z500⟩,⟨Z1409,(zp true [14,22,37] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3246,(zp false [17,30,57] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,11,55] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u93 Z1601 93),(zp true [19,31,55] [] 0 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3539,(zp false [24,39,63] [] 0 0 (by decide)),Z3539,Z3539⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [7,31] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u24 Z1111 24),(zp true [7,41,55] [] 0 0 (by decide)),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1876,(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),Z1876,Z1876⟩,⟨(R Z2781 u126 126),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z341,(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),Z341,Z341⟩,⟨(R u24 Z1224 24),(zp true [11,31,62] [] 0 0 (by decide)),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2063,(zp true [35,37,41] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [9,27,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨Z559,(zp true [35,37] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1444,(zp true [14,31,41] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk43.2.1.2.1.1,(zp false [17,33] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3279,(zp false [18,27,54] [] 0 0 (by decide)),Z3279,Z3279⟩⟩,⟨⟨Z941,(zp true [7,19,22] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1617,(zp true [21,22,26] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3620,(zp false [27,33,63] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z174,(zp true [11,21] [32] 0 1 (by decide)),Z174,Z174⟩,⟨(R u24 Z1151 24),(zp true [11,14,41] [] 0 0 (by decide)),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1943,(zp true [26,31,41] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2822,(zp false [6,18,29] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z357,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),Z357,Z357⟩,⟨(R u26 Z1317 26),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2094,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z2094,Z2094⟩,⟨(R u124 (R u116 Z3093 116) 124),(zp false [17,18,57] [] 0 0 (by decide)),(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨(R Z616 u80 80),(zp true [37,62] [16] 1 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1501 93),(zp true [14,37,62] [] 0 0 (by decide)),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk109.2.1.1.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3353,(zp false [18,53,54] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z991,(zp true [7,21,38] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u24 Z1643 24),(zp true [21,31,35] [] 0 0 (by decide)),(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨(R u116 bk113.2.1.2.2.1 116),(zp false [3,30,33] [] 0 0 (by decide)),(R u116 bk113.2.1.2.2.1 116),(R u116 bk113.2.1.2.2.1 116)⟩,⟨Z3712,(zp false [29,33,63] [] 0 0 (by decide)),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 55 0 (by decide)),(zp false [33,54,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R Z1063 u29 29),(zp true [7,26,55] [] 0 0 (by decide)),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1756,(zp true [21,37,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2681,(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),Z2681,Z2681⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [14,19] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1194,(zp true [11,21,38] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2017,(zp true [31,35,38] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u24 Z2856 24),(zp false [6,53,57] [] 0 0 (by decide)),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [26,31] [32] 0 1 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1385,(zp true [14,21,31] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2202,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z2202,Z2202⟩,⟨Z3180,(zp false [17,27,33] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1578,(zp true [19,21,55] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [29,53] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3495,(zp false [24,27,39] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 62 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u24 Z1099 24),(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨bk107.1.1.2.2.2.1,(zp true [22,26,31] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2748,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z2748,Z2748⟩⟩,⟨⟨Z322,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z322,Z322⟩,⟨(R u24 Z1212 24),(zp true [11,26,41] [] 0 0 (by decide)),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2050,(zp true [31,38,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨bk113.2.2.2.2.1.2,(zp false [9,20,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [31,38] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1413,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1413,Z1413⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,39] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3260,(zp false [17,39,57] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,14,21] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1605,(zp true [19,35,41] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.1.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3548,(zp false [27,29,30] [] 0 0 (by decide)),Z3548,Z3548⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [7,38] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1115,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1115,Z1115⟩,⟨Z1881,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1881,Z1881⟩,⟨(R Z2785 u126 126),(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z345,(zp true [21,22] [16] 1 0 (by decide)),Z345,Z345⟩,⟨(R u93 Z1292 93),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,(zp true [35,38,55] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨bk107.2.2.2.2.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z582 16),(zp true [35,55] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u124 Z1448 124),(zp true [14,31,62] [] 0 0 (by decide)),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [17,53] [46] 0 1 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨(R u124 Z3297 124),(zp false [18,29,39] [] 0 0 (by decide)),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z958,(zp true [7,19,37] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u24 Z1627 24),(zp true [21,22,41] [] 0 0 (by decide)),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u116 bk113.1.2.2.1.2.1 116),(zp false [3,24,27] [] 0 0 (by decide)),(R u116 bk113.1.2.2.1.2.1 116),(R u116 bk113.1.2.2.1.2.1 116)⟩,⟨Z3653,(zp false [27,39,63] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z178,(zp true [11,26] [32] 0 1 (by decide)),Z178,Z178⟩,⟨(R u24 Z1155 24),(zp true [11,14,62] [] 0 0 (by decide)),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1962,(zp true [26,31,62] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2830,(zp false [6,18,57] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u24 Z363 24),(zp true [22,26] [16] 1 0 (by decide)),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u26 Z1321 26),(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2099 u112 112),(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 Z3097 124),(zp false [17,20,29] [] 0 0 (by decide)),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 (R Z1513 u77 77) 93),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨bk109.1.2.2.1.1,(zp false [24,27] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3375,(zp false [18,57,63] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨Z997,(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),Z997,Z997⟩,⟨Z1655,(R (zp true [21,31,47] [] 0 0 (by decide)) u112 112),Z1655,Z1655⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,33,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3719,(zp false [29,53,54] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 47 1 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1017,(zp true [7,22,41] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨(R Z1674 u80 80),(zp true [21,35,38] [] 0 0 (by decide)),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u124 (R u116 Z2662 116) 124),(zp false [3,53,63] [] 0 0 (by decide)),(R u124 (R u116 Z2662 116) 124),(R u124 (R u116 Z2662 116) 124)⟩⟩,⟨⟨Z186,(zp true [11,38] [16] 1 0 (by decide)),Z186,Z186⟩,⟨Z1167,(zp true [11,19,37] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1981,(zp true [26,37,55] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2836,(zp false [6,27,53] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u16 Z368 16),(zp true [22,37] [32] 0 1 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u26 Z1326 26),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [38,41,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,20,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z724,(zp true [41,62] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1519,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1519,Z1519⟩,⟨bk45.2.2.1.1.2.2,(zp false [27,29] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3432,(zp false [20,27,30] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 1 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1071,(zp true [7,31,38] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1775,(zp true [21,38,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z263,(zp true [14,26] [16] 1 0 (by decide)),Z263,Z263⟩,⟨(R Z1199 u88 88),(zp true [11,21,62] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2029,(zp true [31,35,62] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2869,(zp false [9,17,27] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R Z455 u77 77),(zp true [26,41] [16] 1 0 (by decide)),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1391,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z1391,Z1391⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,29] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3211,(zp false [17,29,33] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z795 16),(zp true [7,11,26] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1589,(zp true [19,22,55] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨Z2456,(zp false [30,54] [46] 0 1 (by decide)),Z2456,Z2456⟩,⟨Z3506,(zp false [24,29,53] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,(zp true [7,14] [16] 1 0 (by decide)),Z88,Z88⟩,⟨Z1104,(zp true [7,37,55] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1850,(zp true [22,31,37] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2757,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),Z2757,Z2757⟩⟩,⟨⟨Z331,(zp true [14,62] [16] 1 0 (by decide)),Z331,Z331⟩,⟨(R u24 Z1217 24),(zp true [11,31,35] [] 0 0 (by decide)),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2055,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),Z2055,Z2055⟩,⟨(R u124 Z2975 124),(zp false [9,24,30] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1419,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1419,Z1419⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3266,(zp false [18,20,29] [] 0 0 (by decide)),Z3266,Z3266⟩⟩,⟨⟨Z922,(zp true [7,14,37] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R u93 Z1610 93),(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,17,24] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3574,(zp false [27,29,57] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z159,(R (zp true [7,61] [16] 1 0 (by decide)) u126 126),Z159,Z159⟩,⟨(R (R Z1144 u70 70) u88 88),(zp true [11,14,19] [] 0 0 (by decide)),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2797,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z350,(zp true [21,37] [32] 0 1 (by decide)),Z350,Z350⟩,⟨(R u26 Z1310 26),(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2079,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z2079,Z2079⟩,⟨(R u124 (R u116 Z3083 116) 124),(zp false [9,53,57] [] 0 0 (by decide)),(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩⟩,⟨⟨Z605,(zp true [37,38] [32] 0 1 (by decide)),Z605,Z605⟩,⟨(R u124 Z1459 124),(zp true [14,35,55] [] 0 0 (by decide)),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨bk45.2.1.1.1.1,(zp false [18,27] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3320,(zp false [18,30,53] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z983,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Z983,Z983⟩,⟨(R u16 Z1635 16),(zp true [21,26,35] [] 0 0 (by decide)),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,27,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3675,(zp false [29,30,53] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 10 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u116 Z1025 116),(zp true [7,22,62] [] 0 0 (by decide)),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u124 (R u116 Z2668 116) 124),(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),(R u124 (R u116 Z2668 116) 124),(R u124 (R u116 Z2668 116) 124)⟩⟩,⟨⟨Z190,(zp true [11,55] [16] 1 0 (by decide)),Z190,Z190⟩,⟨Z1187,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z1187,Z1187⟩,⟨(R Z1991 u70 70),(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2840,(zp false [6,29,39] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u24 Z372 24),(zp true [22,55] [16] 1 0 (by decide)),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1360,(zp true [14,19,41] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2175,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z2175,Z2175⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [17,24,33] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z767,(R (R (zp true [47,61] [32] 0 1 (by decide)) u112 112) u126 126),Z767,Z767⟩,⟨(R u26 Z1537 26),(zp true [19,21,26] [] 0 0 (by decide)),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨bk109.2.1.2.2.1,(zp false [27,53] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3439,(zp false [20,29,53] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 61 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u93 Z1082 93),(R (zp true [7,31,61] [] 0 0 (by decide)) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1781,(zp true [21,41,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z272 u14 14),(zp true [14,35] [32] 0 1 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u24 Z1205 24),(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2041,(zp true [31,37,55] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u116 Z2878 116),(zp false [9,17,53] [] 0 0 (by decide)),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1398,(zp true [14,22,26] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3236,(zp false [17,29,63] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,11,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1594 u29 29),(zp true [19,31,37] [] 0 0 (by decide)),(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u49 Z2505 49),(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3524,(zp false [24,30,57] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [7,22] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u24 Z1108 24),(zp true [7,38,55] [] 0 0 (by decide)),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u116 Z1866 116),(zp true [22,31,55] [] 0 0 (by decide)),(R u116 Z1866 116),(R u116 Z1866 116)⟩,⟨Z2772,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z2772,Z2772⟩⟩,⟨⟨Z335,(zp true [19,31] [16] 1 0 (by decide)),Z335,Z335⟩,⟨(R u24 Z1221 24),(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2060,(zp true [31,55,62] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u26 Z1427 26),(zp true [14,31,35] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2242,(zp false [17,27] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨Z3273,(zp false [18,27,30] [] 0 0 (by decide)),Z3273,Z3273⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u93 Z1614 93),(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2521 113),(zp false [3,17,57] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,(zp false [27,30,57] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z164,(zp true [11,14] [16] 1 0 (by decide)),Z164,Z164⟩,⟨Z1148,(zp true [11,14,31] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2816,(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),Z2816,Z2816⟩⟩,⟨⟨Z354,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),Z354,Z354⟩,⟨(R u26 Z1314 26),(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2087,(zp true [37,38,55] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨(R u124 Z3090 124),(zp false [17,18,27] [] 0 0 (by decide)),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1496 93),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk109.1.2.2.2.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3339,(zp false [18,33,57] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z988,(zp true [7,21,31] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R u24 Z1640 24),(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),(R u24 Z1640 24),(R u24 Z1640 24)⟩,⟨Z2575,(zp false [3,29,39] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3707,(zp false [29,33,53] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 53 5 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u116 Z1035 116),(zp true [7,26,38] [] 0 0 (by decide)),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1731,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),Z1731,Z1731⟩,⟨(R u116 Z2673 116),(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z194,(zp true [11,62] [16] 1 0 (by decide)),Z194,Z194⟩,⟨Z1191,(zp true [11,21,31] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨(R Z1995 u70 70),(zp true [26,55,62] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u24 Z2850 24),(zp false [6,39,53] [] 0 0 (by decide)),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [22,62] [16] 1 0 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1381,(zp true [14,19,62] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2197,(zp true [41,55,62] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z3174,(zp false [17,24,63] [] 0 0 (by decide)),Z3174,Z3174⟩⟩,⟨⟨(R Z776 u77 77),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u78 Z1559 78),(zp true [19,21,38] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [29,30] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3488,(zp false [20,53,63] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 6 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u24 Z1096 24),(zp true [7,35,41] [] 0 0 (by decide)),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z309,(zp true [14,41] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R u24 Z1209 24),(zp true [11,26,31] [] 0 0 (by decide)),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2047,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z2047,Z2047⟩,⟨bk49.2.2.2.1.1,(zp false [9,18,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z503 78),(zp true [31,35] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1410,(zp true [14,22,41] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3252,(zp false [17,30,63] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u93 Z1602 93),(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3545,(zp false [24,53,57] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [7,31] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1112,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z1112,Z1112⟩,⟨(R u116 Z1877 116),(zp true [22,37,41] [] 0 0 (by decide)),(R u116 Z1877 116),(R u116 Z1877 116)⟩,⟨(R Z2782 u126 126),(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z342,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),Z342,Z342⟩,⟨(R u24 Z1226 24),(zp true [11,35,37] [] 0 0 (by decide)),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2064,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z2064,Z2064⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [9,27,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨Z565,(zp true [35,38] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1445,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z1445,Z1445⟩,⟨bk43.2.1.2.2.2.1,(zp false [17,39] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3280,(zp false [18,27,63] [] 0 0 (by decide)),Z3280,Z3280⟩⟩,⟨⟨Z945,(zp true [7,19,26] [] 0 0 (by decide)),Z945,Z945⟩,⟨Z1618,(zp true [21,22,31] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3635,(zp false [27,39,53] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z175,(zp true [11,22] [16] 1 0 (by decide)),Z175,Z175⟩,⟨(R u24 Z1152 24),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1955,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1955,Z1955⟩,⟨Z2823,(zp false [6,18,39] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R u24 Z359 24),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1318 26),(zp true [11,41,55] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2096 u112 112),(zp true [37,41,62] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u124 Z3094 124),(zp false [17,18,63] [] 0 0 (by decide)),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z617 u80 80),(zp true [37,62] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1503 93),(zp true [14,38,55] [] 0 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk109.2.1.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3357,(zp false [18,53,57] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z992,(zp true [7,21,41] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u16 Z1644 16),(zp true [21,31,37] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u116 bk113.2.1.2.1.2.1 116),(zp false [3,30,39] [] 0 0 (by decide)),(R u116 bk113.2.1.2.1.2.1 116),(R u116 bk113.2.1.2.1.2.1 116)⟩,⟨Z3713,(zp false [29,39,53] [] 0 0 (by decide)),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 9 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R Z1064 u29 29),(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1768,(zp true [21,38,41] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,21] [16] 1 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1195 u88 88),(zp true [11,21,41] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2018,(zp true [31,35,41] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u24 Z2860 24),(zp false [6,53,63] [] 0 0 (by decide)),(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [26,35] [16] 1 0 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1387,(zp true [14,21,35] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2203,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u112 112) u126 126),Z2203,Z2203⟩,⟨Z3181,(zp false [17,27,39] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z785 16),(zp true [7,11,14] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1579,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1579,Z1579⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [29,54] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3498,(zp false [24,27,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 62 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1100,(zp true [7,35,62] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨bk107.1.2.1.1.1,(zp true [22,26,37] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2749,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),Z2749,Z2749⟩⟩,⟨⟨Z323,(zp true [14,55] [16] 1 0 (by decide)),Z323,Z323⟩,⟨(R u24 Z1213 24),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2051,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z2051,Z2051⟩,⟨bk113.2.2.2.2.2.2,(zp false [9,20,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [31,38] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u26 Z1414 26),(zp true [14,22,62] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk107.1.2.2.1.1,(zp false [6,54] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3261,(zp false [17,39,63] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨Z883,(zp true [7,14,22] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1606,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z1606,Z1606⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,9,17] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3550,(zp false [27,29,33] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [7,41] [16] 1 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1126,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z1126,Z1126⟩,⟨(R u116 Z1882 116),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨(R Z2786 u126 126),(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z346,(zp true [21,22] [32] 0 1 (by decide)),Z346,Z346⟩,⟨(R u93 Z1293 93),(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2068,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z2068,Z2068⟩,⟨bk107.2.2.2.2.2.1,(zp false [9,29,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z589,(R (zp true [35,61] [16] 1 0 (by decide)) u126 126),Z589,Z589⟩,⟨(R u124 Z1449 124),(zp true [14,35,37] [] 0 0 (by decide)),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨bk107.2.1.2.1.1,(zp false [17,57] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3299,(zp false [18,29,53] [] 0 0 (by decide)),Z3299,Z3299⟩⟩,⟨⟨Z959,(zp true [7,19,38] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u24 Z1630 24),(R (zp true [21,22,47] [] 0 0 (by decide)) u112 112),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u116 bk113.1.2.1.2.2.2 116),(zp false [3,24,39] [] 0 0 (by decide)),(R u116 bk113.1.2.1.2.2.2 116),(R u116 bk113.1.2.1.2.2.2 116)⟩,⟨Z3654,(zp false [27,53,57] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z179,(zp true [11,31] [16] 1 0 (by decide)),Z179,Z179⟩,⟨(R u24 Z1156 24),(zp true [11,19,21] [] 0 0 (by decide)),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1964,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Z1964,Z1964⟩,⟨Z2831,(zp false [6,18,63] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z364 16),(zp true [22,26] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1322 26),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2100 u112 112),(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u124 (R u116 Z3098 116) 124),(zp false [17,20,30] [] 0 0 (by decide)),(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(zp true [38,62] [32] 0 1 (by decide)),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 (R Z1515 u77 77) 93),(zp true [14,41,62] [] 0 0 (by decide)),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(zp false [24,39] [46] 0 1 (by decide)),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3378,(zp false [20,24,27] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R u24 Z1000 24),(zp true [7,21,62] [] 0 0 (by decide)),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1658,(zp true [21,31,55] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3721,(zp false [29,53,57] [] 0 0 (by decide)),Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
