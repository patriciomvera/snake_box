import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s25722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539287) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 954849988058529820) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216705583) (lf 1117005965339246656) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266164902) (lf 855781796473192498) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 4899151881) (lf 927848735823216664) (lf 4899151881) (lf 4899151881)) (node (lf 59926672416805) (lf 756691603112132638) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 6272523563778688778248) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040730801) (lf 8707718980185845383210) (lf 16040730801) (lf 16040730801))) (node (node (lf 1225023080049508360) (lf 107214061174830) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 105015105872015) (lf 1144006672785080360) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762089264516544363790356) (lf 7010402336126691033100) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846250171)) (node (node (lf 12550627475) (lf 83567984214040) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 1116988373153087534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778271) (lf 8781587004781436207116) (lf 778271) (lf 778271)) (lf 3162407))) (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 94563100622876) (lf 11879653543) (lf 11879653543)) (node (lf 860289795624386718) (lf 1144030862041055308) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7449976939) (lf 1044949473497514064) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403045515) (lf 13086752796) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511141) (lf 6863008537417445982238) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 765699906710355976) (lf 5302231115) (lf 5302231115)) (node (lf 9224480056519836713138) (lf 8707746011679214305340) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981044251920580612) (lf 900827140340645946) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362477613) (lf 819749695282135084) (lf 4362477613) (lf 4362477613)) (node (lf 1777815) (lf 1044923083876270092) (lf 1777815) (lf 1777815)) (lf 140204243271870)) (node (node (lf 86441664369572064459407374) (lf 774702703086764056) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064422427) (lf 7822257256844736544822) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990885) (lf 6936768483318561112078) (lf 1990885) (lf 1990885)) (lf 3227955))) (node (node (node (lf 2483200005) (lf 3342709) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 927841584031383580) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 846753701330124812) (lf 1613893) (lf 1613893)) (node (lf 13429720636300764741676) (lf 8560081973902582349860) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11543879818) (lf 878304192522305566) (lf 11543879818) (lf 11543879818)) (node (lf 61026184060971) (lf 1116979577060065310) (lf 61026184060971) (lf 61026184060971)) (node (lf 100948774286038799349235726) (lf 6494001586253917896712) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2023543)) (node (node (lf 12282175639) (lf 139648916504640) (lf 12282175639) (lf 12282175639)) (node (lf 12550824083) (lf 1116987273641459756) (lf 12550824083) (lf 12550824083)) (node (lf 14564368585) (lf 6936741460621285212172) (lf 14564368585) (lf 14564368585)) (lf 3408145)) (node (node (lf 1368227) (lf 837753097870065688) (lf 1368227) (lf 1368227)) (node (lf 9224227824150620029082) (lf 9150539923744552026166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 792723705108496420) (lf 7047258181) (lf 7047258181)) (lf 3408193))) (node (node (node (lf 2617368583) (lf 13086752803) (lf 2617368583) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 139646432968732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893181639) (lf 950352991003951142) (lf 13893181639) (lf 13893181639)) (node (lf 16040943791) (lf 8560136018197622521894) (lf 16040943791) (lf 16040943791))) (node (node (lf 783713206178758790) (lf 878297596391964716) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524510375) (lf 6862963506918730334248) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436448841) (lf 7231979435594699227144) (lf 5436448841) (lf 5436448841)) (lf 8121131113)) (node (node (lf 88520954912905) (lf 954876383787122766) (lf 88520954912905) (lf 88520954912905)) (node (lf 2007189) (lf 9372062976718496792620) (lf 2007189) (lf 2007189)) (node (lf 1007691) (lf 8560090967907697573900) (lf 1007691) (lf 1007691)) (lf 3440925)) (node (node (lf 1368103) (lf 1116976278525280280) (lf 1368103) (lf 1368103)) (node (lf 1548461) (lf 7822347331036307374138) (lf 1548461) (lf 1548461)) (node (lf 16443547813) (lf 846770199171924010) (lf 16443547813) (lf 16443547813)) (lf 3440973)))) (node (node (node (node (lf 90119) (lf 3539291) (lf 90119) (lf 90119)) (node (lf 22542605918217) (lf 783718697226534940) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216672799) (lf 1144050653250650176) (lf 69823216672799) (lf 69823216672799)) (node (lf 13282196222757368004680) (lf 855787294031331388) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 900803497552822404) (lf 1144021517937393688) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538124849165) (lf 7379472335485979164702) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595131529) (lf 7231754255613330292744) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638077617) (lf 7674692308155511570480) (lf 15638077617) (lf 15638077617))) (node (node (lf 1225023082331209736) (lf 900827140072210486) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 7010555477762724118670) (lf 1116985074618302504) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 972894631594852500) (lf 7231790286609372577804) (lf 972894631594852500) (lf 972894631594852500)) (lf 16779215084)) (node (node (lf 33537050976269) (lf 1143997876691763224) (lf 33537050976269) (lf 33537050976269)) (node (lf 12282306713) (lf 9371846805035894243374) (lf 12282306713) (lf 12282306713)) (node (lf 1769632) (lf 738678309348737038) (lf 1769632) (lf 1769632)) (lf 3326247))) (node (node (node (lf 1335435) (lf 3260781) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 1144008871808172060) (lf 15637749927) (lf 15637749927)) (node (lf 1144019320927797406) (lf 9372062995410194464846) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7181262891) (lf 6494001601647080685604) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 13086851100) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884133) (lf 9371765731446508404766) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053955576127045770) (lf 855771899257929736) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1675403390463279188) (lf 8781713131959281877052) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 117108257235077) (lf 1116999922454822970) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702697) (lf 9371765739143089799212) (lf 11879702697) (lf 11879702697)) (node (lf 2023623) (lf 6936714439023520940044) (lf 2023623) (lf 2023623)) (lf 3187075)) (node (node (lf 720663361889681550) (lf 7822194189957278826520) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 94905178124558541550600218) (lf 100060658925622) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 8707709957593427836942) (lf 1990887) (lf 1990887)) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 102258876825628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734412128261) (lf 950352989393338382) (lf 46734412128261) (lf 46734412128261)) (node (lf 1941733) (lf 7231970443788607258660) (lf 1941733) (lf 1941733))) (node (node (lf 5301723147) (lf 107212987531294) (lf 5301723147) (lf 5301723147)) (node (lf 34637904994319) (lf 9371846796239801221150) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 6494019600652427411464) (lf 131405666967695) (lf 131405666967695)) (lf 8523800631)) (node (node (lf 12282224791) (lf 954873085252239432) (lf 12282224791) (lf 12282224791)) (node (lf 8929061901273685835922) (lf 7822320301741961707564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2040025) (lf 8560054939110678544396) (lf 2040025) (lf 2040025)) (lf 3522833)) (node (node (lf 24741763391493) (lf 9150422813661565763608) (lf 24741763391493) (lf 24741763391493)) (node (lf 1548349) (lf 927843783054721082) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 936838893184614436) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 734173610880778264) (lf 10134560903) (lf 10134560903)) (node (lf 26941055131685) (lf 1117002666804314140) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 950363986388828202) (lf 1646665) (lf 1646665)) (node (lf 17114718415) (lf 7010555475006696325162) (lf 17114718415) (lf 17114718415))) (node (node (lf 927837191354310790) (lf 94568939257900) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015240155303) (lf 7600833269868454576168) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712329) (lf 8560172030501967134728) (lf 1712329) (lf 1712329)) (lf 1121531563521933528)) (node (node (lf 14563942553) (lf 1117009266760155220) (lf 14563942553) (lf 14563942553)) (node (lf 1499191) (lf 7600878309163263246382) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 8560136003903971360780) (lf 1728715) (lf 1728715)) (lf 3359007)) (node (node (lf 88859811084653856798556166) (lf 9371873814539030609944) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356244511) (lf 9371900854828492554298) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047274535) (lf 1062942981286101034) (lf 7047274535) (lf 7047274535)) (lf 3408207)))) (node (node (node (node (lf 548883) (lf 3195235) (lf 548883) (lf 548883)) (node (lf 57727112241161) (lf 927833887449874460) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551866551) (lf 9150512912042392404040) (lf 140200551866551) (lf 140200551866551)) (node (lf 16712016103) (lf 1062952876890751036) (lf 16712016103) (lf 16712016103))) (node (node (lf 900812294652502148) (lf 94568939094044) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318390292645) (lf 9150359766565317345310) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906121) (lf 9002641686692668473352) (lf 128107668906121) (lf 128107668906121)) (node (lf 130857723101360) (lf 7231979457584931782704) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 3422773267) (lf 954870335600754742) (lf 3422773267) (lf 3422773267)) (node (lf 8781505959783715618958) (lf 6715398563727063498796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 680007) (lf 747685508469276684) (lf 680007) (lf 680007)) (lf 16376496316)) (node (node (lf 10478164998020038606860) (lf 9150296712871999160344) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2039977) (lf 7822347324439237607470) (lf 2039977) (lf 2039977)) (node (lf 876645) (lf 846764700405825550) (lf 876645) (lf 876645)) (lf 3260715))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289445) (lf 900815587817930780) (lf 128104984289445) (lf 128104984289445)) (node (lf 4362575921) (lf 950352988990685192) (lf 4362575921) (lf 4362575921)) (node (lf 16040943819) (lf 6936741473815424745508) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020136461) (lf 136350381572124) (lf 3020136461) (lf 3020136461)) (node (lf 8707709976289488486564) (lf 7600896314765679738910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 1062937482117349384) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007283) (lf 8560226103384309628990) (lf 2007283) (lf 2007283))) (node (node (lf 1237015) (lf 10939367488) (lf 1237015) (lf 1237015)) (node (lf 32439284424723) (lf 7600896322462261133356) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777753) (lf 8560027917512914272268) (lf 1777753) (lf 1777753)) (lf 3285391)) (node (node (lf 855771350710796430) (lf 6862972505321892069400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399583387) (lf 900819986133090358) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925315) (lf 747685509006147604) (lf 1925315) (lf 1925315)) (lf 3391803))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 96218878664843) (lf 954865381221548060) (lf 96218878664843) (lf 96218878664843)) (node (lf 1026937276696404162) (lf 116010289201200) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1957999) (lf 8781496945983028166692) (lf 1957999) (lf 1957999))) (node (node (lf 5301854223) (lf 1116979577060089886) (lf 5301854223) (lf 5301854223)) (node (lf 25841409253391) (lf 7822347315643144585246) (lf 25841409253391) (lf 25841409253391)) (node (lf 936862535504150670) (lf 7231916385199915925512) (lf 936862535504150670) (lf 936862535504150670)) (lf 16712130743)) (node (node (lf 1261021641035644936) (lf 1144024269602144328) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 2007219) (lf 954857684640301100) (lf 2007219) (lf 2007219)) (node (lf 16711884953) (lf 6936768482219049484300) (lf 16711884953) (lf 16711884953)) (lf 3375385)) (node (node (lf 88255274378863047984037892) (lf 927825091357048856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221912093) (lf 900822185156345914) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906709733) (lf 765703206855852070) (lf 15906709733) (lf 15906709733)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 878297595049787416) (lf 13355835527) (lf 13355835527)) (node (lf 33538124898341) (lf 136347495530524) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259970569) (lf 1062965521945559082) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485231) (lf 8707655929791062081578) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288457225) (lf 900827139401121836) (lf 3288457225) (lf 3288457225)) (node (lf 131404458762415) (lf 783718698434543656) (lf 131404458762415) (lf 131404458762415)) (node (lf 1745107) (lf 8781587002582412951560) (lf 1745107) (lf 1745107)) (lf 2089211)) (node (node (lf 2080612379) (lf 1144050657881211000) (lf 2080612379) (lf 2080612379)) (node (lf 11437512784544503480342) (lf 837765192497971246) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1663131) (lf 7231979437793722482700) (lf 1663131) (lf 1663131)) (lf 3490079)) (node (node (lf 100616656707719) (lf 774706000279355420) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823350956087) (lf 954873077803057216) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040927463) (lf 855780696961564720) (lf 16040927463) (lf 16040927463)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 783720896249823260) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015642808479) (lf 954876376337989708) (lf 105015642808479) (lf 105015642808479)) (node (lf 15638241481) (lf 1062953976402378814) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722763) (lf 107214597963804) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 783713200876404766) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 7674485120582419595272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852679219) (lf 8707718984583891894322) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 1144014369366499382) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 7600842279266732589100) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038938879508502) (lf 846764700271607820) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 115457101795695841518534718)) (node (node (lf 10551960965571011592206) (lf 7822176175558769311768) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1531963) (lf 9371900848231422787630) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 6493992582353198022670) (lf 942187) (lf 942187)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 11879653513) (lf 837769590141796380) (lf 11879653513) (lf 11879653513)) (node (lf 581699) (lf 87970326142988) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 8781415881189735350308) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017453136196747268) (lf 878294296917508126) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709976289488437388) (lf 900806791725056030) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 6493992579054663139336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16712114389)) (node (node (lf 3691241495) (lf 116559171977280) (lf 3691241495) (lf 3691241495)) (node (lf 11289920815357025861650) (lf 900814488306450476) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901705) (lf 6936723446222775697420) (lf 8120901705) (lf 8120901705)) (lf 3350935)) (node (node (lf 319523) (lf 9371729699350954491928) (lf 319523) (lf 319523)) (node (lf 102816351084699) (lf 1116992771199696950) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 1044923084413141012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244349))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 102816082649227) (lf 5100797980) (lf 102816082649227) (lf 102816082649227)) (node (lf 1026937276495052932) (lf 127557510103144) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503584176538450182190) (lf 8707908128071660404772) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 96217938911371) (lf 878296496611885096) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637770711055) (lf 9371900839435329765406) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 7231970428395444469768) (lf 1712209) (lf 1712209)) (lf 17114783927)) (node (node (lf 1261056275853246472) (lf 136350381572172) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1548437) (lf 9150512896649229615148) (lf 1548437) (lf 1548437)) (node (lf 761883) (lf 8560081960708442816524) (lf 761883) (lf 761883)) (lf 3490073)) (node (node (lf 11342749829) (lf 7822320290746845429784) (lf 11342749829) (lf 11342749829)) (node (lf 1423172670715166748) (lf 927843783054819386) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 16443613413) (lf 1044926383753330726) (lf 16443613413) (lf 16443613413)) (lf 3457353))) (node (node (node (lf 1677795335) (lf 83567380529176) (lf 1677795335) (lf 1677795335)) (node (lf 59927477723179) (lf 1117009263874179100) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485877768) (lf 1062965523153518652) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960209) (lf 7674692304856976687146) (lf 16040960209) (lf 16040960209))) (node (node (lf 5435924489) (lf 878301994572759086) (lf 5435924489) (lf 5435924489)) (node (lf 131403384971431) (lf 900812289283194920) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 6051171644292049518604) (lf 1744981) (lf 1744981)) (lf 17114816755)) (node (node (lf 3959676955) (lf 819738698689249304) (lf 3959676955) (lf 3959676955)) (node (lf 12282290327) (lf 900815587818078254) (lf 12282290327) (lf 12282290327)) (node (lf 6241820701) (lf 8560172032700990390284) (lf 6241820701) (lf 6241820701)) (lf 3227941)) (node (node (lf 127005338427527) (lf 86865713807388) (lf 127005338427527) (lf 127005338427527)) (node (lf 34638576148527) (lf 116553870311488) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040911047) (lf 1062946279820984368) (lf 16040911047) (lf 16040911047)) (lf 3539285))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 1116979577059786780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705567) (lf 1144027563506122816) (lf 69823216705567) (lf 69823216705567)) (node (lf 1908841) (lf 936846589766008882) (lf 1908841) (lf 1908841))) (node (node (lf 4899282953) (lf 954870333587488792) (lf 4899282953) (lf 4899282953)) (node (lf 33538393350157) (lf 6420241643651337650206) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035269) (lf 6493884492663606050824) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709713) (lf 7674728333653995716650) (lf 15906709713) (lf 15906709713))) (node (node (lf 10035389090457404407816) (lf 954858789453594670) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 131404458746023) (lf 7822320299542938452008) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632852) (lf 7674485122781442850828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846332141)) (node (node (lf 12550627467) (lf 927825091356753944) (lf 12550627467) (lf 12550627467)) (node (lf 1499305) (lf 1144009971319963694) (lf 1499305) (lf 1499305)) (node (lf 14564335777) (lf 8707908114877520871436) (lf 14564335777) (lf 14564335777)) (lf 3211559))) (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 927836086473162780) (lf 97318121824393) (lf 97318121824393)) (node (lf 1144019321196298414) (lf 1144050653250650188) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 7315742763) (lf 1062977066146562152) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 109962102112284) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 819741997895434270) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996939) (lf 792721504474628104) (lf 5167996939) (lf 5167996939)) (node (lf 2007157) (lf 8560226102284798001212) (lf 2007157) (lf 2007157))) (node (node (lf 10182981046450943836164) (lf 107214866579514) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362477609) (lf 7600878308063751618604) (lf 4362477609) (lf 4362477609)) (node (lf 1728711) (lf 1062937482385784844) (lf 1728711) (lf 1728711)) (lf 1148555360443678910)) (node (node (lf 88521357615247) (lf 7379472332187444281368) (lf 88521357615247) (lf 88521357615247)) (node (lf 67624059232299) (lf 9150422830154240180278) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876163) (lf 7010555459613533536270) (lf 1876163) (lf 1876163)) (lf 3277107))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 954863182198259740) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734412161093) (lf 950362884863918092) (lf 46734412161093) (lf 46734412161093)) (node (lf 1639370194458083372) (lf 8707655926492527198244) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 94567463469188) (lf 89620801388574) (lf 94567463469188) (lf 94567463469188)) (node (lf 34637904994343) (lf 1144001175226941470) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465358) (lf 6936723444023752441864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523817079)) (node (node (lf 10671546515) (lf 139651063988288) (lf 10671546515) (lf 10671546515)) (node (lf 16308986035) (lf 1144008871808335916) (lf 16308986035) (lf 16308986035)) (node (lf 16711885013) (lf 7010528436916257636364) (lf 16711885013) (lf 16711885013)) (lf 3440913)) (node (node (lf 1400995) (lf 7379535382582227583000) (lf 1400995) (lf 1400995)) (node (lf 9224227824150619963546) (lf 9371900852629469298742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 801730904363253796) (lf 7047258149) (lf 7047258149)) (lf 3440961))) (node (node (node (lf 2617434119) (lf 136352529055779) (lf 2617434119) (lf 2617434119)) (node (lf 8633913990596238000266) (lf 109956263641116) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503794375) (lf 950356289807319082) (lf 15503794375) (lf 15503794375)) (node (lf 17114718439) (lf 8707709970787567370278) (lf 17114718439) (lf 17114718439))) (node (node (lf 927828394254614662) (lf 837764099630121004) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015240155307) (lf 774711499179786280) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448521) (lf 7674701293364533772296) (lf 14027448521) (lf 14027448521)) (lf 13872496543863466164312)) (node (node (lf 10805780629) (lf 1117005965339246659) (lf 10805780629) (lf 10805780629)) (node (lf 16443220133) (lf 6863008546213539004462) (lf 16443220133) (lf 16443220133)) (node (lf 614427) (lf 7010609501709550452748) (lf 614427) (lf 614427)) (lf 3473693)) (node (node (lf 30239724216359) (lf 1143997876692156440) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 9150512904345811009594) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 855777398426681386) (lf 15369543845) (lf 15369543845)) (lf 3457357)))) (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 57727112241189) (lf 92363272028188) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216607263) (lf 954873077803089992) (lf 69823216607263) (lf 69823216607263)) (node (lf 13282196222757368004648) (lf 882808891795603516) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 900812293645844612) (lf 89620801110044) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477723173) (lf 774706002426953758) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668971721) (lf 7674476113383164837896) (lf 128107668971721) (lf 128107668971721)) (node (lf 130857723298000) (lf 8560136023695180660784) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1204243) (lf 107214598144054) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 1144006672785178664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098997070630109332) (lf 7674512144379207122956) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16779215036)) (node (node (lf 10478020865789331144716) (lf 6346391613663047041048) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16711606441) (lf 954858784151928878) (lf 16711606441) (lf 16711606441)) (node (lf 1704096) (lf 765699907113009166) (lf 1704096) (lf 1704096)) (lf 3162411))) (node (node (node (lf 1597579) (lf 3342701) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 819750793317302300) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356260913) (lf 9372062998708729348180) (lf 35738356260913) (lf 35738356260913)) (node (lf 16040960235) (lf 6936723459416915230756) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 113262784528412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 837756396404949022) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 882793497022201864) (lf 42336231399437) (lf 42336231399437)) (node (lf 1675405039932047444) (lf 9003074060844199149628) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 14295441557) (lf 1144021520219095098) (lf 14295441557) (lf 14295441557)) (node (lf 11879686313) (lf 837764092986343468) (lf 11879686313) (lf 11879686313)) (node (lf 1630359) (lf 7010501415318493364236) (lf 1630359) (lf 1630359)) (lf 3219847)) (node (node (lf 855771900802187414) (lf 9150359763266782461976) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 94905178124557991190806554) (lf 927841584031465526) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892547) (lf 7231979438893234110478) (lf 1892547) (lf 1892547)) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 900822184887795740) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681079912863791333380) (lf 950352989795991572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676909) (lf 7674692301558441803812) (lf 15906676909) (lf 15906676909))) (node (node (lf 2080497671) (lf 927848736225869854) (lf 2080497671) (lf 2080497671)) (node (lf 61027123601455) (lf 954849988058906654) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405532717199) (lf 6936741458422261956616) (lf 131405532717199) (lf 131405532717199)) (lf 16712130803)) (node (node (lf 12282159239) (lf 1117002666804314147) (lf 12282159239) (lf 12282159239)) (node (lf 1548467) (lf 9150485875051465343020) (lf 1548467) (lf 1548467)) (node (lf 1777817) (lf 8707628891700623392780) (lf 1777817) (lf 1777817)) (lf 3178773)) (node (node (lf 55528357437477) (lf 9371783742546483036184) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222026797) (lf 954865381221597242) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 1044925284241702948) (lf 7852564549) (lf 7852564549)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 878288798956634136) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350187) (lf 1144024264971190300) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729259987013) (lf 950367284923760682) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718383) (lf 7231916403891613597738) (lf 17114718383) (lf 17114718383))) (node (node (lf 1006739465) (lf 94562496806956) (lf 1006739465) (lf 1006739465)) (node (lf 97318524477583) (lf 7822194198753371848744) (lf 97318524477583) (lf 97318524477583)) (node (lf 696403) (lf 8781532959386884407304) (lf 696403) (lf 696403)) (lf 2056315)) (node (node (lf 14563877001) (lf 1117009268907638868) (lf 14563877001) (lf 14563877001)) (node (lf 34638307680295) (lf 7822239238048180518958) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056403) (lf 8707709956493916209164) (lf 2056403) (lf 2056403)) (lf 3408159)) (node (node (lf 88859811120682653817520134) (lf 9150539907251877609496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956091) (lf 9372062984415078187066) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449927751) (lf 1098971778305130538) (lf 7449927751) (lf 7449927751)) (lf 3440975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 954855485616750620) (lf 26940786647049) (lf 26940786647049)) (node (lf 105015911243935) (lf 9150539933640156676168) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638257865) (lf 1071960076145508412) (lf 15638257865) (lf 15638257865))) (node (node (lf 1138699) (lf 107213926793244) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 9371720695450234617886) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769540) (lf 720654014831771656) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130857454665904) (lf 7674701315354766327856) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10134659219) (lf 1116992774085738550) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 6862972516317008347180) (lf 1450033) (lf 1450033)) (node (lf 679959) (lf 765699906978791436) (lf 679959) (lf 679959)) (lf 2089087)) (node (node (lf 85837127663780156267462668) (lf 6346436649659320827928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2039961) (lf 9150512897748741242926) (lf 2039961) (lf 2039961)) (node (lf 942181) (lf 855771899660582926) (lf 942181) (lf 942181)) (lf 3309867))) (node (node (node (lf 1089541) (lf 3260783) (lf 1089541) (lf 1089541)) (node (lf 11342749833) (lf 927837185984806940) (lf 11342749833) (lf 11342749833)) (node (lf 1441187619047702576) (lf 936823494854443016) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040943787) (lf 7674611236765148987428) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167620109) (lf 136352529055772) (lf 5167620109) (lf 5167620109)) (node (lf 8707655931444491223180) (lf 7822257243650597011486) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 1098966279136378888) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16712114405)) (node (node (lf 1677910035) (lf 13086851136) (lf 1677910035) (lf 1677910035)) (node (lf 11289668611578869858322) (lf 7822257251347178405932) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5973385289) (lf 8707601870102859120652) (lf 5973385289) (lf 5973385289)) (lf 3293443)) (node (node (lf 10805829785) (lf 783709902341521432) (lf 10805829785) (lf 10805829785)) (node (lf 105015911276715) (lf 9150485880549023481910) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925283) (lf 765699907515662356) (lf 1925283) (lf 1925283)) (lf 3506491))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 129204361732267) (lf 1116994970222805020) (lf 129204361732267) (lf 129204361732267)) (node (lf 954873085387358340) (lf 116010423418930) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 69826438324303) (lf 9002857874867945439268) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5301985295) (lf 1116999920575774750) (lf 5301985295) (lf 5301985295)) (node (lf 61026049810471) (lf 9150512888952648220702) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071971074416656526) (lf 7674638242969750470664) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 17114783987)) (node (node (lf 10330573011789929414664) (lf 113262784528460) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12013838485) (lf 1116987273641558060) (lf 12013838485) (lf 12013838485)) (node (lf 761939) (lf 7010555458514021908492) (lf 761939) (lf 761939)) (lf 3408153)) (node (node (lf 10773348921001831055364) (lf 954846689523925016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 11658630518499585654812) (lf 7822320309438543102010) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16443580645) (lf 792724804620124198) (lf 16443580645) (lf 16443580645)) (lf 3375433))) (node (node (node (lf 11208417415) (lf 878304192119652376) (lf 11208417415) (lf 11208417415)) (node (lf 24741897609229) (lf 139646433067036) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 1071972721200316458) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773452495) (lf 8707664936990316838954) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435940873) (lf 954857689941966892) (lf 5435940873) (lf 5435940873)) (node (lf 131403519221903) (lf 9371729708147047514152) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728707) (lf 9002947931467330224136) (lf 1728707) (lf 1728707)) (lf 2056435)) (node (node (lf 1946378259) (lf 756688302966538264) (lf 1946378259) (lf 1946378259)) (node (lf 12819292339) (lf 7822257252446690033710) (lf 12819292339) (lf 12819292339)) (node (lf 2056347) (lf 7674701295563557027852) (lf 2056347) (lf 2056347)) (lf 3522847)) (node (node (lf 127005875314855) (lf 783713199668314140) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356146207) (lf 1117002666804314176) (lf 35738356146207) (lf 35738356146207)) (node (lf 16577798375) (lf 882802294725836848) (lf 16577798375) (lf 16577798375)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 819749693805658140) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551833775) (lf 1117005965339246668) (lf 140200551833775) (lf 140200551833775)) (node (lf 16712016073) (lf 1071961175657136190) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403029131) (lf 102265520603164) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125925) (lf 7822203200455068467230) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 7674512142180183867400) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443662515) (lf 8707718990081450033212) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509587) (lf 1144021519950659638) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719401) (lf 7822203208151649861676) (lf 3288719401) (lf 3288719401)) (node (lf 1777875) (lf 855771899526365196) (lf 1777875) (lf 1777875)) (lf 140204511772910)) (node (node (lf 10551960982613777399830) (lf 9371702677753190219800) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638710399027) (lf 9372062977818008420398) (lf 34638710399027) (lf 34638710399027)) (node (lf 106994141370981130044981282) (lf 6936714440123032567822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309873))) (node (node (node (lf 1409392645) (lf 3178869) (lf 1409392645) (lf 1409392645)) (node (lf 15637815465) (lf 100059853537308) (lf 15637815465) (lf 15637815465)) (node (lf 1614019) (lf 950349690724188172) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 6936768495413189017636) (lf 1941613) (lf 1941613))) (node (node (lf 94567463469188) (lf 878296495940796446) (lf 94567463469188) (lf 94567463469188)) (node (lf 1433647) (lf 86866519392286) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 6936714436824497684488) (lf 1695823) (lf 1695823)) (lf 16443547861)) (node (node (lf 10268893331) (lf 116561319460928) (lf 10268893331) (lf 10268893331)) (node (lf 12550856883) (lf 94563100786732) (lf 12550856883) (lf 12550856883)) (node (lf 5973286937) (lf 7674593209172499939340) (lf 5973286937) (lf 5973286937)) (lf 3547567)) (node (node (lf 352291) (lf 6863008534118911098904) (lf 352291) (lf 352291)) (node (lf 138001260109995) (lf 1144014369366573110) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 8707709960891962720276) (lf 1876069) (lf 1876069)) (lf 3277117))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167055019) (lf 113254932676636) (lf 129205167055019) (lf 129205167055019)) (node (lf 1630279) (lf 950352990869733412) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 8781713118765142343716) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 113810124955787) (lf 92369916002344) (lf 113810124955787) (lf 113810124955787)) (node (lf 61027123585063) (lf 9372062969021915398174) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535523156041) (lf 7674692286165279014920) (lf 44535523156041) (lf 44535523156041)) (lf 16577781943)) (node (node (lf 84122774184073) (lf 136352529055820) (lf 84122774184073) (lf 84122774184073)) (node (lf 2007229) (lf 9371873825534146887724) (lf 2007229) (lf 2007229)) (node (lf 680011) (lf 8707655913298387664908) (lf 680011) (lf 680011)) (lf 3522841)) (node (node (lf 11611185285) (lf 9150485864056349065240) (lf 11611185285) (lf 11611185285)) (node (lf 12685107373) (lf 954865381221695546) (lf 12685107373) (lf 12685107373)) (node (lf 15906676933) (lf 1098969579281874982) (lf 15906676933) (lf 15906676933)) (lf 3539273))) (node (node (node (lf 2751537159) (lf 107212584779800) (lf 2751537159) (lf 2751537159)) (node (lf 59926403964941) (lf 1144030862041055260) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485861384) (lf 5239505895649074839560) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960177) (lf 8560136020396645777450) (lf 16040960177) (lf 16040960177))) (node (node (lf 5436219405) (lf 837765192699297838) (lf 5436219405) (lf 5436219405)) (node (lf 105015105904783) (lf 92364077531176) (lf 105015105904783) (lf 105015105904783)) (node (lf 64327672045589) (lf 6272532573176966791180) (lf 64327672045589) (lf 64327672045589)) (lf 17114816747)) (node (node (lf 10671579283) (lf 837753097467166744) (lf 10671579283) (lf 10671579283)) (node (lf 16577388711) (lf 95662612414510) (lf 16577388711) (lf 16577388711)) (node (lf 6241755165) (lf 9002893890470824935436) (lf 6241755165) (lf 6241755165)) (lf 3260709)) (node (node (lf 6715398561535624495238) (lf 900806791724777500) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 34638576148511) (lf 136347495530560) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040911015) (lf 1071953479075741744) (lf 16040911015) (lf 16040911015)) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 1144001175226662940) (lf 1384489) (lf 1384489)) (node (lf 34638307647519) (lf 1117009263874179136) (lf 34638307647519) (lf 34638307647519)) (node (lf 57731139051561) (lf 1044932980823097394) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 40134926082057) (lf 1116982327987077144) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477755949) (lf 6715389548831227346974) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455598217) (lf 6936606350433440595976) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709681) (lf 7010609521500759752752) (lf 15906709681) (lf 15906709681))) (node (node (lf 1225023082331226124) (lf 878304194132918326) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 131403384938639) (lf 9371846801737359360040) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 8707502790911056789516) (lf 134704470204565) (lf 134704470204565)) (lf 16846266557)) (node (node (lf 837756402512576650) (lf 954846689523630104) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1499289) (lf 7822320302841473335342) (lf 1499289) (lf 1499289)) (node (lf 1769680) (lf 9003056020057410568204) (lf 1769680) (lf 1769680)) (lf 3227943))) (node (node (node (lf 1597575) (lf 3195245) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 954857684640038940) (lf 128104984289447) (lf 128104984289447)) (node (lf 1144019321196298398) (lf 9150539936938691559502) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7449960523) (lf 1071984265401319528) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624270987) (lf 109964249595932) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 7822239229252087496734) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772278987) (lf 801728703729385480) (lf 15772278987) (lf 15772278987)) (node (lf 1675405039932162148) (lf 8707800054874742849596) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10182981046451145187332) (lf 954870335869190202) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11215908654132681343016) (lf 7822239236948668891180) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2023635) (lf 6272631652368769122316) (lf 2023635) (lf 2023635)) (lf 8523817025)) (node (node (lf 88521357582479) (lf 774702703892070424) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576115755) (lf 9371783759039157452854) (lf 34638576115755) (lf 34638576115755)) (node (lf 1876131) (lf 7674638246268285353998) (lf 1876131) (lf 1876131)) (lf 3309875))) (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 1116992771199516700) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 55530505183301) (lf 882782498349154316) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941739) (lf 9002803831672416895012) (lf 1941739) (lf 1941739))) (node (node (lf 11543879812) (lf 107212987432990) (lf 11543879812) (lf 11543879812)) (node (lf 26941189316623) (lf 7822320294045380313118) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929432590) (lf 7674593206973476683784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8121147447)) (node (node (lf 12282159251) (lf 109964249628744) (lf 12282159251) (lf 12282159251)) (node (lf 102816619585683) (lf 900814488574951468) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564368537) (lf 7231889365801174908940) (lf 14564368537) (lf 14564368537)) (lf 3457297)) (node (node (lf 1466531) (lf 837753098675372056) (lf 1466531) (lf 1466531)) (node (lf 9224218816401005428890) (lf 900822184887844922) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7852630117) (lf 846766900637040676) (lf 7852630117) (lf 7852630117)) (lf 3473729))) (node (node (node (lf 4765048839) (lf 89620398440472) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 927851479636181020) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15503843527) (lf 950357389318963242) (lf 15503843527) (lf 15503843527)) (node (lf 16040911055) (lf 6567833617236861780010) (lf 16040911055) (lf 16040911055))) (node (node (lf 927837190347636870) (lf 878304193461829676) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318524510351) (lf 7379472340983537303592) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448521) (lf 8560145008904202862600) (lf 14027448521) (lf 14027448521)) (lf 16712130793)) (node (node (lf 10268876937) (lf 1117005970372755534) (lf 10268876937) (lf 10268876937)) (node (lf 16443023509) (lf 819750793988456494) (lf 16443023509) (lf 16443023509)) (node (lf 1007643) (lf 7231970430594467725324) (lf 1007643) (lf 1007643)) (lf 3490077)) (node (node (lf 88858040197222780681601030) (lf 7822347312344609701912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244535) (lf 9371873833230728282170) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 882798996190953514) (lf 1892455) (lf 1892455)) (lf 3490125)))) (node (node (node (node (lf 548871) (lf 3514795) (lf 548871) (lf 548871)) (node (lf 26940786663433) (lf 900812289282998300) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015911309487) (lf 1117002666804346952) (lf 105015911309487) (lf 105015911309487)) (node (lf 13282128667113555558440) (lf 936852087324147772) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793297612932) (lf 107212987154460) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 7600833264370896437278) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013001) (lf 8559919828922833928200) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857723297968) (lf 8707709976285125509168) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1543675923) (lf 927841589735833654) (lf 1543675923) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 9150512894450206359592) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9002984002601856041108) (lf 8559955859918876213260) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16779149500)) (node (node (lf 10478164980977407000588) (lf 711652308303462424) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16711606425) (lf 1116988373153185838) (lf 16711606425) (lf 16711606425)) (node (lf 14497218720) (lf 792721504877281294) (lf 14497218720) (lf 14497218720)) (lf 3195179))) (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 837765192095219740) (lf 11879653541) (lf 11879653541)) (node (lf 4362592317) (lf 630578720192692232) (lf 4362592317) (lf 4362592317)) (node (lf 15906726059) (lf 8560036937906308562980) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 116559171977244) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 7379535385880762466334) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162629) (lf 936836692550746120) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712114419) (lf 7674728344649111994430) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295408773) (lf 109962102112320) (lf 14295408773) (lf 14295408773)) (node (lf 97318457409704) (lf 7379535393577343860780) (lf 97318457409704) (lf 97318457409704)) (node (lf 2023575) (lf 7231862344203410636812) (lf 2023575) (lf 2023575)) (lf 3227907)) (node (node (lf 855771900802187406) (lf 9371720692151699734552) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 105016045559979) (lf 954863182198341686) (lf 105016045559979) (lf 105016045559979)) (node (lf 1892515) (lf 7674701296663068655630) (lf 1892515) (lf 1892515)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 102259682131996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 97926681115941660810297348) (lf 116009483894820) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941677) (lf 8560136017098110894116) (lf 1941677) (lf 1941677))) (node (node (lf 5301723143) (lf 954870333990141982) (lf 5301723143) (lf 5301723143)) (node (lf 61026184060943) (lf 1116979577060163614) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405532684431) (lf 7674611221371986198536) (lf 131405532684431) (lf 131405532684431)) (lf 17114800375)) (node (node (lf 6715326495144419672198) (lf 1117002666804314179) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466533) (lf 9371846803936382615596) (lf 1466533) (lf 1466533)) (node (lf 16711885001) (lf 8781415867995595816972) (lf 16711885001) (lf 16711885001)) (lf 3277077)) (node (node (lf 10773096719422698307588) (lf 900803493190172696) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738222026781) (lf 1116994970222854202) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 1062939682751217700) (lf 7852564517) (lf 7852564517)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 774708756306296856) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131661) (lf 113254932774940) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874309) (lf 950373881993625642) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040714415) (lf 7674638261661448142890) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288457229) (lf 107213926957100) (lf 3288457229) (lf 3288457229)) (node (lf 131403519221927) (lf 9150359772062875484200) (lf 131403519221927) (lf 131403519221927)) (node (lf 942163) (lf 8560226073697495678984) (lf 942163) (lf 942163)) (lf 8523833451)) (node (node (lf 7969714099905612644488) (lf 1144030864524427348) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437512784544503578646) (lf 9150404811357684154414) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728667) (lf 8781496932788888633356) (lf 1728667) (lf 1728667)) (lf 3440927)) (node (node (lf 88859811120685952352403462) (lf 9371900836136794882072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356211759) (lf 109956263641152) (lf 35738356211759) (lf 35738356211759)) (node (lf 7449927719) (lf 801737501433020464) (lf 7449927719) (lf 7449927719)) (lf 3457359)))) (node (node (node (node (lf 1106053) (lf 3260771) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 1116985074618007580) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200551866543) (lf 9371900862525073948744) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638257833) (lf 1098981673909780540) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885787659) (lf 95662008287260) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577771) (lf 6715398556030482104350) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 6493893499862860808200) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 129757943038128) (lf 8781587024572645507120) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 12013723795) (lf 1116999922186387510) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 7379481350381815316524) (lf 35737416622125) (lf 35737416622125)) (node (lf 581655) (lf 792721504743063564) (lf 581655) (lf 581655)) (lf 8523833455)) (node (node (lf 10478164998020038557708) (lf 6715371531134182948888) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 16711491737) (lf 9371873826633658515502) (lf 16711491737) (lf 16711491737)) (node (lf 876647) (lf 936836692953399310) (lf 876647) (lf 876647)) (lf 3326251))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 15637749925) (lf 1116988373152940060) (lf 15637749925) (lf 15637749925)) (node (lf 1597507) (lf 950373879711924232) (lf 1597507) (lf 1597507)) (node (lf 16846250155) (lf 8560054952304818077732) (lf 16846250155) (lf 16846250155))) (node (node (lf 5167751181) (lf 139648916504604) (lf 5167751181) (lf 5167751181)) (node (lf 8707709976289488486540) (lf 9150422816960100646942) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 6125057697579801018376) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16712114389)) (node (node (lf 2080579607) (lf 113260637044800) (lf 2080579607) (lf 2080579607)) (node (lf 11289920815357227327522) (lf 9150422824656682041388) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8120901717) (lf 8781388846397831544844) (lf 8120901717) (lf 8120901717)) (lf 3318163)) (node (node (lf 10805821592) (lf 7822203197156533583896) (lf 10805821592) (lf 10805821592)) (node (lf 105015911211163) (lf 9371846809433940754486) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990851) (lf 792721505279934484) (lf 1990851) (lf 1990851)) (lf 3522875))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431499) (lf 1144016568389681180) (lf 102815948431499) (lf 102815948431499)) (node (lf 1026930679425286276) (lf 116011094507580) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438291535) (lf 8707718976887310499876) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43432789794823) (lf 1144021518340046878) (lf 43432789794823) (lf 43432789794823)) (node (lf 61027123585067) (lf 9371873817837565493278) (lf 61027123585067) (lf 61027123585067)) (node (lf 1071971074416623758) (lf 8560081958509419560968) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16577880247)) (node (node (lf 1261056275853262868) (lf 116559171977292) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 16443138213) (lf 1144008871808434220) (lf 16443138213) (lf 16443138213)) (node (lf 761931) (lf 7231916387398939181068) (lf 761931) (lf 761931)) (lf 3424537)) (node (node (lf 10773348923200854310916) (lf 1116976278525181976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1423172670715281452) (lf 9150485882748046737466) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15638241477) (lf 801732003874881574) (lf 15638241477) (lf 15638241477)) (lf 3408201))) (node (node (node (lf 13356032135) (lf 83567178965016) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 1117005965339246620) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877828) (lf 1098994318964588586) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140203773452463) (lf 7010609518202224869418) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436219407) (lf 954870334929666092) (lf 5436219407) (lf 5436219407)) (node (lf 105015105904807) (lf 7379517376979811090472) (lf 105015105904807) (lf 105015105904807)) (node (lf 1990867) (lf 5460875833932270125068) (lf 1990867) (lf 1990867)) (lf 2056427)) (node (node (lf 1946378251) (lf 774702701744455704) (lf 1946378251) (lf 1946378251)) (node (lf 12282388647) (lf 9150422825756193669166) (lf 12282388647) (lf 12282388647)) (node (lf 137453047988378) (lf 8707718963693170966540) (lf 137453047988378) (lf 137453047988378)) (lf 3178789)) (node (node (lf 100617059360903) (lf 819741997224149020) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823350956079) (lf 1144024264971190336) (lf 69823350956079) (lf 69823350956079)) (node (lf 15638257863) (lf 936845490254381104) (lf 15638257863) (lf 15638257863)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 94562295316508) (lf 11342766245) (lf 11342766245)) (node (lf 140200551833759) (lf 1144027563506122828) (lf 140200551833759) (lf 140200551833759)) (node (lf 9150634525732254580904) (lf 1098982773421408318) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476770955) (lf 107214866432028) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884139) (lf 9150368773764572102686) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443753096) (lf 738678308946083848) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577880243) (lf 7674728343549600366652) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 102265520652346) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362477615) (lf 9150368781461153497132) (lf 4362477615) (lf 4362477615)) (node (lf 1777863) (lf 882793497290637324) (lf 1777863) (lf 1777863)) (lf 140204511772862)) (node (node (lf 10551960982613777399822) (lf 6420241640352802766872) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638710399019) (lf 837769590544482358) (lf 34638710399019) (lf 34638710399019)) (node (lf 1892581) (lf 8707601871202370748430) (lf 1892581) (lf 1892581)) (lf 3162419))) (node (node (node (lf 2483134469) (lf 3277173) (lf 2483134469) (lf 2483134469)) (node (lf 15637749897) (lf 900819985864507420) (lf 15637749897) (lf 15637749897)) (node (lf 1630403) (lf 950352989259120652) (lf 1630403) (lf 1630403)) (node (lf 1639370194860933164) (lf 7231916400593078714404) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9463480452) (lf 783715955963707422) (lf 9463480452) (lf 9463480452)) (node (lf 26941189349415) (lf 927828389891932190) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028331806735) (lf 7674584199774221926408) (lf 61028331806735) (lf 61028331806735)) (lf 2007269)) (node (node (lf 10671562903) (lf 136350381572160) (lf 10671562903) (lf 10671562903)) (node (lf 12282388627) (lf 927836086473326636) (lf 12282388627) (lf 12282388627)) (node (lf 8120901657) (lf 6494019602851450667020) (lf 8120901657) (lf 8120901657)) (lf 3244301)) (node (node (lf 417827) (lf 819738699360550936) (lf 417827) (lf 417827)) (node (lf 7010609527555859234970) (lf 9150512902146787754038) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 747687708834709540) (lf 7315726437) (lf 7315726437)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 116553870213148) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302198343) (lf 950356289404665892) (lf 5302198343) (lf 5302198343)) (node (lf 17114718443) (lf 6936768496512700645414) (lf 17114718443) (lf 17114718443))) (node (node (lf 96217938911367) (lf 107213658521640) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049777679) (lf 6420241649148895789096) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465229) (lf 8560136001704948105224) (lf 5436465229) (lf 5436465229)) (lf 9372063017957968363702)) (node (node (lf 10805780631) (lf 139651063988300) (lf 10805780631) (lf 10805780631)) (node (lf 1351829) (lf 9150539918246993887276) (lf 1351829) (lf 1351829)) (node (lf 1007699) (lf 8781442889593360089100) (lf 1007699) (lf 1007699)) (lf 3375389)) (node (node (lf 15369347237) (lf 9371846792941266337816) (lf 15369347237) (lf 15369347237)) (node (lf 1548475) (lf 1116994970222952506) (lf 1548475) (lf 1548475)) (node (lf 15906676901) (lf 792727003643379754) (lf 15906676901) (lf 15906676901)) (lf 3375437))) (node (node (node (lf 1677795333) (lf 900827138058944536) (lf 1677795333) (lf 1677795333)) (node (lf 33538393350181) (lf 1144050653250650140) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595147973) (lf 720652915320127496) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927441) (lf 8707709972986590625834) (lf 16040927441) (lf 16040927441))) (node (node (lf 5436219401) (lf 878304193596047406) (lf 5436219401) (lf 5436219401)) (node (lf 131404458746027) (lf 927833887450071080) (lf 131404458746027) (lf 131404458746027)) (node (lf 64327135043605) (lf 6493893502061884063756) (lf 64327135043605) (lf 64327135043605)) (lf 17114816699)) (node (node (lf 10671579275) (lf 83567178907672) (lf 10671579275) (lf 10671579275)) (node (lf 105015642841255) (lf 927837185984954414) (lf 105015642841255) (lf 105015642841255)) (node (lf 778319) (lf 8560226075896518934540) (lf 778319) (lf 778319)) (lf 3309861)) (node (node (lf 8486322024707362447522) (lf 86866519113756) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823216705591) (lf 139646433067072) (lf 69823216705591) (lf 69823216705591)) (node (lf 16577781927) (lf 1098975076840013872) (lf 16577781927) (lf 16577781927)) (lf 3424599))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 774711497837576220) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672815) (lf 1144030862041055296) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500509225) (lf 1071954578587369522) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 756688309476966532) (lf 1116999920173121560) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416781) (lf 774706001621647390) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906181) (lf 7010393326728413020168) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906513073) (lf 7231970450385677025328) (lf 15906513073) (lf 15906513073))) (node (node (lf 1225023082331226120) (lf 107214598045750) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 131404458745999) (lf 954855485617045544) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098997070630109380) (lf 720657313635139596) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16443613373)) (node (node (lf 33537051025429) (lf 1116976278524887064) (lf 33537051025429) (lf 33537051025429)) (node (lf 2039991) (lf 9150485876150976970798) (lf 2039991) (lf 2039991)) (node (lf 14497218720) (lf 8781713105571002810380) (lf 14497218720) (lf 14497218720)) (lf 3260711))) (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 11342766217) (lf 1116987273641295900) (lf 11342766217) (lf 11342766217)) (node (lf 1144019321196232862) (lf 9371900865823608832078) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7449960491) (lf 1099005863165591656) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476885643) (lf 10939367452) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 9150404802561591132190) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197963) (lf 846764700003172360) (lf 13893197963) (lf 13893197963)) (node (lf 13724918087124272316500) (lf 8707908141265799938108) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14295408787) (lf 1116994973108994106) (lf 14295408787) (lf 14295408787)) (node (lf 11879702701) (lf 9150404810258172526636) (lf 11879702701) (lf 11879702701)) (node (lf 1728663) (lf 6493992581253686394892) (lf 1728663) (lf 1728663)) (lf 25770786880)) (node (node (lf 105014166282383) (lf 7600833261072361553944) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124558541550665754) (lf 900819985864589366) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 7010609502809062080526) (lf 1925351) (lf 1925351)) (lf 3326259))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267570048622626) (lf 1144014369366392860) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 42336097181701) (lf 1062926485121818636) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906726061) (lf 7010609514903689986084) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 900827138461597726) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 9150485867354883948574) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644899552838074382) (lf 8560036922513145774088) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523800679)) (node (node (lf 10671546503) (lf 927851487487967304) (lf 10671546503) (lf 10671546503)) (node (lf 133603213631667) (lf 7600959372857044434988) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777865) (lf 7674611223571009454092) (lf 1777865) (lf 1777865)) (lf 3490065)) (node (node (lf 1351717) (lf 7600896311467144855576) (lf 1351717) (lf 1351717)) (node (lf 9224227823600260169882) (lf 102259682181178) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 855774099891798052) (lf 7315693637) (lf 7315693637)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 107212584484888) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 954873077803057180) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 950362886877184042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 6936768498711723900970) (lf 16040911023) (lf 16040911023))) (node (node (lf 927837191354310794) (lf 94562295316515) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 131403519221931) (lf 774711499985092648) (lf 131403519221931) (lf 131403519221931)) (node (lf 1712335) (lf 7674728314962298044424) (lf 1712335) (lf 1712335)) (lf 16712016089)) (node (node (lf 10805780617) (lf 1144027568137027662) (lf 10805780617) (lf 10805780617)) (node (lf 1098981675118133396) (lf 7379517380278345973806) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 104576584825608356753915930) (lf 7674692288364302270476) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522845)) (node (node (lf 88859811120685952419553314) (lf 9150512885654113337368) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356244527) (lf 9150539925943575281722) (lf 35738356244527) (lf 35738356244527)) (node (lf 7449944167) (lf 1044928582776586282) (lf 7449944167) (lf 7449944167)) (lf 3359055)))) (node (node (node (node (lf 155659) (lf 3162467) (lf 155659) (lf 155659)) (node (lf 57727649128487) (lf 92364077334556) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015911309471) (lf 1144024264971223112) (lf 105015911309471) (lf 105015911309471)) (node (lf 108807751456828358694338600) (lf 1044938478381236284) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 900812294652502150) (lf 92369915805724) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59927477723149) (lf 7822194193255813709854) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035209) (lf 8781280757807751200776) (lf 128107132035209) (lf 128107132035209)) (node (lf 1071986469257216176) (lf 9002857881465015205936) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 3422724115) (lf 927848737836482614) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715651726) (lf 9150539916047970631720) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 729111) (lf 738678309214519308) (lf 729111) (lf 729111)) (lf 137455329968316)) (node (node (lf 10478164998020038606868) (lf 7822131139562495524888) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1384601) (lf 1144009971320061998) (lf 1384601) (lf 1384601)) (node (lf 843877) (lf 801728704132038670) (lf 843877) (lf 843877)) (lf 3244331))) (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (node (lf 97318121808009) (lf 95661806960668) (lf 97318121808009) (lf 97318121808009)) (node (lf 4362592305) (lf 116009215262728) (lf 4362592305) (lf 4362592305)) (node (lf 16846282987) (lf 6494019616045590200356) (lf 16846282987) (lf 16846282987))) (node (node (lf 42333143932939) (lf 116561319460892) (lf 42333143932939) (lf 42333143932939)) (node (lf 6936768500368374268044) (lf 837756397210255390) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 1044923083607834632) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662549) (lf 8560172060188781084734) (lf 16443662549) (lf 16443662549))) (node (node (lf 954846693886673028) (lf 109964249595968) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466419) (lf 837764093791649836) (lf 1466419) (lf 1466419)) (node (lf 1108004269683425430) (lf 7674584201973245181964) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3252619)) (node (node (lf 855771900802154638) (lf 6715398552731947221016) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103916399648939) (lf 1144014369366474806) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 8781505941087655018510) (lf 1990891) (lf 1990891)) (lf 3359035))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 927843783054671900) (lf 102816082665643) (lf 102816082665643)) (node (lf 97926681115943859833552900) (lf 116009886548010) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676909) (lf 8707709969688055742500) (lf 15906676909) (lf 15906676909))) (node (node (lf 3154370575) (lf 1116979577059827742) (lf 3154370575) (lf 3154370575)) (node (lf 34637770743847) (lf 1144001175227039774) (lf 34637770743847) (lf 34637770743847)) (node (lf 1071971074416656582) (lf 6936768480020026228744) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16712130791)) (node (node (lf 1253401) (lf 1117002671837872200) (lf 1253401) (lf 1253401)) (node (lf 1466517) (lf 927836086473424940) (lf 1466517) (lf 1466517)) (node (lf 14564270233) (lf 6567833600744187363340) (lf 14564270233) (lf 14564270233)) (lf 3293461)) (node (node (lf 10773348923201055662114) (lf 83567984508952) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 33539064438813) (lf 1144016568389730362) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778560549) (lf 1071946882005975076) (lf 6778560549) (lf 6778560549)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 878296495538143256) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416811) (lf 116553870311452) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535120437257) (lf 1044951123436044330) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485263) (lf 8560081977201117233194) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435940877) (lf 900814494413422636) (lf 5435940877) (lf 5435940877)) (node (lf 105015240155279) (lf 9371720700947792756776) (lf 105015240155279) (lf 105015240155279)) (node (lf 679955) (lf 8707800026287440527368) (lf 679955) (lf 679955)) (lf 8523833403)) (node (node (lf 1269787) (lf 1144030866671910996) (lf 1269787) (lf 1269787)) (node (lf 11437512780695877238806) (lf 9371765740242601426990) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056395) (lf 9002857861673805905932) (lf 2056395) (lf 2056395)) (lf 3473695)) (node (node (lf 100617059377319) (lf 9372062965723380514840) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356211743) (lf 927851479636181056) (lf 35738356211743) (lf 35738356211743)) (node (lf 6912794663) (lf 846773497706807344) (lf 6912794663) (lf 6912794663)) (lf 3539279)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 1144006672784883740) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200551866527) (lf 9372062992111659581512) (lf 140200551866527) (lf 140200551866527)) (node (lf 16712016101) (lf 1044939577892864062) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885804043) (lf 100066497314844) (lf 2885804043) (lf 2885804043)) (node (lf 103915460059301) (lf 6862972508620426952734) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560226109437932765320) (lf 6936615357632695353352) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990771) (lf 8707709977384637136946) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 1144014369366392867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 783720898263105580) (lf 3288719405) (lf 3288719405)) (node (lf 974871) (lf 801728703997820940) (lf 974871) (lf 974871)) (lf 8523735103)) (node (node (lf 1302559) (lf 756688304577249304) (lf 1302559) (lf 1302559)) (node (lf 136351657033880) (lf 9150539919346505515054) (lf 136351657033880) (lf 136351657033880)) (node (lf 942183) (lf 1044923084010487822) (lf 942183) (lf 942183)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 1144009971319816220) (lf 128104447385737) (lf 128104447385737)) (node (lf 565315) (lf 936823495659749384) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 8707628904894762926116) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217805837) (lf 139651063988252) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 9371783745845017919518) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 6272631650169745866760) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2040053)) (node (node (lf 3691192343) (lf 113262784528448) (lf 3691192343) (lf 3691192343)) (node (lf 11289920813158002606098) (lf 9371783753541599313964) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5973385241) (lf 9002749775282748817420) (lf 5973385241) (lf 5973385241)) (lf 3326211)) (node (node (lf 303139) (lf 9150368770466037219352) (lf 303139) (lf 303139)) (node (lf 138001528610987) (lf 954863182198439990) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990819) (lf 846764700808478740) (lf 1990819) (lf 1990819)) (lf 3178813))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498123) (lf 109955995140124) (lf 129204227498123) (lf 129204227498123)) (node (lf 8412670170696942895236) (lf 116011228725310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438094895) (lf 8707800041680603316260) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863667727) (lf 774711505823563816) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049810447) (lf 9150539910550412492830) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071970524325265550) (lf 7674647250169005228040) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 17114783975)) (node (node (lf 1261056275853262856) (lf 116561319460940) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1548453) (lf 7822347323339725979692) (lf 1548453) (lf 1548453)) (node (lf 1007709) (lf 7674638245168773726220) (lf 1007709) (lf 1007709)) (lf 3473689)) (node (node (lf 11611218085) (lf 1143997876692058136) (lf 11611218085) (lf 11611218085)) (node (lf 1423171021246398492) (lf 9371846811632964010042) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 15638241445) (lf 846768000148668454) (lf 15638241445) (lf 15638241445)) (lf 3424585))) (node (node (node (lf 1122313) (lf 89620398735384) (lf 1122313) (lf 1122313)) (node (lf 33538124898317) (lf 1144027563506122780) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135164195684672269221896) (lf 950362887279837232) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960233) (lf 7231970447087142141994) (lf 16040960233) (lf 16040960233))) (node (node (lf 3288440841) (lf 1116999921515298860) (lf 3288440841) (lf 3288440841)) (node (lf 96218744414351) (lf 837761893963087912) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728659) (lf 720654015100207116) (lf 1728659) (lf 1728659)) (lf 2056379)) (node (node (lf 3959660571) (lf 783709901133414424) (lf 3959660571) (lf 3959660571)) (node (lf 12819292327) (lf 9371783754641110941742) (lf 12819292327) (lf 12819292327)) (node (lf 6241820749) (lf 7674728317161321299980) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 127005875364007) (lf 837756396002066460) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956063) (lf 113254932774976) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638257831) (lf 1044931881311469616) (lf 15638257831) (lf 15638257831)) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 900814488306286620) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551768223) (lf 1117009263874179148) (lf 140200551768223) (lf 140200551768223)) (node (lf 1925227) (lf 936856485370658884) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 10939269148) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 9371729702649489375262) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 747685508200841224) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 8560172059089269456956) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190509573) (lf 107214866481210) (lf 46731190509573) (lf 46731190509573)) (node (lf 3288703017) (lf 9371729710346070769708) (lf 3288703017) (lf 3288703017)) (node (lf 2023641) (lf 936836692819181580) (lf 2023641) (lf 2023641)) (lf 140204511707326)) (node (node (lf 10551960982613777367054) (lf 6862963498122637312024) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 33539064487979) (lf 837769591349788726) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 6936741461720796839950) (lf 1925349) (lf 1925349)) (lf 3195187))) (node (node (node (lf 4630618117) (lf 3309941) (lf 4630618117) (lf 4630618117)) (node (lf 8560081976655523119240) (lf 100060658843676) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663171) (lf 950356287794053132) (lf 1663171) (lf 1663171)) (node (lf 13429720636300764741676) (lf 7674638258362913259556) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 94567463469188) (lf 837759151492251678) (lf 94567463469188) (lf 94567463469188)) (node (lf 26941189349391) (lf 954849988058808350) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 8560027915313891016712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2007253)) (node (node (lf 10268893319) (lf 136352529055808) (lf 10268893319) (lf 10268893319)) (node (lf 16308953267) (lf 954857684640202796) (lf 16308953267) (lf 16308953267)) (node (lf 1777877) (lf 6567806579146423091212) (lf 1777877) (lf 1777877)) (lf 3375377)) (node (node (lf 1351843) (lf 9371765728147973521432) (lf 1351843) (lf 1351843)) (node (lf 9224227824150620029098) (lf 9371873831031705026614) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 765702107344224292) (lf 7852597349) (lf 7852597349)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 3277185) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695816810658) (lf 136347495432220) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 98531217785703672605851654) (lf 950362886474530852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943823) (lf 8560081975002093977638) (lf 16040943823) (lf 16040943823))) (node (node (lf 113811198828687) (lf 783720904101576748) (lf 113811198828687) (lf 113811198828687)) (node (lf 61027123585039) (lf 6715389554328785485864) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436465225) (lf 8707709954294892953608) (lf 5436465225) (lf 5436465225)) (lf 2039929)) (node (node (lf 10268893321) (lf 954876381639639118) (lf 10268893321) (lf 10268893321)) (node (lf 2007205) (lf 9371900847131911159852) (lf 2007205) (lf 2007205)) (node (lf 679963) (lf 9002803818478277361676) (lf 679963) (lf 679963)) (lf 3391773)) (node (node (lf 8412490009117514285188) (lf 954846689524023320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685107373) (lf 1144016568389828666) (lf 12685107373) (lf 12685107373)) (node (lf 16443547845) (lf 801734202898137130) (lf 16443547845) (lf 16443547845)) (lf 3391821))) (node (node (node (lf 2751668233) (lf 107212584878104) (lf 2751668233) (lf 2751668233)) (node (lf 26941055082509) (lf 6346436652957855711262) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 6051162634893771505672) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927409) (lf 8781496949281563050026) (lf 16040927409) (lf 16040927409))) (node (node (lf 1225005487863463944) (lf 95662008434734) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 131403384971407) (lf 954855485616947240) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400632900) (lf 6936615359831718608908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846315707)) (node (node (lf 12550660251) (lf 900803493189877784) (lf 12550660251) (lf 12550660251)) (node (lf 135801968418983) (lf 954858784151830574) (lf 135801968418983) (lf 135801968418983)) (node (lf 1040479) (lf 8707800028486463782924) (lf 1040479) (lf 1040479)) (lf 3326245)) (node (node (lf 8486285992611741450374) (lf 927828389891653660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638576082975) (lf 954876376337989696) (lf 34638576082975) (lf 34638576082975)) (node (lf 15503777959) (lf 846774597218435122) (lf 15503777959) (lf 15503777959)) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p25722 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3401f8ee5199a06ec1028cd70b761e343c7872b0e5e1e0c3d081e703d23bcc1b5800b1932338c14b85990c4e0ce46788399073e0c1c66d82a91dcd0a5e66b8f310b761e3c39787a1001a00fc7728353052e3b9a1a9ccc500aa08140068ccd037600fc772823519da17a42dd878d0e561e0c0f3836b19c63bcc64c81e900ba20bc1a9830719e2196c25d84af01c516ee6628055046a33b42f4800d007e3b946668f29040a16ec0dd8247048a1664004800f03d2076c19c474b83761e043c581e9001209221a9c3530126003401f8ee5199a06ec794874b0f061cac3c682450b770e7c2dd474b81263cac3a5800d007e3b946628ccd03763ca402a820503ce3bcc1b4836b1932338c06c830719e2189c124878d0f1e1cac397882f0f4219643898425052f0e6414b4f338f1e17e47794f2b998a3cac02a4f3183ae01523a5c05503ae1d2a154c055046a00fc15486949e5f189c678474b998a01543a58f2b8bd208d4676474b8126003466681bb1e5200fc7728f2b073209143c6872b0f06331402a82051de6326404c835d193616ec645800d199a06ec01f874b19a53cae006803f1dca3b9e0068ccd007e334c1ab834d19b63b9c66b482385960c92006c8230c660032411c055046a00fc006862d0d1d00361ab8cdb001a0d3466b839b19c601540eb8399007e334c0df825f04c60bec40ac09d0e6332640768c8a801b00341a9472999b6190e21583d4895f069c656400d801a0a5e02a821d198a06e41af835d19e6326c34c810f0671003602a8205043a331411a8ced0bd21e7c39587831e5a1e74394882310363ca401f8cd3037e003416282c7193233c4051863304c20a6c14c8cef191616f430684690c8612bc39a8ce6801b3cac02a821d198a1e7c39587830372081411a8ced0bd207a40308c990146003479687a30e6220543ce872910461edc79481bf0b7e1a642cd861f04c20a5c14d829919b633bc64583d70166190a796c1b90576079c0f4836b00c2338c17d8c989e570d7c6794f2984ce0d5c66d803f19a609ac666828319160274793c05101851c1631a8574813f1c1404f4f2389f213f478b8ce6889f10dc2e584fd089d15062a0850a8b770d5c66d405586ae336c1af8cf30b7600cc0288c8b00b2339c02a8f2319353c96427879c9e4713f42e581891e463c7c08783529e471a641a94f2182ae1cee39d875a8b770d5c1af85bb0e213c7e35481231e1718fc41f45bb86ba326c1ab8cdb06be33cc0df85dd03be0a6c1a68ccd1e16335c0dd839f0d32043c19c85bb1e3b1e84421878e9e3718842f3863d0b36208c427880e9e330c0c6714f178876116278ac0750a5d3c4e3e68f0f906a20f2412c63d064a3c3c4124f1180de07fa787c8510f2d3c360fd81fd003e169c1324f0b999a00fc6698ee5057e3c2c0378c988e9710c43a54f0b999a00fc66981bf05763b9416081ff0bf633c2780cf0104913c2639c882a9e0f213c3c04f0583d2018464c45f98e5e1e12266c59b0e722062038c43d00e213342fc84669def3bdc6664f038c46091a2ddc267007e16ec6694f018f161ca44118ec69deb10c419245bb8b76091c6458623055633ba2ddc09504da091201fc03f0b75086e3c188510f1902e610d81bf05c23bd40ef859d0b3e02e277ac015002e07fc2d382608e9f043c19942d9859e333415d82db05b23bd23a5c189012a09dc1e982450e7b0a843db4735887601642f184548c7f1cd43a742a1909e1e2a0edc78310a21e7a05cc1ff003e098201fc03f19ce178c1528cef0542336c1518c8b052233340ed862304ce0d7464d80b906a70d3466b40b98076062421d809503760e7c087824b0f161ca43a5812309f2116201fc2a319160a446668095054a33bc31181bb0542336c13385c7095e00fc66b839f0c7e092a01fc03f086e0d4c1aa8c9b19e6062427e80b9089e1cf43e5c8430f9516ee11681bf1dfe339c2dd80170066014402a8c8b19360d341af835719ae33cc66d81bd021e1a6427e818902461d2c394879d06720e641cf839b199a338c171825c8b7708b477f8ce7037e077c1ae834d06be0d5c2cf85bb1936335c6798cdb021e13f40de86990d5220ec394879d06720e641cf839b199a338c171825e9dff06fc02c85e303bd3bf642187789df7172402081d49df318dc05482629def0ebc66d4ef5993233c4051863304c118fe31f878b109e208a779c1bb00c20b440f44ef18e7e3bbe42b87689ddb176c38440e98a321db442487fc81cf039c00f80e89dd7017c2f481e89dd3160c38d856f099d3b9e135839f16251f6641c87d89dcb331466982bd199932fe278853f0a5d121e1078207197d11f6243847d0a5d3b8e31a82608e031c0437f85b89d873b0c0d88ee182fa00c224ec5e903d5125e24e851d092d3b7e21d85050bbe1162307c5bf0dc2183a317c6310c5e15d276ec8530fe53b6e2bc8501031a3b663fa8ed790921d8276ac4a109653b4e2a384e30b093b4637b824f07be0f0a767c6fd0e3d3b3631982649d97160429e8135033e3b260ab885b8ed2215c3a843bf8ee2203442d43b18762029c13143bd877e15cc1de4ec78c4618f2762c5e70c4e196a761c14302f606c2760c30504053afe2c081711d713af6323864f0b713aee0bf81aa9d730fbc75bc1390335027e04d809f0ae93ad60dd82d5073a091a759c1b703a1) (q (ReplayFast.packedGroup 6 0x17b4161c06103d9080e167839d048e09142ca800903d907ae01380190179042e154800d197a06dc1a88cf30b9a0d3c64d804103aa1de442188270eea213c3c5834b19b6018c645810b058633140f5820b04050b0e03181c506ea0d2401081fb05da0ba41708cf119c61cbc66641eb9916042c1a78c9b06960aa40068cbd036e0d4467985cd008207543bc8843104e1dd4427878100c60b0c16481eb0bd2080e1018cec83d707140068cbd036e1134132802701460d2464c836900c207aa226c00d197a06dc15d82e51e090b26645878b001a32f40db8ccd012a0b2412486230c4e33bc33d8cf08593333400682bb05a633c4196867b056d0b0e645810b069e326c1a58cdb03120aa40068cbd036e0d4467985cd008207543bd88350e9a1de442188270eea213c3c5878100c6187c16182c9199a092415d82d319e218ac15b832c8593187c0068cbd0b9a18b431e8cee858716c42cf800d197a01040e281b70012003c04a8123199a13e427e863319ce33c422c85ed003207ac1b4834882170d3c64d834b19b60624154800d197a06dc1a88cf30b9a01040ea877b106a1d3403181c5040a08ec110838319da33141a48019005e042c09184fd19ce13e42f4800d197a06dc2e6804103aa1ddc428881d08a611a430742bf8526098a154c063069e326c1a88cf30552003465e81b70b9a01040ea87791086209c10186e119d90aa634b800d197a06dc2e6804103aa1dec41a883d0d49080e0068cbd0b9a19fc3428f2880c707140068cbd036e30d46698063040a081c10a8cc519da0dd42fb8201003e008403a807304060d241a783510b4216bc34e8c9b19e61ce429780410b9a0754373877d0c3a202c234847d0f9e339c12dc43709fa1132101ccd3001a32f40318207198a08141ba81c5042a33b42fb820100de326401281fd057606dc1cc8343069e0d2c1a88c9b19b633cc02085cd040609f466681d504b61dd43bc85b9109e210c2e8878b0f721ca46774203836e09a404b824501271e3c421877903a9018e669806301260e6410182bb0586333415487ab001a32f42fd85f719e233b42e182be8587334c031809304060aec0068cbd05ea0ebc2828ce284070e641ba81c5001a32f415481fb040608a42fd8ced19e2170c15f8ccd075e0ecc66d8ce304fa0b2c27d42bf801a32f40db82690582189c123878f10861de40e742a98732003465e8015003e01bc64c834b19b60aa43ba8779109e210c3c587b90586333415f80970b750b0e0068cbd04fa0ecc67182c90e5233bc0768c8b053e02ea049c06306ea334c0e2800d197a06dc16180930c86210439c8c330d3633cc2e6834b039e336c3bb88510f2e3bd2619c093038a0dd44208265199a1ce416183490696008466d8203055217942fd877519e2213c313882d09f619646718713084521060e285a70b5e080c40ac0210691190e669806301260dd416181c50c862054010806f069232641a585af19b61ce41548775109e1e2c4208ccd05ea13ec671464399a6018c0498375058607140068cbd036e169c2fb873919da190c1a585c3199a073c66d84fb0eea338c42783010f163264420c097095d2056669806306ea0b0c3218ccd0f570e8c0068cbd04d20dd40e282a90eea213c3c584af012e3264760830119e2338c397c6271d69190e669806306ea0b0c0068cbd05ea338c1a5850599b609f427dc2a908561cba049c3750586071400f802701260d241a585a919b6080c1548775109e1e2c2578ccd05ee2052257c00d197a09f40db82490b76189c1ce8f1919e10b0e0e282bb05860f6600f8027040616a41a442c3857607141618203004201bc1a48c990b5e0afc25742c38576169c2fd826519e20b04666406399a60714662806305760b1477282c7058632646788ce3014618cc1d9826480c7334c031884f0eea0aa41d1c34b19b50aa60068cbd04fa0aa41a88cf2874317640068cbd006601140208ce7193610ec2828458855306dc2e681ce80c73314669832f038a003465e81b70f021e2c1a7834b06a2326c66d8cf3008209f40e687791086209c32183d9199a21041d1839d07420aa40068cbd036e01040e6877b106a20f42e68c3718663c8c12485950b3218a40f381e90d4a1aa403186c509f60db42b387ab10a62012791c00d197a17340db8009012a07a464585970bd21aa467684fd0ba2339c0298f228553003465e85cd19a609f415443d9801a32f40db8cd319b609f402081cd0ef2210c41385cd07b218cc3168f2887b3003465e81b719a6336c13e8041039a1de442187b91e56322c0768c990146098c13283d905713cae0068cbd036e334c13e8041039a1dec41a883d0ef2210c41385cd013a098c132829f1e520bfc64c806103d2165c35484fd017a014c6734f2999de33c4773c6210c79190e0068cbd036e334c13e8c9b008207343bc88430f7233141cc88410c863332420c78b0f02091c1228595001207a2321c3990766190c67147298732003465e81b71e0633341d983af0e52338a39cc00d197a099c134826319991cbe3bb88510f2e0c92395c77910861ee41ea45bb836e09a412244af84ca33321ecc2fb04c60a7c6718267053a322c66d818908560f621a9c68519d90aa67638cee80ab01d4100400d80aa087400642978e72210201fc183030200c2006c34d198a015411a8ced0bd2) (ReplayFast.packedGroup 6 0x25c030810b049907260318cd7013e33cc34c800d197a001c67182bb036e0b9417082e719323314678836b00c217b419a81db03d9027e0068cbd0392027c2e485c303970d4c67741c9800e338c15d806319ae003465e81b70b2a0314662836b055a33c417382f30396333464c8cef074a01840f6878310a21e3422c81c8855b018c66b800719c6188467782ad07360722156c2bb001a32f40db80c5198a16540318cd7000e338c1b58627199a0b9464c806103da1e0c428879f0b320cd2062c2e105da3cbc666409f800e338c15d806319ae003465e81b7013e03141b58cc505c20bb41758ccd19e232641d285e7012e33b4126878f0d0a210c677877904ea0ab2062c0c519e20bb466285e90cfe33b2062c597000e338c15d806319ae003465e81b70bda331417082eb199a32641d28097049a1e3c42187a10669027e04f8cef0396031467841cb800e338c15d806319ae003465e81b705ce0bb41798ccd198a3264161836b00c21e3c2fc81ec818b027c677800719c60aec0318cd7001a32f40db81cb10a21e341618ccd05ca0b8464c8cc500c20dac06281ec858706dc1d282751e05072e0038ce3057620bc0f5409f87421a14676809f03931c1c66d40c58f0a1c5c42188310cb1027e0038ce300c6335c0068cbd036e027c1388ccd05ca0b8464c8cc500c20dac105849d089a074a04fc06319ae003465e800719c60e6c15d81b703aa1dd442787810f16091c34b8ccd198a0b941b582c31931024e0f680090499001e15d800d197a06dc183809f199a001c133826904ea09c413981cb19a633bc66d8c8b05d20bbc1788cc5193233c404b86270bda0314126878f1086204c1ad806319ae003465e81b719e6024c34c859a818b003465e809f199a001c13a8cef04d2334c18382e9198a0bc467885ed0c4e0bbc64c809700c209cc645827119b6072c0e482670576018c66b81b70e0e33cc34c80930b3620643de87890e6e07b41988012812730d421b8ce700a6024a04fc307001a32f417182f519a6081c6624007860e003465e81b7000e210c3c780c519a6081c66283030602190a003c06319ae003465e81b70ef2204c1d6809f05d20bc46628cf10c4e17b40038cf3055a118c6774007836e1a6400381d4855b003465e81b70559027e1d687a10ef20c1c0068cbd036e334c1038cc506060c046788c990c821e543de882b013e3ca2156c3611df6326a04fc06319ae003465e81b7186a16c4679869903aa0014020803d0672326c645839f19b60ab404f45b1801a32f40db8463874207521d6c7a100c6335c0068cbd036e164c2e68cf3075a326c0878339073e0d6c66d43ad801a32f42e6836119e50c1e0068cbd036e0c1c66282e905ea0c0c1808cd3199a33c464c82690c821e3c42187790e510c1e0068cbd075a33342318cef04ea0c1a231c5b108c6336a2d8c3ad199a003465e8271060d118e3978307875a33340068cbd0e5216c43ba8c99109e0c1c2318cf08e5f0eb4666806319ae003465e81b704d2334c17782f1193233c431385ed1de61e043c1884f10a21dd4408870719e6173434c81d3000f001c2cd43ad80c6335c0068cbd03860b8c17e8cd319e217b47968781109e1dd4394827f04fa0a046458cdb19de0eb434e4729801a32f40db81cd039e00cc02280410b9a339c64d8edf19e51a76316809d053e098a34dc0a70ae903161788f2f01890f660e283d8818b003465e81b705760bbc124809719310306060801701891a5e15d82e108b233321bfc1c50d3a0dfc40a820088c7189c231464399e23264320c62705ae025c124460f85d617dc1128f108b63018416881b70b6207a42c78595039e0e8c23e45b1836e1e043c1884f10a21dd43c681cf0b2211f2282c51d0a3e3ba227dc8350f7511f604b82d10491118e16985ed0e95080e051820288b3003465e8271036e1cbc1228cf1012e0bcc64c43af8c421902085c59503d9018e031833b0215027e0278093813e030a031c10b001a32f40318cef01260a2c13a8ef68127003465e83af0082024a1d7c00d197a0d4467985cd02160e640db81d50ef2210c3dc8459199a0ebc1d98cdb19c610b41ea44598ef2210c413806319de003465e835119e6173476343a385421dd216fc80b0f9d080e172826081270d3c64d406382160e640318203052a33341538c8b012a003465e803d04ce024a101c10b00c607140068cbd04060ebc1d9862d19b6338c1d18261013a028c6458c99051219ec6788ecf05be1c5c58f43a382160ebc66d83b300c60b8417383a3198911367838774874733c4671800d197a1a141948ced1d9e082c21682bf8e2e2c02101c00d197a333410182710745080e15f8033002a3334085839900c607140068cbd036e1a1433d8ced19e211343138775109e1e2c12382bb05a6080a15fc34b057d11360068cbd05b3170c164c1b703a90afe031810b199a0e640628c8b012a003465e803d19b609c4049c1b70cf633c415f86270126092a15fc00d197a170c1a942a988c6126a101ccc5044207ea0f5c7170cb1042e03181c5001a32f41a58cdb02160a24138828b19163334677809d0c5a0afa085c00d197a0d4467985cd069e326c020834b19b6018c0e281b703aa1dd442787810f160aa408581eb06920da41b9837519c633141018ccd0526027415f825d05b218cc1728cf11932))) (q (q (ReplayFast.packedGroup 6 0x1462418c6d30dae16e2417c4e9105b151c2c2482b90b2209e41c87ec903302040ab48158d7e1c2a3fac7f503aa152c1cb47f595be2b8c50387f514fe3afc3b788390fda1e462c087908feb07543fa81b3072d204e08e8154902307543928aec8feb281c56f85890a62151c2a5853f15ca264c575813709d615e408e81550ea6214c3f9850108862b9a3e7c6490f771af438447b983aa2bb43928ae28f5b04ac28547ab89ea15d23d1c08102a51e7e32286f50e11024e27880928ee71f243b9479d90921eb23c0c8490ea91b2e36786cb0b7107561c3878114fe281c5718adf1d7e1dbc41c87ed03aa2bbc2bf85490f23161426c84e709d22b9c5748ae50942034422e84c08f030e1c17881b30a920754577878115bd1e361e487878dee1c2a3c0c993026e1b24503857f0b0a13a42738ae701822b940478ae90d6702cc29d808108ba30b40ab85190ea2215c3fd41d583aa2b8a30bc6fb0df216e2283c4f50df21a821b9c4f10a150a763e3829d03390b0e278850683ab1bc43c088d911ae1adc36685490dd2281c1618a7f0d660754575878709e21c6c2f886cd0cba19ac30b85b908420dcc350478191b2235c35b86cd0a921ba450382c314fe1acc0ea8aeb0f0e05c42c086fd0822105438d8adf15ba194475c876f10721fb430d866915ca2ba422e80d7098e128457346b387920f3457086fd0d6507563c0857902e207540c78adf0ebe0e3442989930ea61e2e09a853702a91e0608e878085870b0c3c0c39313250b0e503878115d61e2c46c88d70d6e1b342a486e909e2142c283834f0baa1a84161478b91b2235c35b86cd0a921ba427886f90a0e1754161478789e21c7439086fb0df217c428385d50b711e063668537023a1e043af88530ea6055409b8adf0f0b107434b4781823a15e4378871d082e2b843bcc177079a063a3a5c18f0e73079c3a941d182e204d40e8819a8e63216c0aa472f883e02463358720811f023c00a80908e571bc438546b38e3619dc38846758ce219d42dc46ad8d9a1ab435986f10c150ba608e84eb05d11ca619d83bc8d3b1b3434bc6f10e39190e19d83c08c171c6c2fcc65d0cc616e22e4c1b30b110cce29b84eb066516ee40687c68b6318b4130459790ae21522c7c40f02923aea257c1f707011276577801188220042231c461093511662c083e902f2066a1d6c0b3010231f21d0c7f306d7214c3ea435390921fd2199c50302aa0cc63f988530ea50c1e3f988530ed50bc62a4858885d3140c3fa88490ec2063a161c6cd0c2216e437d865d0e350ab635686b30b710a76406877083cf214c3af41e58ed2215c3df41d582e23afc0e8c18f02171da442b875c813f04f475d40938a86142a031c04503a1015629e8156806717fc2fe852e80231bf4007c6d90e39002e2df86e10c15001e0e085ff00a900162d985a700d607fa001c09319a6003465e8003050233bc1348ccd04fa336c0e1827f19160f7434e4003813e024c669800719c60aec0318cd7001a32f40db800b198a000c67682150b861ca43ba8777109e21443c5879d101e1e5c00283390022003c08785bb1936333417c82f719e232642f380ed0b360c946458621085602740278cef19b60a7405d40058126334c0068cbd000633b410a87290eee21443cb8775109e20b43ce878b0016331404f800719c60aec0318cd7036e16642cb8247199a0be46788659064a0fc43a782ad1935000e0498cd303ca001c671810b19b610ac04f806319ae003465e81e71936000c00283d50f6e213c3c582ac800b06dc2c885990009000e0498cd303ca042c66d800b198a0aec0068cbd036e1e8c41a8791055a16440ea8033000600f42578c8b199a027405d82f9053e33c43108cee855b002c662809f0126334c15d800d197a06dc1238ccd05ee32640768c8b009e07b604e80bc83cf079404f800719c60aec0318cd7001a32f40db8041021e3bec0ea8cef0b1e16442c983390f4620d4419867703d633c20f2c00719c6024c669810b19b610ac04f872a83b7094c2dc410b813e018c66b800d197a06dc1ad8cf30b9a1a641ac8c9b0082043c08541cb813a02ea005c09319a6003465e820700c6335c0038ce306d6027c15d81b70e521dd442787810f3a07940058332839314ac24a410b83aa0ce4062cf250ee900160ea80050671027e0038ce300c6335c1d28ccd013e0bdc04980c50e62334a062c093000e338c0318cd7074a33340e183990d3a027c17c8690813f001c671806319ae0e9466681c30732024c66982bb001a32f40db8cc506d6081c04f8c9905fe33c42f681e70f02213c3ba80c519161a7467782810e5103160068cbd040e09fc394409f8126334c0068cbd198a081c0318cd7000e338c1b583a5199a0e6415d81b7018e018418881e50c661e0442787750e52070c0068cbd04fe1ce404e8c8a8127001c67182bb00c6335c0068cbd036e027c679869901260e941cd8ccd19b60b9417082e719323314678806106d617b40f6878310a21e7c19b810f06b2326a049c06319ae027c6798699001a32f42e682bb036e07246668093198a0bb417580c519e2326404b824d0f1e210c3bc87a110260ce4002801103aa166c13a85e70395024e0e48ccd00c6335c04f8cf30d32003465e800719c60aec0db836b066a1e8c41a87870f22042c64c82f319e2189c2f680928217) (ReplayFast.packedGroup 6 0x2cbc06083230af612840598c2d19060424340873f0e861d146478857109220e438b871510061d543e2856702a2061c21945bb8ee216ec219476983c21944185475f87260a763b4854705391d6e6788432853b07542d885410ed21d7c378851f0e3619a4335871d07c614c42a5853f0eb605dc1e688ed053a269c04287e713162d724d3cb49168e2a242bc811d0afa07424c5c7e7151e2c6c5ab80d71d950a764ce89a713160c642be829c8eb719a44cf8b2d16662cc4042811d08ba2cbc0a884db08861d6c23b87c90fb51d7e2a3875e8ecf1f243b3475f8a961d7c29f8a870e4a26ac5a58a0716b92a1e4d68b4d16be281e04287e78af204740a887390ef11da6417876919ae1da43f388ed8de2326a3f3c1d50b6215043b4875f0b0a023c06087e716a626ac5b0832300fe02cc1f58c83190e0cb420c83968fcf030439289ad169a2bbc0428607064632343448c828f4319142dc4769905e15042d881d50ed22cb42c2899302ee0f342738a89168e16041f48a068ed31f9c2a085b103aa16144c984e715c216040b88769166a2d645a983e919991da60b8858109b223b436c83230f423ae43b48857169d1e863d08b2291db1bc438e871b0cd60e14210429d81ae0a72474c6f110bf107c3f647e78a821f9c5a5872516991f9e0ea85b10a821d7c0bb8585132613642738ae10b020fa4677872516b60c8c3d0c0d11d211d7e59a8725166d1c9e42187a08c0b1d843c081508a8315042a4858509b21d7c4d086df0b622cac0bb88e911da075441784e71672023c59e8b3b018214ec042857d0af602cc2508c2d0e4e217c41a88290c0a159c37586ef16861b34356871b0cfa1ba2302c4a108ba15f4402880310a6215c3ea87e90fba11e425f84b70c0a3b9a3afc3930a8307545a087e70ebe2d0c3788541150e326e00783968ebf16c45a087e7165605dc2bf86ef134207544178b39010a023c3af8c9b09ce1f4c59e8b3b0182215c2bd84a10166200c61685668ebf161429f8b3f0af204740a8875310a61d7c0c680b316751f9e4c98a8716821f9c0ea4e9181063a42763c35b0e113b0630186e28f2315143c8400f883a003a75bca7f0fa533162758500909702cc0c845b18b62065c6628759198a16c40cb86f719ae14fc42583dd0e161a8c75b8011072d3ade4d688d916bd212e2d88197198a335c29f8cc50b62212c37b83dd0e161a8c39289ab11b22d7275ac11d066533ce0418108998b268c6624cf183ce1f02662c54b0b0a33c426c85b1109616040ea882f09ce33cc5a58b5916a60c8c068845d094233144084cf3818220bc2d8884b032e07541918cf3169a2d1c5a28c3301a202cc19680e719f933ce1918083169e215c3b48ebf19e60344748c7f5020e1f5c424874299e72d6c0088b22969f020c3e9873f0fea04240598b4e99e316c442581d507ee16140b8858109ce1c94677cb5916a6333619180d1033a3bc44084a078646034414ec29d0865212e2d881970dee0754666854116821d660da82f08a83268409a81710b02065c29e85410ea21d4c3ac885710a620343b4875f1096066c1f189a10a7a335c28f853f0e3a2cfc5a18579023a281c676c3c9031d335e0da858899a7117423c4ccd8b6207542a5858509b2160441784e716722cf459d808301a2117425080b3020233162608cbd94fe1cfa56fc57b15bd1f9e2a5858509b2160441784e719362ce459e8b3b0fa6034422e84a110ae1f9a64dc82f09ce2ce43fa8b3c9933110c7484c378eda30d63ce837090171e94399c01310161cca619c6f718651e4635f8790986710543f64b2180fe055a577c0b316a92bb60598b2095d716042048eb68a8304d42a04ae98b02101475b45b1934616c2572c57b016604240ca8ae383ce1d02546c7d90ead16c62d88a91150e075457081b5151a162a570ca91150e07542a58585151b0c8c26c882f09ce2a245468a8b01061fd405987db02121d263e487488b63268c2d84add8f021d0a3f3c7e7098129fe42b87e693471bdc1ee86b70e1516c60bf89930b620e5c321c6f707ba190a2d8c993081e0e5a287c07f0106268a0acc1c30b6105460ac850f02a1281e361870b0d4620bc37186071671264e0d9883c8aaf15942ab818e90271e043e1450b89e2142a408c0b309ba04123fac6070a72020c22e84df08f11b3e18c83ed0865184636786110dd11fb6335871e8a8305540ab8119023a021459f8b3909e21afc2a047b986460752285c6b50a151eb629b88128f2313c43d6478d8d6e1ba2049c6b7012507565038ae30fea1ee453f81d515c220441f48aef0db21bc438d871d08362b7432881710b021e341e4882f0cd22b94574845d01ae06743b4876f10ae20e43ae87ed0f22131c29f854b0aaa2bac4c9811d031d1ee657187f510222bbc3c2c6d90f0907560ea8ae28f1b281c619899315c61fd43dc8aef0db21bc4576871d0a7e1074575878d14fd30ce2a58aed8fea1ee457786d90de2161438d86790e192b9e2bd80b30eaa3b5c0c64adf8166063246cc579023a04d419948d78db21a5a24ec4f10d7e142a0eac7f503aa2bb4392849c8f1b04d40b881d515da14f42bc811d02aa0ccc3a887530d46215c42987690ebe11640c7878d15c1211676e88448f63214c3d8485589d6110c27f47a990ae1ea241ec54b0b1119c63388830906711743fdc8570ff6)) (q (ReplayFast.packedGroup 6 0x1d943d94f6f80fe05427b6c8530ed93dae2a6861b09253da600b80889ecf1ef43ae44cd814600c203cc4cd00f2004a7b2c6870b093d8e273866d0d253d8678684c4934b1a5c38f86d3140e26942fc4f5f813a09827aeca070c153d6e0268f169eb310fc2ba4f5781ae06627aac083020d3d4e0fa80309ea31014067819e9e9f0ffc0ce464382fe190a7a6c62b0b71268606889a109853d2e068810091d703440cc467382f223aa337c6730cde16e27a4c6c50dc53d1e38d871d0ca20f8c79e84c495d705c45754f4594fe13020cdc1710335119e233852e9e8703447754edf89fe3b7c25c4f418aee3b5476f84fe9a3b110c68e4f3f8f7a1f7279ec7ef0ee6067279dc75d1dde29fc59dcb3b03313ce6777819c9e6f0e540c34f358bbe114222ac64908a93cc637e8722940f19245034f2f89421ef2795c05308a52d062ef8456967f03440ce4b3d88ba2d3a06ec1b101b3036406e8030943b1bdc1ee870e8d431bc4366871a868f0d1c350449d943a12740c345e38bc63c5a24ec38f09392cee28a84c096730fec0bc8b329343158c0cc449d9342127450e8b41105e2ce42c4858b010214fc26c84e7167e2cec59e85790166110c1b54d0b810205425a0c49d134214f41788b409937110425948eb88061e82473c781106d11e622e80d108f220da3cdcc9b0a0511e63af84788a83151c2c4449d8a8208144d088eb11ce342c26c8f2b1672020429d8a1d0b06139c59d8b3d016615ec1b58443088e2cfc24e81510ea61d5c0f38745031a05cc3cd4f2d888204642844ef99df211da795c4e91a1507ce0f986db0c011e6e0808109019a032406983250e661e6a794c4b71e471f8c3b14f1980ce0222788c6fd0e393c36413876e9a1726844178b59167e2cec50e80c1023a02cc6854f058ac612ca781c6d5067e1a82685cb3f1676268459c808109c2110c6458d0b1aee012422944a5894a197c2674f01877615d277dc17f036111ee23d83a1874213fa19ec145067920de3b687eb106d3be628a81568c5f145423b44cb8c5e132c2544ef78c220a743854ef5826e055a775c45d098120e6026845281870264061414b829620e2774c5490b093b9e28e85849dcb04d40b881989dc720ac25f4edf8fc61fda76dc53f0b113b5e0d4817f08450cf619e81169d9b177c22a4ecb8a92163275cc4a109813a462b184c099e3170c7594cef8de21c7a24ec11909392a3e2bd811d151d200e3998802999b175422a4c9b8662054a5adc1ef06212d6629f858496af1bc438d4a87950e1c6a5a7c4a1097d2d1e1618373025a11525a2c05708a92a3e2218cc50ff21cec3d64857826e1eb2429c7810f59214631d868c909f1754228484988c2124a2a0c5411439211e024804d0a11210e036852e9073051401848378afa2a3a41ac4df1d2107462c081d085d315e4174482189d63b6a40bc5e703d5018e2e78062901f070c786447d837211f2243c20d090d1d3e0de874e901b0844775480983763c0a3e4c1b313f106762c0819c866f06f419b4335837a0cd219cc1bd067107a60dc81e8849306ec124424583760912125c1bb0495091e0dd8246849b06ec126444b886e112a0e7c1b7039d13062be84c08a0713ac28144ff89d613fa0d0c581034106662c08198833f16040cf47198afe1c62263c57d098d13162be84c4897f15f425f44c38afa130a0e9c1b703a507360db81cc8f6b1f243da4747901a1d1a3b2c80d0ec91cb6421872c8eef21443bb47e390721f8a3a2c8390e891cde42487368fff212442347fd90a61ff23efc8530fbd1ef642b87fe8f5f215c3d7445f8f7a117a403c7bd106d20163de88208e9b20d43a6459b909e203c2cd4803902e166a2b3c8090acd200640385668fff200c2b347fd900a159a28cc7ff0a311f4640085188e6f1ff428c445f8fa2117a009c73700251cb63968012968706ec7804b338272066e2c0819a9663160475c47ed8de21fb21bfc5fd06fd113e021844e8c8306ec32042038386080a597c1c11e212cb60e18ee29657070c76644518876114222bc43b08ad1a8627a86a08763070c1d8411789ee045a0efc1bf03bd08060e0820084bb070c12e41ff838207fa0fec1c103f907ee0e081fa8a1313c4284450d89e21432254c43f0951114e21d845288ab10ec22a4467887a119a132c1c304c9097e0e1825e84c7070c1314261838609821a4c1c50691141e36985068c1f07043074b2383863be205cc29101712bbe0a4841903612b862218476951f06642b184c09513011c0434a878d761abc2fc4a078c8a20c24d3c649134b1af4388498b8d9a1cba476c4810a5d21162a684e90b191fce3f988530ea605423f2c80d0fc90dae22e8ed508ee0dac3ef47d7908a1b8a3a5c74b02a1027e0d9809e8f43160409a819a8ee315e408e8778853b1bd437985b8830f061c2a4829c8ebf21243eb450189d604743bc8ed90a01061e14e81870d9a1e3414e81870de21d56366871b0cee1adc3844187905e061a2d8c137064601fc287c4331026055a285c6490f41061e14e854103aa1d7c0c383cd0a1e2d344d68a87010a142c04780c115de0d64642450f8a820fac2a081d5053a161426c8387079a0c8c28784330f861f1442488390eaa1d1408480b315da26945a281370a76055a0c3c5410ebe07542d88b37133e2cb42bf80850b0a1364273808f1662) (ReplayFast.packedGroup 6 0x41c62f082a3206941be36c8720a0db18b412f506b8de21c32660c2b10dea3302185c24f06153b7e31d8ede8f430ffc3d04f5386223d4c1875069940e1c32300c1f70c01419e111806b011541961de83750615418e067819c8487090c1d44847908e05b2800c3ef07d22e92554d00115522ada231c54709c6118a42dc4a101a2066478684c080ab0fa409a87a110b60152830c41b11ad3a667218f851ce13a0636286c3175d39ce7398e811d320e7c74d4e73a0c239f41cd8e72a0c30e941ce8e96a0bf10f4279852e827704ec08b4fbd84da3ef2554c3e915514176378866b0e3522be27585770ff922b645688af0061416e44c889700610e861d084749fff104c7d34fc588263aea2c3c54709c6161a7cac3eb07ca291a7bec5771ef92aa61f283eb1551212e2bd884a9f1f14f45904f498a7a3d220fcc1c103f13e1e1f88ffe839f170c0e74f8584d23e1a7a8cf8f1f09117e09c8f50887310e422f4cb58bf63f120a6c0690299190e04e8cb4881f14f47ca41b7881e190a031c1b700c5416629f8508997f1bdc1ee881480e332fc5ac84e900e1132e2ba80a5814a132a7e8c17f0351390635b87109c5b14fc1614cc7845e077a243c5730e1906560ca8e41090e38b41098cc69a8f3f446a35057838e3efc1458fcc876b0ed42ba4d7b89c23b7a684c0b31a11050636c8140967f100c59f4d799af61b846bc4e5f8c9a0f843884e41832a335472082091cbd3dae21d843d1ed541561189036a0a71544279843d0da205060a0852ea0a310ec7ef504f8eb61dc2826c933088624ea424c95d12a2110c4b744e589ca2122825c6510c061a32545c0b101662a2a174c53705d1412606880cf16313f9605186331fc9411e02990458bb63c5a821c6670cc216e27bbc09d1eed41060e281c3078920360dc880c818b031419c503f867610a281ec3c306960f1a81dc06b010d3f260288fc8a073167c0ef50378bae40d602881dea0670bbc07342478c4e091a818c377205f17dc0fe502d8d320ce2815c9a308491e860bc87a0a053175c11b90278096077a80cc22b203140965148725144d408e2fd8200a043123c04541f98b5607e4018501f8bee08027a9c2511ea5407655f844315713fee7fd8ac2a037100c5ce50198bee405e0358200a02b1d7c66950138bf607f2808c06f03f5403e2058bcea01b03445be4ec5897a3b12805c06b03fd402603581faa00f17dc0ff500586be1c2a1dfc3bf0e310b7622682dca007173434c86a4a0030fdc1f883eb15413ffe20483fd15553ff602f8fee9ff70fec5e74ff98bf607fa19ac69906693fde239860c9feb3c2431e4ff38c4e09227f8c5e70c190b7603082dd1fdf17b40f44fed81462caa7f5c06701c51c3e2fd8b2e82b70d7c387408d8a9a1544046414d82b605327f4c0a305ee098214ac62d052a080a7f3c5e70b863eac01e8eb29fcb0bfc1304fe392ae25540184fe1808e3eda7efc5430d6a0b0a7eec66508ca133a7edc4890baa013422b4f4b89ba3d2a7ecc5031db22b7a76fc5331dbd3c6e2de8f1a9e4f354471d828d1d19330612f8265013a0ae265ac2991e4d177e2ed85df0e2106560ca8215041e086465a4195832a085c1058cc0832b065465c4d5f9c8a0a246af4fd79fae39ec72682691d153f5e7eb826b04fa38d27ebce4104e239ba7eacfd31c9a35a413f8e8a9fa73f4c6ac827d1a613f4e14482831c813f467e78e4b04e6359a7e7c27704e234ba6a3ce791a8e0a247194fbf9f9e3efc6a082751a513efe13d8fbe9f9f35ac72782731cf93f367e68277051238da7e6cd4b04e234ca0e7c20b039d02860d180a101c13f2e0c285749f9317740ef4fc786be1c42576caed14353f1617c81fc9f8702cc0844fc19c96359c13f8e889f7f0a347184f739ee61daa7dec2871d013bb635d8eed058538a63a981e703150ec65918633076215d22acc63304bd06561088e28832715ec05b81928317062c2ac81949f77124c11e84949f73014c7dbc09901790dbe0dc81bd06dd3ed63b788270eda1604068845d0e6e156e2ad84c082ab14f40aa46178cd61c8438f851f0dae14241b985df0c2d3ece00a80bc9f6302cc27081008a571354269852b1dc715c40d84ee18dee15d20d6c6f10e1a06b4385404f809e014c2844a878cae11742508ee30e3106b63788a07150d051e7d281af035a051c7704faf90621c827d6c09901c919c638e86710e3d3eae30688050efd3b063518ec09f5337b46f7839f1bb93e9e0bf81ac9f4b05ec0a181aa9f47011c05e4fa18942130a7cfc0b3088634227cec6f71f3719343864f99849e0ef27cbc6f707813dee09b8f7a9a0f02cc6834731823a14dc0b887309f2b14d429c89d89f271b143618a468a331f6428c47d78a6a1f5c2814eb58af204dc75a4f9182e21e8277ac53d01023bd27b0c0d71ec2068276fc57708863b7a398c1390e622cca7c6c6fb0e453e2e7c58f8f1f1a399c1448d3c9f1f09a413f827d1a813e3613882731aa13e2e7c28e3b1a4e09dc7174f859f0a34941418e309f1309a4140827d1cf93e1e13882751d193e16136826b1a510536089814c9f0719341584f81826a1cc43d045f38bea17cc2974f7f826e05527bec44319893dee09a8aa69ef3139c2c54f77853e05627baccf7192603dc6c64f5b9eb6124a7b9c1e703213dc6328868c9edb04d47b686728f67)))) (q (q (ReplayFast.packedGroup 6 0x2048728b189f0b20f4873899c9c77004487c85590e3538c67188f891f0a399a718ce3b1c9e09bc718511382fa06a223dc4e1088611ea888c1b31e2540ce0d39032a1eb0594024823920e93f4609e81b31fa1421e22e853d0fa21cec40c50078de21cac38689a70d623d72112c225200d3d8622e8f609da305dc1e782428f2705fc3c944c78ed61dbc3fe88270a22131a2b2c1ef061915762c0845d01ae157454345258b021fac3f787370ee61592265c4171e221c7c296852509963bea3dac3e1210d1e4e2098ed08e6701d40ff46ad9dd21bc4366907f0d5a1c22086c83116ad035637b83df0e1902be1f484a10af605c42c087bd0ace1ff43ae87730f6a1fa40c887791eaa11641d48b3d007602bc08680d50c821ccc3c94f338c9a43d25b1c5490d9a1ba22ccc3cd16c51646799847c818b16442cc80c505912c0e17b85f7165d1aae2e586aa8bc7178c03f8b028bc7178c4ec444b895a11bc2254f138a961632355c4fd04b63c4c355510f89fa096c78986a698af14841bc90a88e4f315c29743a5a21a38241cd83a51bc1164e3c78efd0e4e164a886c39b073e378a78fc6991e3d42a6003820100e614ba244c48921510b7616e81d2a217007c00b808aa2130a6c814510781de34527e6c01f002e021a7dfcfbf1f9a0a3c13c8d24a20b05ac248808e8243043c09043378d320cda881c7890f2a00260f4800904913ee67dc8fe10929436e2b981b0a153175430e48198a7620620bdc17b03511fce3f988409fef29fc777817121b53c2e2bd83731c5a046422090a90315211e08784fd0d32048478586a88a8b028c132425d81460972094c5450252211a0d0c17902720fec0d045bd8b7a17a47fb510184723c9e0b380869b4b3c9c6d250ff8132021c018899902f604ea31ac63504c50b1603082c503d13c9e87f8f2704fa09fc6b54f27a1fe356c1448f26a1ff0a2c14682811aa1369687f8da51a4e0a3c7934da5850a369287fce431a660a0c72750fd9c4a0b346cb44678066119a87dc6c906e143e631a825ea1ef0c9c821868ca1eb0f8472050f394fe3bbc59d50f18942137406984c321df32f440850ed8de21c22839d07313c53b5e0d9813d1dae43b22b2c55f034115762b2855d01d20682876c13d036606ba875c6fd0e3543a61bb90e8901309e440450e9860208740fd50e78a7a2c5c2c4882f0a7e2c547bc8b1b08862c642bb808121cb0dac0598a18a10b194484246378c6e0982871cb1b20f304747c04f7d823a07427aac17907d206724d0ca7f1dde2682554c3231ea91b568008aa8814b15c405243478daa0d1a420c5331ef90f6631b907887670df417a83b307b221041324fd98af23f627dac4df1f692a1e26d8a8688f714cc23d4a8f8a6e2a3a3cdc5370f350dae26d836aa12f03440678b92833303440cc84c29b4b0a1c6944b0381022c0a582c0811609340e68180f71b49166e2cd86a49d2329fc77780d10a2b067c0ce85151d21186606790968c27186430943ff87fe2e72870cb5503ae2c2a86fc31b020d184e30985b89eb313cc7ac50dd864204127a7c13502a91ee619087b8934303444d0851509891eae0bc8f4e8e0316e438087aaa1b7128459dc0d116753d3e0678f4e868b0d1408b50d987c20ad286bc40502e22cca2fcc5070bf143561cf8de696c70f3c24e44af881a12ba281c11d0a0522be1e790b6895712ac457482987de2d8a27dc4fb1051434e4038788a1a30fbc1fb8a46a19f04e41f7819ea19b0a1425b500187ee4002865c6bf06e542b619d90aca193162428f8696a18f08347fe50c5838a070c1de4f178bbe3c5a861c3d1216d430622e84db08ed30de1878ae980de08020f1c139080a2ba40f18c36951b2a3466941998fde1dcc0cc50bf89da13bc223c44710052e0e1ff8b829937128464d4ec9826a3b240cc50bd80ce00c285dc0b30886208285cc5550321166e2cd883aa16f15ec05b8190a073014404e829920720982847d08f033942d618e810696c70fcc5b150b38fb21d8a2c9c3390b260b2259fc179167d42c62e782c8a15f02c40c850ad881a3e62855c06f01c13e661ed8f98a10b110c8428b3c809f013c05e4b3d89b62cf2854c4a11e4612ca79ccf390f7d3cee06884a11e760642853c0b31e52212a84ac45d1e61406e204901aa10b421484a50a588864252851c7490ff1425629a857709fd3cc606884a12129104636c84111e6111462ed84508e3b1bc482e84210e39428635e86b10b71134e33684e709a5427e2738b589e7b05e41f480d11e7a3d0a84ac19f1e1a425284ec3c3213718dc254509989ba3b5284bc31d0209425626e84c09e8713842508f4286e714fc1b9509383ae0e5a848c4e102111abe14e86ae9eb7138c23085471eb6118a847cef10209141633484e71ef214142c2508d8db21c6a405c80b066d422e25088aea07f0f1481f83c2a0d31bc4834905ca1131af43588674a10f1bc47cd46af8e1a1c2c3578ebca10b209c3fb4b4f894229fc3de8511169d420e04281568dbb00cc10045b58b5616d436e905ea103005405f499980ce03822f1c0831331016602c85e2a0ff19e438d507d8bbe114256ecadd020d0eae0dd81bd075541ee0fd81fd00e600ca83cc0a904c933363168262897306fc0e182ae896b12d42aa84b88907120c666507795ba040283ac067010d41ce4f6844313b9) (q (ReplayFast.packedGroup 6 0x1cc451447cd832e0e3c41f42ed871e12744d587cd16c21bc420a8b3505da205640a8c0f86b2432a41fd05d0fa7147c66b47cd87062c9c1c789ab032e12743898425197e2d743988a2685db2d740e88a26824313a440c8b4a81770bb47fc4039817600e413d826f04f2307431d82670242303c70587d31bdd04861ab81208ef314bc1bd86dc8d4f179c306881b1e0e0b4c40640bb81760d5c35346ab86ee404a353cc1d007209ec25f8d0e8243030468740bb807209bc13c8c1d0c76303c6f7822d0c7630746078779007209e41378def0b8e099c81b90711c1e38541ae8db700860d346ff8699017611a4370910e81771b8434c804309fa171c05d86a708e220fc653863f0242053c04740bb80861aaa01ccc1d0c76099c6df803908d202ec6f28cc70ef237841428ddd045a1f341ae8db2998f30741ab8dbe8f9b010c3e6425b8086096a05dcc1d1b7e099c77f822d1e3d00e660e8dbf1e8a08b460e8dbf0c76099c01c8de7206e331a01ccc1d1b7e0d7405d8ca1183a36fc1338eff1bca11c401c8f450c7636cc66387cd9dfe37942e390711bd613f412d87cd1e1e1aa434c834d1bbd3d1660e8f1f1b7d02ee60e8dbf01763c7e6ee828506ae378205dcc1d1b7e099c025863b045e02ec663c3570ef101a6034815f010d02ee88580ba990f043c8164c1d84ea0a3425f8d128ef31de468c8d1304f2348a607cdbf1b9a09e46e24b8f81823462304c04b198d16fe2df86e10c1114a629486e8961702d40588980959f02c405a8a708fa708b477f47798ef237a413b8e108ef30a3c13d8de08ac312fc2aac5550ef20d5c2b047798ef2344c1348d0e8ef309fc1368dbe8ac31584141826d1bc1158668c826b1a25155625f8ddd1a2a09cc6e0827706ae37ba25fc267018111de27e8043021e3c7a06aca7302aa2b3c0b8847713c6152c2c2882f097e13642738c0f183a034422e851516aa193406a8bdf07d23d54748807d0ede1f4c3ae87b1104e1fd42608b0b0ac2155419583a90322090405690e105651456068817101620c84082873f0e8243cc0f390b8897f0f447ce447782aa2b3c0b8853d0ef23d3c7c0875307de0fcc1f481e717762e3c5ef90ad16aa0f440c78579197e30820aac4bf16aa264c4f18a730ef2055423b80b103161d843c08514897f264c4f18a730ef2055423b853d190e2e3c3c98bdf02ee20bc3268327181e02040a887e70e961d443ab8c210aaa29fc3ec909f16b2307426c845d097e412c6694c8782aa0f9c5888bde88ef0f441e6911516aa2f7c5dd879307da2e3a0aac99313c629cc3bc8155171e14f44178c0f010205443a981e7190e11dc21880fb03151de608e90fe88ef278c4178c0f010229cc643843106422d543c98bdf0ee2308484f8c1d08ba11dc07690ef02a21de43a885551e8911de35f8476990f278c607808114e642d45ef879308262d5406080b1190e354c11c808ea16b0f343b8843318421f0c3c090ef02a105564c989e314e60c7488b87c10f8a079c3a2815517be1dc46108b5909b2139c2748c1d181e034c04090b482ab264c4f18a73063a445c3e1878102aa04dc0db8bba8a2b14540a8511794e60c542198f9d96aa0f241e68f9d17bd44561e681b717bd05563d6815521ff3084877c119219514560408514a1cf204c2194515905e303a121c3cb048501f63f4876b0a2901e603e80788e630fbc39841d18af204741f483cd03a1439604084df020142ce1f485bb1671418e22e84df09894126033804721fd3c0e209809e9e031bcc781447786e638b408c8441031642cc23b4b17862e2c5a18ac3d1062a10ca662c11d19890ee61dc8f008a0715e42814fd98c0a062a7c2c11d0a6e3f627a5c0b31fee1cfc7a54f67808e022479dc01f017906362bc811d03193cde26f8eea9e2315ec05990989de715fc2bc84eb02ee1dc43778f669de302043f341638d6a058a70fc4690886138468f8f2b1c3d33ce18f8cf29d97033c318c40b033918663188ef10c312c6e0b880b309ba3cea58ccff70eb92c5e05881088c630fcc83144a98c6212a23a3c7470f8d214e42987608b2b100432b86ef0e3100262f6862705a6002223ecf0705423bcc2ca847c962b05c40688ec89627128487784c09623193406a469d882e1a720b1cedb02c60dca0fdc06f05ee07ea550cb230c5a1a6c131478787ba1e1a048c3e301223c44414409b813602f254ac3ef07d22e8a541c02300520392421cd1501d6328a414c82910862a841f38a9490870f941f68a96827f04fc421482987d220a250cc20102be00ca4cec27b1c5d23860e081c30619237e5b88a9907f62d923cdc79b133a237c58f8ecb143206cc54181710a961bc42c284d909d2139c58b8b151632412422e8f4710b61b6409c8b1091bf127450c87251e6e2c723cdca1911be2c743cd8137070e2c423cdc8df163a3ba446f8b1d0a9213644178b150a7602042738b17163215ec05986c106d62c6c2208fde8d8311742be853b09d604742bc879b02a61a8c3a887570ff61f643608cd30c061ba246fc8e111be12743928b1f1f0a2c4c871c3dd200d3e1650c849d105e2c541e681771f0a2c4458b884b0e723bd23b3c4eb0ee21d9c3e84f85893a1c9458f86f10a7a053c36c800f0d2e2a0c66b83e30a7e438a765cb17107a267476d854116362c5429b857708863e1458e8ecb09ce) (ReplayFast.packedGroup 6 0x34c63d441d883a003c0a490da92a7034c86f4907860a0392465ce09221a3802235c43b02320474235896e9157048482b8fbe8dc710ec45545678ae61c220d0c6e30282254c0d088cb118906868298907073215f421d819702f203440d087731fbe22840c2893b0dd613ac2bc8567094224ca4a9c6e31266414449d887b114220844a3c82f125d220e13183088dc71b8c0a08393110524de2be84a10af6212c05980bd0eba30e43de48838a864144433887f10fa220c1e681771096110c487c7630fc63c42465c1b305e122ae7ef88cc91033ccc09047d989be2b72371c1410a1a41442a48f390a8616d435c86d19292141c48446b98da204dc35c46d19222208448546b982ee0f3400e802f005600944298fe31096181639c88188b6b0074017802b004a416c45688a9114a04dc29b88190102110c3ab87d92181150e2748f6a8a1b053c3ac44ff8dee3d2a235c5430d7214320a0c8ab126e0504440843f09e63c7c417894708d6259439289670de215d40b789530102181456f446b905e251c0a088810876007401580251fbe25844a980bd011202cc22180811911050649b843b003a00ac0a0896708d6232c1fb88ab0e4a259441790531fbe251c4a980bd12c202cc221902b1ae111ae0a089670a9604f482f846b121e1b444b28725126d11ae0a081b30a9604f41b482f10b6905062a585c9087605044b0812b20b1050621e84f30a9605044878f4f126e22ac465857909d63afc3b687ff0ed63b743b981390b0214d436287d10de206143c386a30dc613fc235882f128d3d3e1c989649e9705fc7ac4f498de206127a2c54920bd3ce6368814920bd3c7e21d8119023a41644b04f158ad614ba780c62d1fd12e560688b949def305c6db8c289de30f3c8574ec78dee1c3275bcadb18461b046144e5d81a21cfc4084479826a11e270ac2eb165d36f65718fc296a7201c3ca4b4b81da31f25a4c35f0dd12cde04c8fb31f592cc66508ca5073e329a593c09921023eb2592c45d088612848608eb709812c863f184b28a33117428c90c0904305dc29d84430166047441045dfa0a2177a58cc64d0241177e2a185de95db1a8c3c34a858792401a514c6b11e0128960b886188b37140c66285cb0b35288e26e8f4a94431f7425b4a1f827a3f1250dcc8b107235da39bc6c9080e2a1a38ac6a31e8114467da87370abe23aa0ccc57b02e215fc25084dd10b623ac0cc85110ed61c543fe49f182e22c6456f47a38a761e8a4d6c41d20dd26ae2188b128fe31fec3f890a491cf034426f845d026a239c40c44798a76020423c49a98af602cc0b88f73166125d609b8adc8047008c01480e311c1119e78a8466874314cc22184db08ba0e8247ac11d010221048518fc291e71ce40a9485390a61dc2478c6bf21d923be30186a31e911316040845d01a6137c0838cbd09892246873881885a339746d082d11ccd1e36221836a88a736f410a8dd8833f084c6de41698606404a090c12102d2061e77486a10cfa1524366878c80af015c2294121893a04840c3819e83ab1d1c219419f912220bc0b481d5071a287c50d8ee902c6264c1f886c909ce28944f88a230a6604e40688fb5033d07564178169024207547748a1f12ea139c0428a2316c2288429d8a250aee110c860836b0fb60e1c39d8aed11c704dc40c489382e214dc83c48918242061c5144835826e2c822efcfdf0d6a177c77b4185805600bc0c28f5888f71a8c3954319810611ea0b4c169063204843cdc83d072d05a63cd883506320484378839705da05a444888930b0a281c83f48358f36409424e479b8242061a23dc57708f50c66471812103aa12740c38725145220bc83085050f0a287c3cd8a2313e20c6406b883491cb3ce421948e38242061c513412187060482398c5791ef904861c781208d8315ec58d412187220482199c0810d81048624e812116c2238c3928b2916be28a44d681370af2047419986a30e621e1c59b48e3964e26ac09b882f16962d845ae8b53151e289a090c1210d2e1bc4436c51f0e3e16143e1c67905d9141e42b87390ee10bb6763870c82430e44176849d071e0e0c09087250f860aec54288f310da12742838423165221be3c386a31d69141e41784170de221bc4718507200d238e4718ef111dd21be4728ef111e121b6436886f135a3854378850786960d6c28387090c923d72479c8f316c226a2479c49d07c62d844178b2516be23cc47a8b49200e0c7477a83c921cd2a162108429166a0f743c386a31c2a2a1447988f5200d3856436886f200d2a1675a88d915092cd60da8eda8f871274090872512ea28a450d8b61105e14143628137144a287c51184eb0afa421a090c49d07c62c9c4d58a27063a04dc70a8b5d16b22cd421987c30f02048259ac3cd197e2cd270ac1371d6a1eb4351875303ce1dc43c38b349c1714e47da4deb89d22d626f2c31d01a636de22e8b1295bb020440c831d01a62b726d9c31d01a62c4a663c1711ec1307618e8a938cae43c2176c39105d92a4609c8f3085db1e6c24e838f05da2a4c4d58a9108262cd44178b6116962d7404087e7144d2a4e24e872516c22a4c41fc8e9107d2a4e5498b5f08261cc459b4b61905e1f3686586bf06b204b471684550e211cc64178b4d135a02043f38a2885db0e0c1c7849d032e0bb439287cd084a26b45948cbf16be))) (q (q (ReplayFast.packedGroup 6 0x174627a84f30ba23d32463c4f1008a00f463590471879230623484711e5631aa097c12f189d058602384f309ee026485e412f89e213dc0b0812e91770a2c1388c70917309ac6b5427b917209ec69e82791aa109ee147827b1ccd22e66ad8e7104ee3a3245bc8b704fe0a1c1368e36916f22cc69982691a9522ce13782811a4922b62f38037042e11cc454cfab1d6500ae4548bfc804b009401580e0913340cc273889890ab14cc42a48a981aa308a452c0a301c122763928c149133069c01743b78e4a035210dc62705a63ff410d8248876b0edc1da40bb844602ea444c01d09ce3ba243fc099099201bc483487d8a5a315a439c82911bd21c629e8f7e88ef172c23b43a18aee0e82435c5371989218e36c8e3a8897171c22546ab86061aaa281c5370a05218611e910484b7172c12d485b845240c2052c56901492126151905490570aac7e440a98152426a31bc0a90c6d208e18e831709391fd617b8b2f0b4e3fa23f8c8e11ea51c3e2be8b4e8dff103483246e389ba216a257c6db095d1b361fb901a8d3b20ac831454382ce08fa284c10b109511ae1e890ae868f1bfc1a3443b9b4a0ae4090442f885e208a05dc06b01750c16182870e875b0a04090414185fe3fb204dc0d707e6067203cc53509d615f422e87f0803b026c03c801d028222845888121016224cc06884a10af613747fb8b1b0e7e1f748668810803b01e404d81970282007401784d916221454090402f8b1616142a581b4803b20bc45488a509b6117434e816f003a00bc015802501a23d0c42d87ef02721dcc82d819d00220fdc45b40918a3e2d5a03cc09b032e024403c891f0e4a3d24495409b80f210ec48f83ad00f210ec048809b08d62274439843f09e616ac378800f124a15d44828579023a05bc42b8eb50ea61a8c0f38ced0e5511ae392892a887713fc04d43ad9326026a1b2c6c5026e1fea161c2c306ca142204dc079118202440a08aed105e231c29c85ab119220bc46384db111a1bdc466844307ba3d047cd80b7117502462358091013622344648543003a00ac05e843b10d606d41d6443b8a862324059801d005602f41ca88c70876007401288b90116020c64484430dc5024604d89a3012201e448f40918136024423590530eb11a7621f84f31dc1024604d846b00f2050434e89050a86242c48484db0fea246c366809121d630cc7a2865111f204c466388988feb242c2a1890907ee03447a187ef0ee622640b8819c8d3b026c03c814102720fbc34e85431246425449046b39622048228ac3d10a291a764d1809a877f102436483bf15d516d601c8df888d7026c03c8141003a00bc43181b320a204bc35987f50a923ce403c8141003a00ac0128543017a16d4235869d1316249443080e511fa04740698cf488d710ec4ae884908d634223fac8890d3a21ca359c1b30d6613fc43946b3a0a2152479c87f50a923ce400e802f20a204bc21d802b0d6624442a1811d017a242c7cf89088d6704dc36490510afa007401580250a8602f4044887112ae1acc4a44871826e1b242be84eb0a6e1eb43a887fb08ba13fc490486385e2026a430c89d0166248a3fac5430b691ae618e90f08b47035c3184495826a05c47ab409b80f224a424a88871166007401580250136256c05e894f011202cc0408c7d09fe06d224ac49511a6050403c8929127e22cc4ad857b16360f4458888f6892b01e4494802b004a06cc7e88a1f01c90eb600e8025011210ec017802b1db604bc1d688a5115a110c0408caa875b12541d68948892b047468341a19cf239b413e8e32813710ec00e843d004a151c48084e9092901e6417809b034205042d1807911661ae41cc86f110c2061400788670b5616d2368c8b30d731c9445b44c18886140203cc0790982136c22e83990de221840c2878511d216ac35c8db310e116ae21d815489830e6421d86f110c2061443f87850d72055635f8e2c80f3055403c86d10af605dc1e6843b10962c6c3b187e30e4a3c4446a884920b214fc08c84350b92222221ac0810e9501e600e802b017a05dc1e6845d0afa10ec21a802510c6256c4b884a109b615ec059884b16361bbc3ae88d3126e29fc3de8b4f0366130427684ef188e311432a86530112221c06485c700f230b20aac177079a18ec0aa84d90b56256c250857b214d16ae368863b02ee0f342d58b188da31c944ae41558c7605dc1e6864d0b0a04842c5854b036a16ac0aa895a8b57128426d857b216e02dc79441558e4a05522d1c09b034205044a785a30e4a25422d1c8a502ee0f344a284a109ba15ec42580b316361d8c46387e3096e18ec4c9887d114a1e1447886d0813706840a0843b003a16ac2d18025127e026c46e8943105e24bc045861d0c0e020c3fa8ce90fb61cec21d904d1db641640d9811902a221ea24ac0870929250e462809b11ba050445089331446020c4a348618de2264c0c2409b8282026c4a188a102ee1bbc480892f08ba2284430857d087610d400e802b126602f425084dd016615ec4b0905902322b7c3ae8a7f169e1ef426086550ca613b42778c45088f03240668445088d2586499857b094215f449d904d09d63cfc7884901887610f4480409b8732026a480c54709d23eea04dc933105e24bc21f86f109e615d40a0801d005600944508185013602cc4c988e910f6022448080e50102) (ReplayFast.packedGroup 6 0x98a294c51d0a5121467f2866d0c6e1342427c57710a920a632686bf0e21207e34885f10d291f96336801d20851e5e5f38a530a0627223bec57d211509ee2b78fdd053909be13d826f0efa09b445c477d84de39f41418d4a84df0a14143826f1a811dee06c81468e9700e46f44275916e09d20d4c0a703511be608e874a84eb1be413a828d133909d669382751a791d962f9861c8eb70c4c07e80f11a051d361278120812302442c445238066402a1d2c8cb074a148c1ce8dde8a1314245754707823a2b9c3d646fb816233ca37cc8b71c8639c41398d5a8d5302cc3b287e51e0a212a33ec75b08d5097e54a8aa707ca2ad20c1c2610c6e097c0c1857487ff20a443983ff07f2101455543ff87fe2a8a06ec149083203721b9ce2d168a0dca33aced9108118e629d875f0f023be22e6c2ff00ce13242dec0a301c916662cc80f501fa324a2cccca301e636322c9c5c3042e3aca2b4c6f90df619d47d7454385820b346f185451b25148e1d28dfe889f113c66144f381023f62012c43d003a009433484d689e30c4c42844e583662b5a227c44f1cc112b609e81b303550abe15784779f16048222bc3130865113e10b8e2a84bb0bdc12e442f82ce023a1d6c5a7165d0b1614d81208567087435542a780ce04ba140c377048b0c04808423587c204820adc62702b6179c3ca88070cb105866438f1d0489031606285930495056e1608ff2825f012c1198f26824b049462d8357024a316c1ae815b024a04bc62d415b98960584633812518b615b42b584f1055620ac8238c6b069a0d7c119823518ca0f1463a8c3118de056c23b84fd08e216645e9416198ce049462d84f1187a0d741a6835f1896319463a818902c1071e0eb812082c311dc02c8c6a82b713c4291851b00b21262097c56b02b50496092812f189504966278041054e31bc2e1842f02ce049411c808f08d20584630820b0bd23eac4604161885e059c11c808f054e148c28d903b009a13a42494125885e059c0b08c49024a31d402082a718de0a040e38c630566085402388c10eea3c1c1628c61044e40ea162c5e9058905860928c7500820a9c637842f0502071c1d68c4f02ce113c631821511821dfc40282b3008e058478c81c108d20ebc630444f885e059c1408067054e31bc133851b04723f340478a8908d230f422782f305d631cc630820b1fcd113e27280e4875b10bc0928c7500ce0104278804d168211a42e682a718de170c2178c63042a23043bf8457100a31847f882270f2d0ace157870705650b260269044824b0a041338041054e31bc2e182c90efe20140928c6b075a113c6304457854e31bc2f4820b085e01343bf88050eea3c1c14081c709e2318c1628c49095a115c23483ae895b16942ed81610565113e1538c6f0bd2082c00543ad885e0134113806b075a021a1d7c5c304162352092c28104ce01041538c6f0b860b243be82df0ef61d343ba8f07085e071c27e844f04b611a409282050472089c6318c610bd20b1462483af1e32011c61e80b30246043c632834b055d0ebe217822704720a9c0e38543189d0a9e217828104ce13c411e8fdb18d601142e7812f18960a9c1ad8c7509fa0b243be82df0c7e113c12d8469024b023c885814f024a02cc7d18c3c825f10bc024812e854f10bc11e82a718da123c1d6808e854f0a040e38f830502099c21784f11fb631ac02285cf05921dfc78481c7054e3f8434282b6854f31ac1338c4901de30f41538c71095a0ebc33f8c72889711a4047442f986219f4636842f01e63122217cc310b7a10bc631860f18c2082401b88c10eea3c1c40f877d05be19f4636856b0ad213d427984f10a461a1433f8c71099e18e42258a830c26213c635467d885e318c34485bd885e318c618803718de170c10b88c10efe20142de86a9187a03ac62488c70bca17a445d8c608b7b31bc6188037042e23043bf88050b8616f4636887f11a516f66188037042e23043bf88050b8610bc631828101f203cc61e8c49054e31c42de867c9177088470a487f885e1a04631467d98c2088470a85e50c1910be618842f01fa31b2217cc31062621fc45d8c6f0cfa30c4189887f117603c42178c4890ff30c410983130502071c0788c4910fe0acc4668679085d21fe61880f1189221fc637867d085f31bc618842f18e521fe1098037118203c4624877f100a170c43f48d58bd21832469cff118e523361408267038e30f415986791fce31ca45dc281038e1aa445d82b290ff18342f485e718c221fc6394797860a31ca217c037042623043bb87970eea3c1c1408267119210bc6308c690602216a464c2c7218d22ee278846908e222ea463c4f10c1a002c234847118ea3cd463548c18502099c0e6481f85760bcc1758c731ffa3182354c4f1118117368808c4e8b7f0ddc80442818d52319c2e686a3050215ac27887090cf61a1c3428c7318da31bc2f386e1069631948018f0f103e16fc234846d1177114463545cd98ea17343838c670d53048414480c11879174628d8f648b9b31d409088bb06b6319a1d6c167189d0a0663188c9050231d438383ad18e10a06631812104fe0a0461e8c710b9a081410a8207042631bc6308c31038217dc80c900b02c217441bb830e8b9b231c2e688c903a61dec78784f1208e31ac1a5835918ca312c34c84fd0d512326633827d0241)) (q (ReplayFast.packedGroup 6 0x2274040800f0af602cc2708fc30e82079c4ad872517d1055e07f8c0516fe055c55f8365095e274c09a81710a7a24ec49c850500222ffc5d6849501ae1014362876b0eda078c7c08ec903ce1ffc3ce8aff023201dc1b8836d03c20cbc00781d7093a2a1485b41d787b60cac0eb823f11de0d9a257c36513a62afc09a853d16fe24ec49c8c070d86102c37b8b11105e335c5f8851b07ba1e1c007870d0aba19145ff8183207e15c4358850b09ce3f721b2cabf02e22dfc5e58365180e1bc455f8505105e10245ff8bf10db2035c22bc45d1e8e136c007436593a62afc3d0877310ba1b0c2ca8bff036a3de218bc3dd1349055e0ab80ff16fe30144e9850517fe1e144178bad17e20c26069819b8afa14f477a84df08ba1d4453f855b06c9055e07f8b7f180a274c0ab882f16222fc4040819b0e861e0477a81b71759066e24e8b1709c2003a0abcc070d862dfc49d893913a62f2c48086ef105e2fc40408157093a19340cd83c91f361c4400786bd150e2ffc273827a83371b0c4178bf113a602043778177001e212c05984e10eba1d8c3d785970e8a0ea438c82c10211055e18b84ae81ff20fc18480ff0ce627ac56b8c2b02e204d41fb819b0ed6079c4178cd7182614c40ab8b1116ba430c007415795ae30ac1fb813503363bbc3df8be702ae0f3422b415798562b5c1fb876915ae04d40cd876d0f02055c0428383161d1da65f383cd18561bbc56b83f7026a066c3b587b102e20ea4120876d0f3a2f0421290fb0ed20efa339c30912a203fc0da8309105e3de43928ad91236305207fc309057603fc4f58c2b105e304c29d80810ce62f9c47083d106421e4e28781b71781143e09b83f10a1d19ce4f5882f1826020429d896b12d205dc1e6867317821f4c19087928fa727ac609872f8102003c2708fc315c6212a339c3cd02ee04dc397815681ff0c244a88309105e0aec3928c15010219cc47280b1064203fc3a187811dea17e60db8bc281ff03fc08480c709b2137c2fc8c268ce70c24392896d12de19cc0d58be9079a05dc4178c1512923bd4397c7530df7079c425800e8ce71c945f4882f182a02040908321095f003c23cc8af09c236f219dc3cd1dea0f94873430993a630141848c3320c20cec204c7d30e390cee8308bad083e217c39785730a3e14b441781b10b0a2fc4063800f09b2020477a80b320ed0c26602893b1272274c60386c30612335c290840908f22f2c37b8a2906760f7425788c088f32afc4178bf10dde19cc201876b0ee6079c42e87190ca2003c4578121064e1934348868d09b2139c301847917fd10264e98abf02e220bc5f88c07175a1024599876d0f023bd2184c309036e24ec49c86fb0f2704840d5c64d064e10640a48a2907c23e6c24389a70ad606ac40f829c8df72f2c20c8149105e2fc44e9808104ce02c400788af09c21d8c3a2810102121bec063831315fe06c45ad81ef02fa19844414309980a20bc5f889d301022eb477a87530eae1f7c3a2884d1796104c0bf87930dee1274058800f018215ec2708fb102121bec063831315fe3bec29085270b0a15d4273849f015212dc184821d1165213677a873b109a1d442cb8c070d8614f448486ef0e3219444b28121064e193472f8ec10d19259677a875303ce22bc007481fa1ee207c2c185f292c3034c831495d882a3b3c844878692b705dc1e6819092af0f440904955836a15021abc23f06ae40124a8c72513d9253e59e800e92931c945e149479e421f6a4a2c1ed0561250e7a18f0d167d24fe26e8dac926f02cc2bd84a11fee2882495c923099d249626e870e924715bc2b883c0924315bc38548af82ee22ba34ec5950cae034c34e491b91ce309a488c18b15c60422485cfa501b206ba484c3fd07ca301a483c1771de124163928b9892030f9c2008c0691fb135c00e48f9826a0fcc0cd48e597321e4c5af48e1972e1e4c5ae47d98162062a265c6fd0995003e0078c2111ca307c5fc88e1176e1b243ec89df026e29bc774857f105e139c6058c190a76206422e87510ea61fec0f38f330abe154c2358b5091cb003c610872517f11f664c987d8801f003c3eccacb11ca2fe2007c99313be1bc40078bb7026e2fe44748505105e2e2c60c87d91815132e0bf84ca91cb239447c8c1f0a92065c66b48e591f2307c53788e5184223845db8ebf0ede1d14774882f09b2139c6058c1901a22aa41ca8b0691f31c9461088e591f214145db8011183229bc8308bdb01a205c45c583e9079a0c7447248f987de04e4537819b11f2307c3628505105e30647058c0a91f3255c4aa86ac83cb079418a48f782420f847cd48e18e4a0e1c60f48df86022cba46ec8dd11be39341478d3091bf0a2c1468d6891bb360c72c82891d4d0ed605483b485871cd4161446786f60de423348b98a9606cc09e816c8bf3104c336852a84d309a42fc827d04fe35ba2fccd5f1d1d09a67298e45050634da086c5f9021906860d088b904e209a245cc8b91c95235613c8f830241234e6678271199123367378d5904ee3a2a465ce871aaa09dc73548c784da0a0c73d48c18a161c3245cc1a104d638fa134ce7904d23a2245bc8b7117209c413e8ddc917337041358dbe916f37146f082691bdd09e671888b704f209ac1428e3684f3390c13c8e2e916f38c47c4828b1d3109be137812090ff18d43864873813a) (ReplayFast.packedGroup 6 0x1bdc1ee870d0d0e35441c787b882af2c44090895702ae004c1ee878701822b3c4d386b10dda06d468c46ed8dee05fc20984ff2082358c82187171ad9055e009825f005602cc27c8b11105e0f744ab80c102ae305a367c53309b62c92354c0df09a519d61f883eb17450cae3268f9b06563302339c3f507d62dd2337c82f182d191e2be8f2e8c4b1c5c219460b87ea0fdc54e45f987d60fdc55a45ef82e205dc55a4157a0fa055a2aec6a310a9155e05b83308a5b02c46a844af90aa3b644ad44798d061a2421d4449823a1572009c393002510e6059833086670ccc5d283e716dd0dbe191831d15e50cce1f683e516ed090e1468d1883c70cac090418f82ee241c3d9824282eb0c741908b1e8027097c00989a3070e05d477484d9105e15e479981e3072204843dc818f0666270c0bb83eb0cf90cce2bc84430d521f1c30589bb132a020c23c418f831e26fa0bac57913c627140bb83cd07d63ccc1c881210f7219f2009c9a3070e097c0ba80130665044628381108027047477484d9105e3ccc1c889570242004c05b87b911ea244403f8af48667047477484e709b21524417857906662e7c5d88177079a10d2199c1370a0e2f441998bd882eb0e1c08e882f06de05d43b08f33098105d608e817486df2f7c2838bba86db13840418fc2866319d40c5418f9336278c059857909f22774839808f0a661384041836b0d5227a43e384e70d9e000c4dc41118afe14dc2758eb5026e215c36483f106621d443a987810ff610dc2e587a90b2e3b7487d836f02220db20bac78106a6215c4208bb482e704742bc81730162062c3b0878106a6215c2fc886a82e72ca45a684af16a90196290852d0dd1004e29b811d0afe15e42758eb5026e215c36483f1095e0cc43a887530e761f4421b85cb08921ea42cb81e706da43ec1b7818f0aae1a6403285ef02ea05cc38c80131006194c21c41118bde0442305c3f1086517e65dd8443176916ee3f3807f1609165608e88570e7213022aec893085a05c42bc818f0ec21e043c5455b8a5e00cc3994553a02a1d0a088c6990a6e15fc2bc84eb0b361a94376883b0e323c94312833902222002260c9570fb20482257c137151d0c1e22e84db14fe3ae212fc25f070a0c1a22bc6f10e36182c33c87ba87df2f8c3608bdc860f097c0c3883d03660c1c1f78457154e2ee436085051779115e0c3825f107a06cc18383ef0de206142a5858509b215e422b8ebf13521dac5ee895903ce401c483823488af15e455a8acd0a0a20bc0bb80b310962b4c56387630942110c59043ef8de206141e483cd12ae1cac3868927156a1af4358863b06ca2f7418a866f17c5042e0b88ebf021611aa183c30707de255a183c6f107ba1c3412f854b0b0a061c61983ef02420c1c05880c10d0e35421f7c6f107ba3e6a1edcebf07de16ea18bc53321750c2e61b830a83af0c5c0eb8cee87a305dc33e4307863a0c8458e425f830e0c1c442888704be1b643788a290f9e182a183c53704be061c2bc801107a220bc46b830707c61cc455a8ac709822b32083d063197a041a183c25f20c2061c27c83c9079a1cac55a86a307b60c1c3cb43db83a223e45ba43d18f0a097e0c3825f110e22141e890e308110f460c3850513ce23a44db882f13b6278418e80d308ba137c589425f895e0f440c38f7b04be115c39883da87a312bc0c3886f154e154c5b683d111f20f243b58edd0e561a8c2814553830e21bc48a891312b912be265811d0a6e061c417849517462ee45d981772175125608e8537026e3dfc429875317ba2f5423dcedd1081115e0c383c9079a2e8c23d8eb487b7214c55a43d187e61cc21e3ce5f02410c5e37e8316866315e43d6833110d50986130801703bd0d965ab864710610cee390871f0a5a436a197c41702fe0f1a18ac4dd126d0c266e98df70422328a0f2c047221602f20d4cb2b028206a20f1c3cd07a23ccc4cf4025887e00920ebc6690039055e2218d6481ff07940eb89eb02ae03fc5cb8ad707e623e477787bf03c60c545888b5c83c7079407f81e302ad07960eb815701fe07944c789b502e21c944f685050de220bc4f28cd713b2035c28f845683cb055c0eb80ff03ca1414184832f00220d944178b1119ae048428f831516ae1efc328833b001d0cbe1848505065e1bc44178409211a1944007833b0f7e0c541b8c7b502410d961f683f315490cee7778a7f11f22b4459e8ac4865f0f9c1f98ab28613141454d8b91105e335c5c2851f0d2e2d5c1f186511f221dbc413894e83cb2414184872515b22c4447c83f303ca0482184c72517d22b644178055010222720ebc15701fe075c18489eb172e0cec61584170a0a3b3c1978c2486772c444178b5d1046304c1e8853b01021e4a184c1d702ae03fc18489b50e4a27b420b85051d9e2794197c6510d72003a184c1d702ae03fc2658b11105e04844828725182a17e41f6831510263bd20ebc15701fe075c0f1c9eb17ce0f340bb8b97105e304c18e872e83af055c07f81d703c626d428289e5105e276418e80d308ba137c589800e83c703fc0ab81e303ae14143c2882f065e2f845d0830917a50cbe18e8177079a0f9c21986fb0f81041e04084df020d078e0ab80ff03ae2dcc2828b910afa1e144178b6b170a04dc362833b1dea066c843875301da154c0f3895a83af2544482882f063a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d840d580ff0a962d84007882f132616145628ad909b2139c6198ad11bca2a6a0c7c18f139504b609e84f28137026c06b812d0edd0cce00980d506662b22279c419121513be64d905889db1afc1b944e589ba27c21d3c1710dc5010e02183a68947149c43e449589ba3fda197c6fd065d120e01b859288b315e4435444980de43a2223c053090506ae36f81aa87df198c32e8669003a16e21f4c4f91c3d0ea610886a6874f172c423436d85ae3b12158cf75108603c45a5404f8a7e0ae4158809d009d0cce6f28a9e831f342c5eb412d904e097a083c52504bd03763928013802606ac08380ff0a96162406e83cd12ae2c445f340dd820e004c0d580dd001e2f0407f89a909c9041e06e81ab16b2136465f882f213e063c35f90cb1c5a397c08c812d08aa048426088f1064202c40f387c10666041c219433397723c2c5de4313883e0cca120c41f0cd6185c1d3833a824f020426f8108820f0f9433a8bea81bb004c0d580dd020e41846158127032e05c41fb800f005e02cc26c84e7184a1b040688431211d049e00981ab01ba03fc2a584e50b110376417810704821064189801d0a7e1afc8658b47025a049c2d28eed0ae6037218eccbd21c90c4e06f866d09ce14aa120ccbf0a7e1614273882f020e418476d81b509b206ac2f7818f07de0c741f48eb70482303460d80d11d221cfc1c48aa91611090637783e9020e06ac360884b18221d743b18eef0f5e165c3a28f5508b20ea4063851704821c64328831306da2c34194856486270c4c191830d03de2c3218ecacd119e234456d8ac715a615ec425857f0dde12843ae8763124a1ef453f87e30caa194c27684ef04be111c78841078356004c08380ff172e20bc2a585850b12304c26c84e709ca003c6129097063a36da083c791166a041c0d58785092a112461144958f0a06ac1e681b717d511260d581070f0a2e6c3c889ef0a7e432c08c81ab105e161460b84d9063a1122083c79121de041c0c7c3c91052255a083c53f0b0a136484f882f0356041c4db8b8d031e2e1a083c1ab063a041c4f38c11183611260408ae4820f0c740d58c1d0cae034c4f0810718190fbe1f78ab48847195c4b0425f8942097a1d5c6510d210e9e096812701b10cde21e843f11f90cce2b48670835706ac185c3930eb1093e127830a84bf136c77541ab802606ac35a882f06e6169406541ab870e097c4c98ee91346139c0d5800f003a1a84356865112be1ae4481425f9326262c4d183870357003c059857b105e06ac00780b3105e3ba426c8f330722255c3dc80c10bc6023c64181090d021d1464787c50c4906ae5e189ed17d2305409b860512b506766b687171ac5063e05984f282af19f4099c57b001d032e065809282230c8429640cb86b2177a056c4d1003900ae21183331c11004e06580ad0026097c01784d909ce039c08885ef084e00ac30581330166055c84b8619211e2e4c21886c082af004c05680cb04be00bc27380e70222109c015813302ae2a72099c60b159a2e3460d9097063a195c6d186811b5d00ae12f8013005602cc09941118196004c088802f16221bb20abcc1d15a504ce065825f002600bc26c80ad15b628945cd411b81ce369a088c0cb015a004c088860b005e136408d89b713220c740678171211e02cc4f0411b8196255408d411f9da21ecc457411b8196112419b80cb0026112408e8b1112ae155c09041118196004c12f8adb089227ba065c0cb0222264c00980ad0ce615e4417811b139226dc4ed89e102ee0f34377884b031e1d840908e5f06a6157208dc013023a125408f808102360f343f98bdc823f004c5ea894d129604ca08dc11d0026020421c87e717b904464c9801304be02b45cd831d01962fac1f383cd209e27ba065c993019602b40098b11105e255c09080c1159e04444db89db13c2307427089e709ce0f746b341119622255c08e818b0ec20d4c5768502819702b4009825f173600ac18e80cb13de06cc8888fd10a82136427380c71ded032e009825f005602cc08e8b11105e255c1988c16815b004c0ab81ab0bde15e427581110afe17e4417802f09ce141c1e686ef015a212c3ae87611dde1ebc32387bd06a60eac1d38ad312c630442518855108214240ce8699023e046c065880a815b044428386ef079a06ac01784e709b2004c0ab85f90bde15e45668c1b0a2a0344748812100fa1d74193864d0f62256c1d480ad04824362283c1ab005e139c26c882f02ae004c55a8bd517ba2f8c1f780d108ba26aa088c01302ae06ac088854b04be2fac56d802b079a1b04614850189ce16120d5c9930223004c08881b502ae0cdc2248f79139227844f383cd0d810446283857f02ae004c2bc84eb022227244f08177079a1bbc425875d0f7a191c24f86a913cd04462bc811d0a6e04440d581770dde0fac3b885010eba10dc3d783ab026506ae41781570026249c4948ba317aa2f740d580b312ae0cc2283c1570026097c5f589ef0056208433740af879a15e42758647015e1d7445743378df6004c46888cf13222ad428381339de60fac3778177079a1dc43ae87af075218a417483a70d321d841a985970af214dc28085cb0afe1a942cd883b0d8e3c9438c83370bd604cc3b346fb8026097c5f589ef03a22b6a2abcac70aae2b320abc01302ae152c58885850ddb255c09080c1159e) (q (ReplayFast.packedGroup 6 0x392c1468d66858714fc16140dd81ba35422b4c10f0e5915964c4808114d5155e27481e48a4f155c29345618f72208c18f8af08abb1f2c12d455781fa03dc6b3452f8be2175c30e45178a2e36421ddc3bb0d3e0d22296c04b207500962f680248837106c837452b94b20c8c5074527990a03ec00645258a4a32140768c9684df0ad4137452581e203dc67f42a18aee02043c6413f8116023c2a8813e80130a84004451781e2329a20fc5f70dce107a23fc06b008e11fa28ac3af0d21141e1638fee89e7059c70844d385ea216a16ec2dd1cc5097612e8fe909a605fc38244d385ee42aa0f6c1ff002a07b20c1d06d0dee060a260c2e70c6613021d4c473075113061498f5e845708ac58144b380ce022a1d7c06b045612ba000c5c30bd20ebc40d881d1e0e1ddc0f480011d6512361bd852e88ff01a4045847f091a1de2257c0472041127e15e85e90c1a201488142a58bba0a94304446b92e60204506441f8dca42a219dc41f0cd60cea05fc267017d0ff6023907487e30ff47ca8a5507e228e21feca4914c20ff451d43f981a6296a1f6c3f907da28b41f28a2a87f3292451783f914750f461e883e788d60f9c1fa8a5488d728b41f58a3687db0f9c1f68a3888af115c067900c88af2af40698a98886b033c0688a32886327f44fd844314011026539844314d50f6631683d90d3609921edc0b514e50f465178a49080229821e6c0d114b50dbe25082d08667407455d412d810214ec3af878102590b462c087fd0ed61fa459d403980723842121c27f1b89074670882431b8906ae3608bfe831f39446b682731cfd05d60678b9482e71b046004133810201fc57c412d8c5e1e8a094c11d0871046e09e812902590446069825e821702cc57d40dd999e03ac6d0402583d2434c32c401380261c94012407d8efa01f2057c579026500ae273802e804b00ac0578025032e00bc36c86f120fe0bb2057c0dd004a065c5b08013015e0f241e6895717d2193441785350e2200bc5eb80d50d46136427380b308863d045f240af80560374012819716c2004c01784e701aa1b046138be503a20e144f4402b81ba00940cb802b0de200bc0c284d9015e04844ab83210a2a0f6c38e84e70dae1b4c486850b05d902be3da802b81ba00940cb802f09b200ac09089570a2a02bc2738bbe815f0c840128b61021642cc2bc8be8805700940cb802f01ba1094800817116c2004c1f0802b023604445d2891712322f0c4178f9b09ce03545da86eb015e2efa08dcb6100260f342188be9105e0c9c83e8bd719320352088c025002626a406a402b804a065c01780dd084a40040158ba516de0f3427380cf023500ae0128197005e037480080131d7e1dbc77788270f7e00ac1e68b77105e139c0678bd701aa097c5f2402b886600ac1b7838f0369037606e854b0b0a1bdc1ee870d16221a1c0908957018204420abcf99024103761ee8025032e06d45b081ab01fe1bdc2c4858b0e1a147c58882d120fe03740ba852481bb00940cb81b50b12147c1ee86f70e1a162c5b081ab01fe2c4483f8172804b037401240579072015c45c4105a142142c3844025820a009419983cd02ee063c1c28b610f6a048419083d10fda0f8c0ab85790cf9055e190815687a3063c4c9854b0de2161421087c30e3d0cce0828025031e264c2a58b6100262acc29a833320c222fc2c284d90de2061441785050e3a1ed45568ab1140e2abc54584430e2a1c22199c18f1326152c54b858509b220bc2828aad15623794557418f96c206ac07f86f1031e0f340bb83d10812217c19943d18a0a00743788785211a00bc331865d0cf21c2435182e910d24282199c177079a14144178b61035603fc2bc87b502420c8405889070ec61d1433e83e507ce2d9c5b48127135d063e37883330812217c0c787b512ad0cce282801d0db21e1401788bf1452115a0c7c505105e1bc43da81210642063c21983e310da1a5a0c7c12116c206ac07f85790f7e1f0453f81e7098211ac08e85631362270c4e380d31e6d0416082802516c213cc2bc854b002620bc4c9858501aa2adc56484e70166110c56a890f12b504161998025095e0484058832112ae2d840d580ff0af220bc0c78177120e1d8c3a287e3020a04742ca84350b760e0c5da4105905e2d840d580ff0af2004c4ee80d520e6138478884b3020a27a424f80c709a5063e5b081ab01fe272c08e84c10e72063a199c33307a113ce4c98ad887a30094257882f02ea255c0908b61035603fc1e8811d09821d840f387810f8205440c7843301020f9c5c443d18af226e44e583e707a112be0128b61035603fc009882f1cbe1a8c06a84af023a3e1428181770ff21cec0c744af816615e44e584af13b900960128c33004a141c781854b002613cc588812101620f7437b882f0b0a1e1c3868ac901aa13643518ede8a0f009427982d198662c44090895702e60f740db80b1036a2e3a012c0251622141a012c5170a96264c19985850dee2c44282802512ae039c1ee90070e1a07040e188bd0d0e0b42199c54b0b0a13644c9882f09ce0ccc56a45179622145c292c9570dee0f740db870d036a00bc3438dee8a2f2c440908517099606d401790c90b12024428d85050d020ed42b0451789e62c440b9c3dd12ae04845b0882f20fa0304058817320e63592283c3210241105e20b81d689e7) (ReplayFast.packedGroup 6 0x1f603f8013021201f45618bfd0792035203ec07f002604245fe807d0166264c4eb83c9070e303c5d786a1180d042603e830b00fa01fc417801307920f84607849d0162264c1c38393015e004c2a4839102c604cc0848bf1175a04b457f4109823a0cc408443938026273c0078bed175202043724163939a273c27089d30a66110c047899701060dac4e884e719163cac673412d8a7604dc364857f002620d43a8875303ce14044258bff0abe20ca084c013174e02cc37240cd8a661a6a03fc07d1dd20334273807f14c229dc096898913260424502412d80fa01fc53083c91346303c096407f80fe01f40b1839312f9058e03f807d019a0e4c0b1439581a23a4439f835282c7058c77484e713060f846078391024226144b98b0b0a66020c34d41639dd2139c41784d912fe29944c98163094227ec53383f701a213ac2bb8e910e7e0d4c09083df14961bbc0bc82d086a702d486e407f80fa3ba4273882f019a01fc52b8a5b0a7602041f08c0f02421bb452e407f80fa033403f80810a763ba427383c9070e0f84607839102421ee405a850f14861a6c520407f80fa20bc1e4838707c2303c1c88a3d14ce01fc3dc86e68213137406881090a922114274861b071a059c52390d1093604e422d8f30821329ac7a187ef0ee61d248678aa90212291a0c9c4e109ba29920c5c53b128e4302096ca7b0a6e0e1c1c88a4707e216c450b41098716285a03fc14f00fe11aa066c07d019a3ba426c8a5914e626044c989fd105e139c5318a6d01a21c5439f8aa9072a283a066c07d079220bc5318a5913460e1c1c88a4d147e14ac1f240c98886047422c8ed9032501f61e480c900fa03345fd8a5f13262b04360802b1801033603e80c9002629f40848a791326280c1fb854b0b0a1364538882f213e29a453a845d01a23a44798873f02722aa406641098026264c50183f714e2280c417802b14d229d422e80d11e621b3c09c8083019b29141c48a1480fb03241e480cd00fa2ff4530899315860356360802b180501f606487910192152c2c284d90b12264c06683c907ba0f8424e807d015e035408486c102e2142401583851755042655586d70dde05dc45784eb00561d743238abc81ab2f1c55d890700561d7438a8bf680fb29645248a5d0f921bbc20181790056296c1e6807c819b004c064882f0e4a03545358993140a0f7452a802b1e7a29da064c109019230241ee8bcd0dde27545fd83c914be05dc425875d019a2fcc410812d0cb1033652f80cd1bd61962066c57b09d6191c7698c00819304241ee818b13ae25f44e086ef02ee273c41789cd09c225f4059857b10ea21e41e4884b0eba1d843b18a7f06a61f8c2048659213e274476a870f04be033406486470ca6195422290be881320bc4e689cf12fa15ec43b887b09d6110c4278647096a1a8c37089d107c218ec38484e7018209ec6bb85d51af9062e1f0840902120f24607849d016a19642b2811d0872062c3b0878110ae3dbc4178ba707062be22b2c49d016a030429e882f14ae020427084430d36296c2738a1a881304241ee83c914b22f1c0bb882f17da0204204812d87c22d6426c83c9093a02c486586bf023238b40c584410259102632c80af0df10ede040909083ab14ec04084e115c104261db801307ba294c4c38a7d07d620bc534801314e2138404083c907c2289c1908acf03aa04221dbc3b700261bf21dbc3b700260f840908321016a1c94417869f0aca138408487430f0218e40a884090232432c53d43739dda0dca2d1c4231e1a168a074c58102721b140748b388dab05e4524451188ba14e42c081390d8a144441b435b86b62d8a353c6d50d4d1c564d087171d210f9609b83e511211a76361869c8e0b15bc176469f80261a7a37ec72513111bee301868a8dcb04dc37246ed816a1a6a373c5370a1d1b9629b811d11e6062a371c9310026229a36bcabf00262802369c01313ed1b3655c801313f504b609687608d8f05c455546b98806100454c46b5994637dc10b8dc08d4f1a9c7fd8bae8d4f1b3435346a99f4a1dea350c1370d411a9e7c38aa28d43047471487ac86b32b041ac89d48d3f1c94535469b8aee1e3233ecca31be611c46fb467581ea03ec63d467381f233f2338c0331c290d661ac88b88cdf0fdc4f9465981fe2972327cbf309c22fea2caca5b09ba29622a8ca3514fa195c53a448d88d2187221ec595087910fe1bc848c853701ac2a88a1884c318b414d85dd04c109ce6cf82731b3505ee0bd8c84887b3a8c66d84711d3905ee6658273197501b603684928287050c0bd40ad887a10fc056464d9dfa120a319c2e319dd060e31681828c5f007c7b443119fd60c42314cc5f18ee09fc621460980961822293c527199e354407c8e888c4b0aac0604619940e2d5a30bce4d1ad209cc73d460b9c8e39d41398d6286cb193c1b24609811a2d22292cb5306d9037629280dc8a2f145c6f74605859e226474d45f981d6337a2f8c6811d4917be11682b68bd7226470845e390c201a42f9413f8dca1b9c03488ed027d06c609e81b080df0c9c060406180de16f2012c6210e2e018401245df80de3eb22cac5951d3e11cc66c459588da11bc66e444f8b2a113a2e5cda919fe0a346cd45bb851a358a2cdcecf21f21c7a2cac5950416084465d45959c9a33741048e60856f0adc45545939d4a))) (q (q (ReplayFast.packedGroup 6 0x56613381588a6b099c428452d84ce2a82295c2670fe914461338ccc8a1f099c593450b84ce3c02284c2670c6910e621c81208a03099c31b44ffa15a04820e5c26703950436086812089fb099c81444cd84ce40da262c2671fc9030e13380c28407099c10144b984ce3bfa25ac2671645103e207812085570aac090429985320482151c2a302410a7e14f812085230a44090429385260482129c25302410946128812084af095c09041df84ce077a196c26706590c9e193812084c7099c13143158c96048212ac2550241076e0ed8120850b125418a86c101a21cfc14288108957444c01844a99a2a0a14691449d893a353c1358d3e893b0a0c13b8e6486570cac141826b1901126e666887e8657320c13b8cc880133c1c004401d803a0caa23fc01d0d5d076e00e81da805b0074016447b803a1aa223bc01d0c31046e00e811a862700741894365803a0d9213dc01d04f511ae00e86ca88c3007428541ad803a06b222dc01d214106ae00e81aa88b300748244439803a43da219c01d0c2510c600e908888430074380441f803a41a20a5c01d029500fe00e803e828f00740a3429d803a0a72156c01d0559103e00e8ebc881700742dc4031803a00c21acc59306b20a2c1478d2e881309ac65b440385ea07fa1ffcabb002627f2048c09117062b0a1f8ce39051235321acce57051235fa0e8c35903a10fbe011870a87cf1a1c15b43e1802622d21efc1c3037e12e423b43dd803a070c26643318dee43e2056c2891c6900762d58889003a1414273882f0b0a152c1ef80ad0cb213fc1ee88a1126624bc410891e815b007427380ad018e0f744508933127624bc4628ee5023a0cc21efc88900261b42197c32f0ed50f7643d801310cd0d4e2368ce480730d4c01c43cd884a1a9c6f843c997962f142218bc687630ec454b8b7707ee2dc21d8c3b107e6403a1d8cab707ea2aaa1cac01314d90e4e5e6801314a501d603a843e86e7236c009888e86cf2bc40098a0886c728bc530840b13f10d6e1ad8cf9051e36721adc28b051234121acc35905160a2469143599a1e0a3c6e643538b6a09ac3a5434b84ee39a219bcd151a3209f46874333814618dc596857484f336940e58278866311ec3b5432f9dba079c0c684ab08b10cae2b585f305390c1e8428a10856b1ad415a8c9d0432372a174cdb1041e36e2166c0d10a210ae61078c9e856b1ad410a8213195d0776230892a83b70ae415a81dd03b50b2e4a282b88583014405e415ba126056a150c01310ae2ea213ac6f1102909061668100846b13741ca4229844e11fa000c20b00010716114841e82132c4408441ab8046401a0c9c2670ac1064600983e680c30bdc030418b85d6177a0c2c21f0a5905ce011872882c7008c4d3415b80460d9a096c0230e5504a61658542823f008c81f410d866e1fc2084c02306550416160815a81b3037c00e80d881d3195c26240c98dde100408f40c18a7a420a05bca0500262b0a048c3eb0d7101f627e8df280ab07140e1832f123900b60e184cd1d85008e11a802300aa02dc03e850500260f2401683dd0de220bc0c3824117e62f346028c010a661a6c0bb807701920d640098172805b015403e85050046004c1e486df0de220bc120802d0cb2264c08286d6805b099c01183dd00fa1bc4417824101d2015405b857b0a0a004c1e48109032e05c4016854b0b0a030404881910eba3bbc3608bc916722eaa084c82f016e15ec28280130212264c55e8aab066642647918906821320bc282898d13a2273447484431366426406980d4820b004c0d540e98dbe0154011801300fa0f240a783dd0de220bc01682410f0a19640098129178a2e9c0bb81370e0d015603e8505003a008c00983c90dc62fdc35686f107ba20bc5fd8bc704822fb429c8177001e117427580550d461af435883ef211a2ea417480e9139e264c55d405580fa141400e86e30de21c243cf864906960432016c6f1030a141466b81050a36147c014802d16ae12a47e5402387c2030402a8197005e04841ee807d0a0a0244011842107fe039c21a8cef1a02156434086791f7a368a011c05500fa14140cb802f07ba1bc40c282ed0cd61a1c011861881230f8403e86f10db2418443181092119015602a85890a360f7403e86f107c202441d8851f0b160304084c3e1024201f4378907f0d02058c38441058de2335c28f8b570e3a198c32e8a290209015603e86f100aa1d541ad405587c2048402a807d021206d4501802f016a1e4436b853509b2222c44686f10a0a20bc4ff84311e821a8c38486790c31042602a807d03661e14096897d147604dc084412d80fa06cc1f0812107ba01541e487850de2141441788e907da09040c9812d0315090629f86bf06e5062e190898312ee034c219874706a504b60c98321016a04b409b8891086628c453287c501a61d141a9412d948a290c5208a3d081e0a82084c97d113e2284282882f14b6295c040881903161d442218a7f0cb2097c12080d3145d015608482f1021229c41ee883d0a822964526898114c604b44fe808100a904b6084854114c620f44c0812d14b104260848197036a29641e483dd07c20484526832121660e1451f416386c609d2084c10914b227f40d98981025b01f41e483dd07c21e140908a4d147e0c841f24109905e298a06ac3070fb901fe3fb85631641) (ReplayFast.packedGroup 6 0x405a135c3f11aad01c60a486d9135a01c420e42678af602cc272849502321f7427740ad84da09aa037c06f04ce1a1c34286a1037e19ec5148461015a1612133c06f0363008c7e3419d80a2030a0c7c70d02fb1bdc28440b586a20e02056c51f0a3a1802037c06f02fa264c017817d132602b435485df016a004c01183270d0e0d6c0748a7701a202da0bec327004602d42ef86a9031e05f40da81d10d0e166a0bec3270046067405682e3036205245778efb02fa099a0c7c013031d067605a8013015a008c19382b70d5219ec3438d470b72063e0748a7709ba29ca05ac0ad00460c9c05a80b1033a0adc323867b0d0e063c6a385b9097a2fdc270882f0c25067635482bf05c60b9c19380b50162008c2c9819d05ce0afc2c982e3064e02d40588023065216ec38b864b051634d2194c2bf064e06c426c82e3015a1744017814915de3bec2b9852c857f0b8417182e7064e02d405880230652106c1d483cf07b61a1434382be87b70b8c173802307b63b1c5e743a99a52358c69c8d671ada1a1c344871711ba082c58040b5815a008c1938a59016a0ea417382e30bbe16541ed841b14c10f6e011832707b616ec38b86370c950f6e01183270d0e360438b85aa87530adc33d86871a8e16e42ca40ad864e02b40588629064e02b405886a904e303a41ed40ad85ca0c9c01182b70d0e351c34280ad05e6063c17782eb065209c438b86ad002610b468c8d291a7235042e1820b0752285c0bd861120c2059c1cb46ad8b261aa683081b08b272ff42c984dd1da6300a34dc0b10c5302d452c42bf9b0234bc69d8d7d0b56082c15f441b883606c2036c04b011e021c274854700d906c601186a11f8e1a84193806f004618a415b82e30b761a6c17281b11d8e1a9a0d8c48703611a86343869b0d3f152c2c2469b8d360ca41cb4617830e185a34dc0231dd21a1c72046758026185e0748a168b77185c2dd828f051634aa2ddc5bb1c8d19ce00b81de8cd718ec37d4633804632ea314c66b0c660ada2dac5b50c520a0c1448c5c8cdf008c835443588ae004c21a466980ce00c2331c73d07a914f6119853c8cab274c00989848b6b16d4314426d919609b41418e76893b0e6c24e434b8caa0d2a135c8cb04d635122e5cd490b9635a2305c49b0caa354a138c60b1a8609c469545b5987e09f461d43f19d120a2471f427784fa34b20c7c18f07e209dc1388d34881316d413e84088cbb0dd480b4409881232e232ac28304d6350a31bcd35051635b230bce551aea0a2474d427384e6191a056c617015a09dc31b464b9b0e3aa41448e5a82eb05d456a80d3153d191e67d8cf904e233fa31bc2711a6116be01185ae8c6b181c66a43e787ce0aba2e5c26b1ab102b60568d4886b70d6c2e545e3851236640758cb88b5f0cc438645518cd211da197c171065e3e421fbc5a707ed14663f2868c893f028c0ac44398e1618d438843f78b5e0fda1b1c4a506c50b3626f82cc846b0e3411a4045808a42c21fac0230e210dbe26e836e84bb028c12e43eb841e127a027c023009d0a6e11e85e2827f08f409f4235844e0a6a094c2bb0251035626e844307ea03dc07880d51da907ce27380df0c6d05be0b78aee81d320bc3e68725002603a43088a6881d31c9400980e90c2229c2074c7250026008c3088a7920fa03a44c383eb1326280c0158a75128608d4359839281d314cc22184eb0e4a004c45884e10afe008c0a7808102c603a452286c9026e146453a84e7066609ec74e8ce71d0623dc0478f6704663f3a074c0130e4a058c040814f0a66110c2bb88b109c2008c51483f70aa207cc30a8a7506d60fd40748acf146a2c6421c45518e4a1c4c0098023142a023c1918ce719b232ac66884e7085a06d43408ce119d610642a846118a92008c2c286b71102184438884bf0d0e0f7a31bc66d0b7107ce33281f28c23152401183ef0e22184431ac6f308c10fde230829d0e190fd636780ed01990fae00983f707d60fd450183931e0628d230ccbef01022742309cbef002629922f9cb7101a62f222dac8d319710fe61fc8a2e8b332fcc0098a6882e70e5c20681728b272ff42708bf487bb019c1ee45638ac6164c67b80fb1b19164e07a91068abf16646fa8d9501e232b2006c55f001a16d42c94333866600aa2c9c5931929129600984a50cde28da2d8c4e70b7112961f983f5016d0cce2ef84e70b0a3de428d851d094a0ccc268856f0a0223da199c1a306661acc2a240038abe000c2c985b11929177e273857d8cda0cdc2dc455f8abe15f2232caf909c22bea19bc0df0055090e23283370506090a232c3371bde0a246e041f388ca18540f945d5993e328c1038c9c8a23144416245b99dce13521e2c03f078916d62d8875b001916c63ad86748b57351c1718d728b37383468f82891b91164e07a80ef1905157e079855e8afb340c07e8672876302441d845618ac20c3a2b2c04902ca021a2b1cdf51a3e03b46ca44c78afa131a2b0c37706190f5e009898887ab0f5c00983d48abf1d6c68180eb1aad15660bf84131f2d126e7428d6304da39d2133c267093511fe13388728663099c198433384ce0cca090c47f024109e6133827885970b2c090415b82b604822a1c2670b35060e13381828a7b099c813453784ce40d212ec26704b9093e1278120809f013c0904109821204821b2c3650241)) (q (ReplayFast.packedGroup 6 0x31e41144009804600d4029826f18f20db40118da91d1a39f43138009000219440f085ed061a1644119819280a7008c01a8e8d0002014c14c8d6b00ba03b46d4405d80460136033804c80a700d400084fd1ee100d6000803509360a4201ac023000239f411680230a12160c029803519bd014e01180010a120c5c313800900a6398c2f68591054e36a2029c001009613a48334035804600042848317054635ac63c803501d6398c6d482eb0ce2139c0d280e6806b008c00480010546086c04a8d6a8013008c0008035040a014c0058d6b001236a428480ef1d4a0814274842e80a7008c0008035040a00246d4800b0a4a337a01ac023001236a474681cb0046000474680091b52081401a8185011e398c1078ea7091e03d47524035800200d4321802302d60814000803500a201a474680090ca231e473e80531d4e083c731806b0a46158436e4053804605946dd816b040a000401a805100d20d7c75580091b5231e42eb84cd053604fc32084890eca1e3c75084690ab901360978e10806b008c0048da91d1a03b46b5400980460814000800919be013401a8e8d04da09ba01ac023000201346b5820500ba00d43078e63062e0a4473e8627012a0b4c1248795100e014c0f58e9a80a7008c2f540358046002466f8001009a35ac01a8ea70422398c17580b908920d3473e8e9b1d2e0ef473981bb0c4e02541ae82d5049a23ec6dd807b0ad21e3a026c0511f6d0116000804b20ea019c045854f09023ee2005c317054500260008205009608ec83a40018046393c02280010012002c66f8067009a10ec15b80a305ca139c072404d8046081463c84af1d4e082c1b6400b8046085c1098209039d00260118045001210ec00580379fc2337a005c023009a398c022800908763a3472780371192002c3c180530eee3a842e781d2809b008c004804511aa000427380608017008c004843b1d1a000472788c9089a018a004c0231c22008c0268cdf008a00040618009056e0174005818b1cc6017c101861f11323a6c16d81e90f12201c23c88171d4d062e011850118f2097202ec0230bda179c0e6400b8046000402e8023009a337c72784830efe20142e1804500120adc05180c30002139c274860d01ca11c400580151d423b3475540098046030c0268cdf0002011472781dd00c60a4c3ba8e7d0012398c273818a83bb139c28740c380460aec0268cdf008a0bac7318ffd00020b943c488071cfa189c1778e9b102e01763448ea680a7014c061404d8046393c02290f51b7601041ed8001009a11a42478ea70b86179c454404d8046154a000c023008a393c3288ea500ba337c03381dd000243d411c822307b636ec75380410b86179c678877f100a1834234846d0116013475040018046011402e8cdf087608942818023008a017466f8e8d087608ac7278ea7008e0b1c11d8f1908d209e4000423b804613ca112c023044908ae011823d044b13cc1fe41dd8046393c0ee8e8d11aa08541038ea70456398a0eec023040a393c63c90f504463a9c1058e6303820bac70a9011000a17fc1bb8375087e11640b582b7011e01840ee85448447008c033886104460adc02391010b19088e03380a305ca16f44cc8ed32222023a0e7ce8d039b3a9c3078e6280bb008c72781cf00ba008c7528ea70b8622b202ec023039e017474680451c9e183c73181cd044639f20e6c209006e00243ba81cc8447008c752829301f235aa0e7c02300ba3a340e7823b062d073e328868a80bb008c07e8ea4808b008c0228e8d1b5201740e5c0f119bd018e011848300c63a9c2238ea080bb008c0228e8d0446393c11282d700ba01ac73182070a0e1e0c3bb81cb00c63a8422381cf1d4d072e01180470396235216bc22504460114328868d047a12ba112c3ab008b008c111804519be0b7411282d71d490db61148e6285af078c2ab422580460b746d48223052639f43208795100e0b5c313804519be12f41b68ea700de196c11285ed1cc50b76011804507b6337a022c023044636a472784bf00460a4c73e86410f1e3bf42418ea7008a3a8422380f31d49088e0118da90876147c3448023056e10ec7278c791d4e088c10282170416337c2338e628447008c6b585f900460adc21d8c7905ba088c233c2e1201213a4273846702d6023a16ec0231c9e3a9c2e18d6b007a0b722a9c239085e3842292c0eb1ad5147e0118da91ad603bc7524519899a0a62284c0231c21140e1138e6284db008c10682191cc62c0c753421f809609b410f859d03bd09ae0118fc1004609ac13e82831a5d13de0118e0e8073008c01c44ef804622da0e8c02303a112d602380990cd1089603582248953149432041a9828206bc17e81a8893708b418b418f8046063a20ec68716b10d4e1a98ce31d5a11c4758435386a633842398eae86a711bc1a9441b924612d2200c59f0a6d0a3e2e588c711990a1e1438e111bf20a0c6914287850e0a3c25442879bde0a1c68c434b89360d2c30543f184ca2cac7c643db84720c5a1d4c3a902ee1b1a1d4c6d513f10e0653c801318090d465fd801314e1099e26e8266865b26cc4e0840113ad0ca603785188227008427b81130db90c5e037832c80ff02cc2bd83171082110c03f43278a7602042a98126857f29f40748a5e831b140c76c818c838706fc0e188d4851742742ba426d843e) (ReplayFast.packedGroup 6 0xac00481b502620134057818700e20e0400782cd14462eb4041812c80e305dc038400980aa0024098c8c3035500262828009009b24d40d540098056117409980af00aa239c0048a23074e13940bb80770262046402686548013141441e800882ef02cc24a84430fba4262099c89f035504b61c4810a819f0e3c08540558de20154015878511ee264c067801307960c840d5889707ca2192067c66f0c7604b435186f111ee061c13a869b0cb235ec038c6e30355015626580550056004c2828a4f09be226c3c2812d0cde28e42ec8993062625ec4ba8a2c80ab01540158417132627040408a49030e0e4c2828bc7179202cc066865900e22e740cd80c7067617ca064ca590542273a02fc083021500b6016801707e100ae02f802b0026228c0d58a6a80bf03a4015c05f14ae00ac55c80cf17ea2fb40598993139a04cc0bb80c9178905de52b87cd17e200ac55c8993139a06dc0bf878682671acc0c68177178900ae0158bf5019f24b40d5402b80be033c52b8171032e3b2c3b78827005e00ac26c8bed0266184a0bfc6a31d6a2e9a02fcb7903ae01bc5fa8199132607cc1838bc5082605fc35982a30dee12fc1f7805f04b20a2c1aa82da8333295c0eb8bed0af62fd4366817105ba152c2c2802b09b2184c0cc82850942144c47b86eb05a1075e5bc8a57125a075c830812d0cde2f145d385d906261b3459c876b03ce10c45f688af06c90c1e52b8177139a0b7455c8bed03e615ec30980b3094207ac0c6c3c70d461afc0c68bf083d71bbc2bf8177079e241c25f875d03d61ef216ec2dd178a1bdc52b89cd032e0fbc35188d9060d075e20a81d685bb295c4e682dd032e273452b8bf51eda0c1e59a8bf085bb1bc409686a311b220545f841ad97f62b04417802b0b32250c60041338cae3e82085c1ad00260c1c57e82dd105e2be429d813315f6042c2bd80cd06d62bfc0aac44102a90c1e0d68013105e119457c82dd213e2bec57f807f823a01fa16ec1ad00260b744cb854b15f620bc57c85851326139c5408afd050a250c3598af685bb06b40098b0106e606aa0d6ca0b035a185c50a41ad941619d4507882f141a0dcc096866f035a11dc2a886a3060e284a03ecdfd00fa36d2111c13f00da11bc0ee41a18342088c23982dd05e50bfe11c847f034900e641580388047008c20d42f3804610f2177c02307cd0a1e0118286851f008c14741c38046070a175c023089d0b76011840885b7008c2da42d780463c5a056c02301590a2e011828a8487008c12142d5804611e2169c02306b50b3e01183f68597008c1e242b7804610e2157c02306950a9e0118f968547008c2ac429b80460d62149c0231f5109e601183de8243008c09041db8046076a139c023124109be011852681bb008c06e426d8046145a134c023124509760118268849b008c13741a180460682124c023090d08f601183a48477008c59841ad804606b211cc023087508ce01190c4845f008c20f422b80461bfa112c0231fa9088e0118fd68437008c6a3421180463d42101c023055d07ae0118c4083d3008c69c41e58046358a0f0c0231ac907760118e8683a7008c6b641cf8046384a0e6c0231c91072e01182b68377008c6e241a5804623520c9c0231bfd062e0118c54830b008c1e0417b80463a2a09fc0231d1104be0118d668187008c64240bb8046346205cc02319b502860118dd6811f008c6f7408b8046329a03dc0231aa101b60118cce80d3008c67f406780460ef2031c0231b210186200847e80bf008c0bf8413078501760118e0c80a7008c0bd80f304e501362a5816c808b06441d8403789f60f5201ac93d002622c2004cbf715762fb447389ce8003008c01a80091d1a0004754803719be03c407b8da91ad613240118099017a2cdc02882ff11a900de0118037008e00d400484e9097e079411982ca806f008c01a80091d1a00047548d6b04de03b42e68da8806b008c0048e8d1d4a03ec6b580f51b5203f401b400980460004754804519be19fc0048ea68017008c2f74009804601346d480670012398c2f4803500023aa41798053001635ac708889901423a6c02e8e4f056e00f42e18cf1114a1dfc40282390c1a11a4256808e80bb008c148822f1cfa0b3c1b3403580460004754800b1ad600247318205006a393c340867f1d4a2d6407c805919be38440b3806c809b008c0058d6b0002013475440538046002c6b580011d520c5c0228cdf045e0adc2628da9009b03bc2f840458046002c6b580011d5203e42f8400b80460004754867f0046011466f800b1c9e14240008ea9098239f40048e631d4e12fc011821109061dd4783847d101a18146d4400b845a002a022c509008e3cec880403580460004754820b0cfe3a9a004c009004600043408ea88013008c0008ea90176337c2fd8ea501e622ec6d4400180120eac01a8317045a000201ac02300123a9400080351ad6011407c804d19bd011601180351ad6002475280ef1b5100d601180091d4a00041518e8d006a03d46d440358046000415180090ca200d466f868f0002002411b8044806b008c00082a300a50026011800919be00d4029ce8d01ee35ac0788da901320b040004009800208cc011805d1cc6002403380351d1a014c73e862704de000402584b3095e11a42428ea71d4217040ce83ea80bb008c01a805304de)))) (q (q (q (ReplayFast.packedGroup 6 0x600080590d0e002a012c49b00b1002e34280da800301640298001062e12fc00580c3051a08b4319400b897e016418b8053001601ec25f8059062e081402980010b5e0aec17082e305ce0b940f481e503a60094034407b897e016418b805301d601ec11682d303a20b9444c84c50a8602c203dc053097e0164005831680a7016403786870d0a014c20e8451208a00542a382a9044207fa036c4990055016625f80dd00b20934051818e80b3037402c806d0406142c16a812680db02e403680590d060a3c274802b0e6a01ec23880f703c102e602c806d01ba142c051868302fa13a41ab804480db01b406183210d3501ee036811f02f5016602c80b9027e03e403d40b981fa03dc097405980da02e407d80c280a7014c06d82eb16b20162029c0530215039622a8ecd07e9014e06d806f00a62d6416b8015002e00bc072405381b6078c0378b59097e0164029814b05360b4c07980ef0185052e822801702b1014e0298054816302c4138869a8287022c650823b196632c40a0c623006d031604b80c4827b0bdc1584039807213ba09dc13d01ad047e23881dc81bf06ec10a84f681b7125c179802a81af050c25540d58a8e00aa01bc5c5006e18f205fc081139d02b655e801313fd029641780088133260400989ce80bf174406b405194ee004c601402f866600ba022c05f005500be022802f0396139c02887050b0a0bb47ee851d0dea134404c80bd0036116a028c02f07e9011602281bf005e139c1fa88f70bc209ea027c051017d0116273802f008a013c0ce849b0d1e1314126404f89ce00bc2c2851d0e0a1342022c4e71dd220bc022804f094e029411b823105820032052c5d70c3a14bc2fa84d4809f139c77384d0808b139c02285850a96162c33f86650cbe175c01780a5037e06d406d81a308420504160824c808b0ccc022882f0bae139c774802f049a08c430e87051fb90116273802f10921a42017c4e7005e19dc2dc833709ce00bc33b858b0b7201140d38505084e2c6437b8585093e14742678571023d0116273802f0b0a2184273857d005e19dc27385850a3a133c2b8856f0a36011406b903c808b139c01785850a3619dc28e84cf0ade0f64769802b16b21144342804504462c6425f826f042101162288b1904e612fc0568203055e10b41e48355093900be28284e701aa118c0158b5908a20bcc09d80450cf616e414a858b11320d4c2c28ee9005e14742a581a3099e15bc81e83d1032203fc196807f178e0f3c58c404581aa04ec0a5804509ce1a4c2318b5908a214142c2851d01be013c0ad842708520d7c1a3415b809e139c2c5804501aa069c312800c809f139c06a846316b2114434985850a3a2c6429a804e829707040df812681bf1994315814a808b139c34986650c5603542318b5908a200ac1a980450b0a3ba428e854b01be08cc0a5c40f081614d42ee804e81bf04ec27380d508c600ac5ac850507a2064407f832d00fe24c4230404589ce1a4c2c585850a3a148402280df1dc6134206fc4f50b6e168433280a503460a742ba407f89c201fa022c4e701aa118c5ac845100560d4c09d8505008a037c1a18066827701bc7b1412d86ba0d7c1a6833d0276056a093c195047e042a06ac12701aa12fc18a41279632139c0968127029619ec336815584060b6c06b414b89ce052a096c4e7025a052e1ed8692825b17642ee84e70cf6080c112825d0a6a1b842948034824f06fc15286930c56199420581bf0de6116c1f740df89ea035e0c18b1881ab139c06a81671e2503562738b591eb63d9a04fc6bf07e9026e0e0907b0296156a02ac2ef0435013e0d08497005501365278013179100d60278013006a027c282804c806b00d40278013146a01541f980d501ae13a4015835108ba026c79881790272049a06bc04f0026013206ac04f0026013406f80d50ca200d40278013146a015406b83511f421fbc3b987ab08be049e1c980111489037e26e835081ab00d40278013146a015406b835116b212841c08577105e00ac22e84db04be110c29987e90fd61f7c3af84b10cd611d202ac04f0026280c41780550099013e52f804f024e2b02027c04f036627544178a5f06a202cc01a8b810056193c03f838116b2139c04f807181a60c74088404f94be3b6c1c0804f013e161c1a8802b0166139c1f4404f86a2297c76d83810af200d45c085410056002406a8a93181100d60278035045d013e15f83510bbe027c250882f005601bc0388393002615ec0598c09035a264c4ea882103d60e0458c82c3009d027e53a8013180101c606f807114be2fec2bd812d1582104c04f81f313aa3004059882f0056035429d8081070205541b5412d80e2297c0cb8127805e2fec2bd84e709d23004015826702ee301206fc12d00262fec037817f1866302405980df0b6230040cc8ac108260c3c3a684bf1aba1c5c6a940df825a004c5fd80b300de06340bf8c331812031c06f8ac102e206648478c010e2e139c74a40df818e04b40098bfb00de06346198c090826027c06f89d51802049c2508a7f1dd6130c015871709d23a4a093c0b30e7e1f7409388111f863c4401580c700ee11042a384e903923bea0ccc4951cb906360968013105e193a0bfc0350cc2199c099c45b056d04c6417802a825b297c038c013186601360748a7c801309d4282813300aa) (ReplayFast.packedGroup 6 0x4016880f00b601c6113821d0f3232943268dc2805b0e6c6f68c5306f60de4016810b0ab6086410a8ca51b8601ac0b5804b010d00b61bc837b073637b421583e3047a0e64000820503e2089c10e8389194a00b434b8090805b370c241877f100a170c1f18fa5035200b4703832d01023fc202dc80f07da0814004832480a7385c6e382151be101361bd837506ee0de478a8727087e15b40c58c53030a0e6c022c0a500e201140658034808b011403d80e900b602945ac800b0a7602040a78b35005e013405484dd149200242bd80b302220dac22090590232029c39f87510eba04044388adf018e05bc02940a7814a016c5ac800b010214ec0548a490af600bc02680b306d6110482c81190012011403d8a7f167a194c07c80810a760dac22284dd0942334c08487d50fb61f7c39d8001096e3dbc41240a58152011403d805b023a03a4524807f0261016e02d804500f5016e02d800b0d3e029a02dc0a7005e013422e80a91326016c0298713014a1a9c548405b814e03a4017805b0152013408d811d09d6264c524857b014a0ea41b7411b814e2924004811100e2099c55581b302350476528801317950446516801316e101a600080688213137c193410385c204f201cc0390aa903f62d982ce81171774045406180c20a6207dc0010d6503de00683f48057124c01540eb890a00aa072c61b0055038e248802a817f122c01540b18a9a00aa056c9bd002625e2054cbc700262932053c9c1002625ea052c6d3155502665fe801314e5024e1eb89d681132ebc0098a4680f72f3c0098a5480e32474009889a80bf0f844a0405791fe004c44a40438386076a00fc1450689002602f8009003e010c01780ad00262fdc02b83990576109c0488001105e2c6401583f5086a039c3c88f3517fe110c6d5405f80ae007c021802f00a21bbc00480ad0b02004c5fb82bb012227441978b3517fd015e00f8001005e1acc0264023823a0262004c01f001200bc01181b70099008e009801f005e2fdc4c989d1000220bc58c802b013e20845ff401f80ae042c00f882f01a602cc18d802280af000415d81c702110116000837080471374022802b020632f412f401f8012004c0218bfd003e0004359882f0046264c5e3802b0fde02fc34e84df0e92254c01a838b0215007e009804317fa0ffc0b885a30261002600980a500be152c2e482bb001212ec073805700f602dc1ff801f00b613a439b802a80af0aec00484bb01ce10a40098057080a117c3b7882700e22ff432b805b077d01c606984dd0222002c6d64057801205c4069801317522ebc2bd84a10cae016c2638630803f0aec21480d300f60ffc00f893e801304c402b8009005e0142004c4690026002202bc0130e2600bc5fb84e10166017c23482bb00e206cc76b8b371db62ffc02b8d1c80e3004c0178bf701662eac20386c900b60aec22b80ad02e2435c09c83bf211e1db41638c3480bf004c021802f00be01c46018bab17ee016c09b86c9080e20bc015853b01122ffc5ac84d90166186405381530232024c77a8034814f1d443ab85970e8a1c6412083b68113004c017807f17ed01c6021801300e22ea45fe86c9080e016c32b871910b2209c011407180be04c4059807080bf010c0178013137a275c04c89d100b61cdc098405b8dd6015600088f68087004c0524023905e03da00fc407080a02da00ac0010241003658c800180020154006400180020054011862d04c6005c00f8043105e0222021c001002a008c31682630086059c2c440438a8e152c3174023897e015410185dd0a7a000200ac00100be015425f8015097e0154101815504b2008c11282db000219e4308882f005e00d401580a9076a181c1dc810b0546089c18840238d0612fc02a800109fa005607d826a80030154000800d85da0fd437a86f706be0bfa001c6150651000625f882f0c9213b4228802b001a000402a820302aa03ac00a83ef02fa028c00186831fa611c408f85e31905005602a827902661184017800d040602a40aa82db105e1924276845100560d84381805b0aea14b407e80a7030209ac0fc8683024d003625f801503b2003441780e5105e00ac0df81ab07220d341af835d006a02c46bc802319221b84646402388e202046c28d610086343200ac82f0c92077c00b800d00aa00ac09f86b7021600d418f80830c6900360df86450c920154341812f1056077c0068015002e04cc2308433005604fc1aa814b093e0bec04582a300463f74071414b80020114195413f800201541f7817d0216020c19541338b521ac415b412f8c8a1854099411f800209f41418c7e81d7047c07582771aa9047e0f081cd04fe077202fc5dd0a79015618b822d00de03ec02a833100be0bb202ac4bf00a9041e74080131f2503ee07d802b01fb137c270802f072a2fda07dc4d9105903e629f808109ba128430180ef0fd61d0c3f08b3d096e0edc32884f081ef108c01540f389c600aa077c7810c723cb40a840eb85060a2471e40dd9b8232740788d8880d301bc58c81c70c2a01a422d40db8a9e00aa061c45d020d02e611385be8117144433982c480d30694034825280f727d40098aa280d312fc11c4065829201941cb4059811e022c10c84f680a72e740098a38800312fc00040259466004c5be400b89d200aa000c0250002072c02c806f0b5d)) (q (ReplayFast.packedGroup 6 0xddc35580b9202e389418085e50c4e365c32084bd0f2a201c87e865a803f001415a8007004e114c1018de70382037c102805b00a6197400f839d0bf6011418783410969009e10782071b950066003800501be0ad4102806b0002006403d8053004e005c17b80a303f6163c0704027840a006400282b500d601dc00380df00a610ac00b874d1f4e09a4804900b1ff210442ff8363009a135c004853102d6009454c8b151365005e022839b002d006600282b5040a19741d98375003e16a42fe85fb00a61d341a48fa50e421a9a002c205069a0064002882b0bba009c01c852b0a7a0ac2013c205058a016c1bb844900ce00b2002c03b00320d340038205006e001414c805b056602e402e808a800b00dc01d8019069a001c102824d006202ec01e9009031601ac02581bf06f60104013809b000a023401f812c807b001c17b803c800b001413240418176012c1ee803d81da018a018c24d00d6012c1af81bf00820ddc01e803104aa095c1288045002e3fe41cd81bd1c2e387470c8e1b0d323c6c09480568083093480481fb0e9a0bd402280170736346c0768d92807b0d7c1bc835d00e100de01d8019069a001c1028059006e093408182b1014607ec59790ab0b4e163c2a2403785320d7c0a182191c46389c70280371bcd00ee1028039050e02740274019800e0d3400c81b0806f0e7c0a04019806e0d7c01d8019040a20ac2ee835d0a7a0ba4162803d041e34846f38e05012a0af41cf8160807b37546888dd10d32043c0c4839f06723c943db832307a500ee6ed820f1c4d00de01b8219057100de6ec820d195d0066050820f09ed001e6fb80071ba6082c6e0834d003100ce7fa8794803337dc00383091ba6006415d820b1b820d7c6fe8205006600dc2ee853d058900de0008007061237dc6e9820b1b820d7c6fe808f1bf2081400c82bb006637b434c81b90e9a01141cd8df105fa37ec3478f1b086e18446f980350c0e03aa019cded011e00e46ee8293014a20ac68a835d012a05846da4019841637041af8dfd011e081400c8033105634541ae834d1b6a37b4149810f0076062464387a50c7e048c27c82c900f900ce102820b1b8200646ee803906be37f40478df90c460d341498036803309840d8400798a237dc04782050032007c6f6800706d20ddc1bc805b1be20e6c0228ebb00660ad46e0806b1ff21044020803d1eee090a01ec08f07360a7c68a8363007a062416c8db50eea0d8479283351bf901060328238806709841af8a1c800f006400f808f040a40248099011056a0ac46fd8007105640e41af8df9052637f43108036803f08141ba834d20120ad200cc019069a023c6f6801f008a029c1cd83771be1007e024808f003237dc1028399003e001c0ab874d05660c046ee8dfb00ce189c6fc803706be37f2003c007043e12e433e806d0162036c1cb401f873236d46f6820506d20ddc3a781570f4a1e9c25c835f05be0a5c6f98dfd0b82096c34c86070d49006602481c11bee023c15a806b00320dd41bb8ded00b6014c1cd804502ae09641218047007e007c01840199b6a3704020806b18a2081480b90230b5237ec05480ab0692006408a8033011a05ac1cb40ab9b820aec1cc80ab00021d32055c0391bba0b641d18246815308146da8dc1008237b408780a7073202a417a8301007237740628d8c815300040ab40a79bda023c1028045005a0e6c17a8df080930704628820506ba0ad403581650092029c80b8397069e02340198113029a11ec06c8fff05ea00b2053c35d056a01ac02481c1011e0dd41bb8ded00a60e6c022803f054d02966fc86631011019e0e082ab056201ac02586f705950176052805b00720174022840d000e0c0c18081c1014e01ac80b85fd00ce080c02382cb0ad602a41cb815f02d63c52054c04700d608d4043406780d6070402582cb007e15ac2b78067015600c4304812c814f00e41588059056a0d7c4158143043238947138e230c4e00da052c05b00ba0114206901900e630bc0e2879a80e7016c206901f00e6406418082130106157c06e80bf06ba05b4072817281231a0c0d2405d80b60e6402e406180b601761bb802d80b60914016804500ba018c1cf8d8a80bb00b402d804505260174078823a80bb011480c805d21aa13da02ec215203201ac0b48039038201140308091073e062c0e7822909520172048cdbf01170494033c82b00cb08a434740618072080c025835f00c203b46894061808a0e7c04b81cf020a1c4c212813b00ca035a016c05b007201141498ddf0502363c016806080b708f40338044805b314c0788ca500d640648118e051c0e12a41148e02802f005c17b83ad0a89005e0228193005a016c70280171c0201ee17a80b880b7016c016c02d0215016e6c78ded00b601860768d1680b737b41d780f51c0500b66f68ca50562084c0308dc2802f0f8c11e839900020e6c02d810b005a0a446e18017042e329200bc2e118a601ac8059009000a17fc1328017087e05ac043405b8002078c016c02d073637b41f1823d0732000417c82f700b607bc0fb81f50216086410a8ca51b86012c1af808b094604342b280718ace045a02dc39b1bda0f8c11e82f70732070402d810b043208546528dc30096405c0a385fd0e3a1a9a02dcded057610ac000820500e20c92016c39b1bda10ac1f1823d0732) (ReplayFast.packedGroup 5 0x24c40598c8c803b008402a816300390096002830a801f00140a781b5001e009403f802705e203fa013c005029e2cd2012c00b000a053c0da858a801f00140a781b50026009c06a800f17ee03cc2c6400f800a053c0da8013157604d40b8802511d61db43c0802b1db6003a015c00500262aec09a80351f1e042c0a783830191009e009802711ce00bc5fb4027800a004c55d4025800a1432008c0110089008e042853b0c0e2a340604019805e2742002c9930c222d840028009002603fc00c89b316ca3ad400fc6a301ed0066037801f00320086006813302c60ca200fc029003602f413c401981ee180c05780ff006a001400986a30ba60c4c74080690262042c18c80230fad00161c380050832052403780f702c6003407e81c308b61b6c0fb80b4800b0e0c08580350012004c006802f01ee04c404f8017000a1a8c30383a116fd001e03785490016039434a86930c56199c15686e90a52001c235401780120092003c5db005500165bd800914b100060008005000e0d7c07b40078baa001c104820d1b81001e000819f1ba50016002858901c608140b5844a800300141028001000e4064025806b070a021a003c001040a001400c82b10a32005c0228007069a016c42d805d00e6328200cc017008a00142fb8205060a2c0c574822b165d005e0008005040a0e6400c8b03002d00661cc8001000a08141588519002f0d340304007800a00042eb85f7040a005c00c8d8d0562157c41585370a32111c6fc8ddd1be6188c04b85c7000e07f415d8b42800f377431180070066092a00cc005000217dc1028b0311be0d3402d4017811e000400285f7040a4064035900b09fa13fc02280070a32442420180431be20cfc00b4007811e3774149839d06fa37c2000c00718a2023c00285f7040a128c00c8b030002134c6f881af003e005c3a6902f201607fc651855f00ea020c05f401f86ea32d410081fd049e00841bf83cd07761c8a00cc0050bee08140d2801f0cba0dd45748018803f00140d285f7040a016c1bb88df202e0066341855e800f00140038019003e157c80c837506ee016a00fc005000e08142fb88df15d20dd402d4019800a0244003c005040a2c0c00382d50ac5001e10280050bee02740038fb30401001e00c82f5003e08140028b03004e03741368375000d009e00082f9053e14540024019813a081400285f70031007e00280010e9a17dc10281ec80333ecc0ff40078426005c6544005800e00140138453056a081400c80390406007c10a8dbf189a08a46e48fe11b1212a46e785fb0d56197402d401f800a080c1028039056a001c013845318b2379c1148e21003e))) (q (q (ReplayFast.packedGroup 4 0x97a00dc131002f00bc0038021003200a412f80810fd6007c00a853f01dd001e01780e9001a04c4337809900a2001c12f801f013e006a003c007006a04c4074800d0cde0264270802f00a2017c07b86a300aa1bcc12480c701a2034c05b801713262bbc0498089020e04dc03c80230036000c085400781d200bc0c380510062024c00380d1132602da003c007030e03a404c802f00a2017c12f8033003f1fa476e801f109d001e0c380e90062024c04c802f00a2137402f800b000e44441c680e702ea12942148dac806304c4074818700be00c4019c0cb003500c601780e9030e014422e809903aa1f6c1c3873b11c60222016c0fb008900ae61980448053006426e8020800300041fc402780021f22012c001113d00860008a5a803b000451d401b800229ea00cc00114b1005e0008a36802b000452e4013800225f2007c00114c100260008a2e800b00044fc40038d76000c00a40018262000429f8005001204ac66b4009a19600060078005002600044c68abf005e2af455d80b3019a020c0674001804a003c01a80050012004c00b81b5136600040858383015a0b3400c400180de000200bc54b070a005c2c4838f0a96059c0ae801b0039005e01a800900262d94166802f002d006e01a810b0c0e020c00985a50b5a00a400d848d017a) (ReplayFast.packedGroup 2 0x844738017000a031c19d40038c2204c4003801b018e00bc01080d1000a264c0098001001e009400c8029006a1b0c006805501ee092437986a315de007409b8079002a000c011810a803704c4003801b0026002c002800f005e008400c89430059002e0178007004200640cb802722223b6c0058015003e)) (q (ReplayFast.packedGroup 1 0x1dcc0058005059a1eac008801c801b000c0c380350a72001c00c802f004200ac830801d0d8a00340098993000a034409c83fb01850036001802f000e) (ReplayFast.packedGroup 0 0x988003030e00d401780070042006400680010012097c00b87ef0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25722 : (runProg 6 (evenMask 217) (s25722,get4 s25722 0) p25722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h8 h16 h64 h72 h78 h90 h92 h96 h102 h112 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3724,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,(R Z5067 u78 78),Z986,Z986⟩,⟨Z1587,(R Z5771 u96 96),Z1587,Z1587⟩,⟨Z2626,(R Z7345 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z159 8),Z4096,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1108,(R Z5198 u96 96),Z1108,Z1108⟩,⟨Z1873,Z6718,Z1873,Z1873⟩,⟨(R u120 Z2876 120),Z7608,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4384 u96 96),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1191,(R Z5381 u96 96),Z1191,Z1191⟩,⟨Z2177,Z6893,Z2177,Z2177⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z663 109),(R (R Z4913 u78 78) u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1412,(R Z5548 u96 96),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7024,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1020 92),(R (R Z5094 u78 78) u102 102),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1619 u96 96),(R Z5827 u102 102),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2682 49),(R Z7383 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4152 u78 78) u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1132,Z5247,Z1132,Z1132⟩,⟨(R u45 Z1892 45),(R Z6766 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2942,Z7778,Z2942,Z2942⟩⟩,⟨⟨(R Z483 u26 26),Z4520,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u8 Z1215 8),(R Z5446 u102 102),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u107 Z2230 107),(R Z6927 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨Z750,(R Z4956 u96 96),Z750,Z750⟩,⟨Z1474,Z5657,Z1474,Z1474⟩,⟨(R u113 Z2508 113),Z7109,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3849,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R Z5131 u78 78),Z1042,Z1042⟩,⟨Z1731,Z6065,Z1731,Z1731⟩,⟨(R Z2759 u62 62),Z7429,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4212,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1152,(R Z5274 u96 96),Z1152,Z1152⟩,⟨Z2018,Z6794,Z2018,Z2018⟩,Z2999⟩,⟨⟨(R u107 Z548 107),(R Z4586 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1286 90),(R Z5470 u96 96),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2270 107),Z6962,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5002 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1515,Z5695,Z1515,Z1515⟩,⟨(R u49 Z2525 49),(R Z7295 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3934 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1091,(R (R Z5156 u78 78) u96 96),Z1091,Z1091⟩,⟨(R u107 Z1815 107),Z6350,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2817 120),Z7534,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4316,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1175,Z5316,Z1175,Z1175⟩,⟨(R u8 Z2062 8),Z6856,(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u64 Z3063 64)⟩,⟨⟨Z602,Z4652,Z602,Z602⟩,⟨(R u92 (R u90 Z1349 90) 92),Z5507,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u45 Z2309 45),Z6987,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3454⟩,⟨⟨Z936,(R Z5033 u102 102),Z936,Z936⟩,⟨(R u126 (R u90 Z1563 90) 126),Z5732,(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨(R u113 Z2557 113),(R Z7323 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z992,(R Z5074 u78 78),Z992,Z992⟩,⟨Z1591,(R Z5787 u96 96),Z1591,Z1591⟩,⟨(R Z2649 u56 56),(R Z7362 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z189 u72 72),Z4120,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1112,Z5213,Z1112,Z1112⟩,⟨Z1879,Z6724,Z1879,Z1879⟩,⟨(R u120 Z2885 120),Z7654,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4480,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1195,(R Z5394 u102 102),Z1195,Z1195⟩,⟨(R Z2203 u110 110),Z6910,(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩,⟨⟨Z688,(R Z4920 u78 78),Z688,Z688⟩,⟨(R u92 Z1447 92),Z5558,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R Z7053 u16 16),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3814,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 Z1024 92),(R Z5101 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1623 u96 96),Z5851,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2700 49),Z7399,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4160 u78 78) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1139,Z5257,Z1139,Z1139⟩,⟨(R Z1939 u102 102),(R Z6771 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R Z2971 u26 26) u62 62),Z7791,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z500,Z4544,Z500,Z500⟩,⟨(R u120 Z1234 120),Z5453,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u107 Z2238 107),Z6937,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3318⟩,⟨⟨(R Z772 u111 111),Z4960,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1490,(R (R Z5664 u96 96) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2512 113),Z7141,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1065,(R (R Z5138 u78 78) u96 96),Z1065,Z1065⟩,⟨Z1749,Z6118,Z1749,Z1749⟩,⟨(R u126 (R u120 Z2771 120) 126),Z7454,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R u8 Z304 8),(R Z4224 u102 102),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1156,Z5284,Z1156,Z1156⟩,⟨Z2032,Z6806,Z2032,Z2032⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z557 107),Z4600,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1306,Z5475,Z1306,Z1306⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6966,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,Z3399⟩,⟨⟨Z895,Z5009,Z895,Z895⟩,⟨Z1519,(R Z5710 u96 96),Z1519,Z1519⟩,⟨(R u49 Z2529 49),(R Z7301 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4054,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1096,(R Z5162 u78 78),Z1096,Z1096⟩,⟨Z1837,Z6418,Z1837,Z1837⟩,⟨(R u120 Z2821 120),Z7570,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z351 u72 72),(R Z4330 u96 96),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1179,Z5320,Z1179,Z1179⟩,⟨(R u120 (R u112 Z2092 112) 120),Z6864,(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u92 Z610 92),Z4682,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1360,Z5525,Z1360,Z1360⟩,⟨(R u109 Z2322 109),Z7004,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3460⟩,⟨⟨Z959,Z5041,Z959,Z959⟩,⟨Z1575,Z5742,Z1575,Z1575⟩,⟨(R u49 Z2579 49),(R Z7328 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3767,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z999,(R Z5081 u78 78),Z999,Z999⟩,⟨Z1611,Z5799,Z1611,Z1611⟩,⟨(R u120 Z2659 120),(R Z7366 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4130 u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1122,Z5219,Z1122,Z1122⟩,⟨Z1883,Z6729,Z1883,Z1883⟩,⟨(R (R u120 Z2890 120) u128 128),Z7660,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u1 Z423 1),Z4492,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1199,Z5419,Z1199,Z1199⟩,⟨(R u43 Z2216 43),(R Z6918 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩,⟨⟨(R Z695 u16 16),Z4934,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 (R u90 Z1454 90) 92),Z5566,(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u49 Z2491 49),(R Z7059 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1028,(R Z5106 u78 78),Z1028,Z1028⟩,⟨(R u64 Z1640 64),Z5978,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2719 113),Z7414,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4178 u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1143,Z5261,Z1143,Z1143⟩,⟨Z1964,(R Z6775 u16 16),Z1964,Z1964⟩,⟨(R u126 (R u90 Z2979 90) 126),Z7803,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z512,(R (R Z4558 u96 96) u102 102),Z512,Z512⟩,⟨Z1266,Z5457,Z1266,Z1266⟩,⟨Z2242,Z6941,Z2242,Z2242⟩,Z3324⟩,⟨⟨(R Z776 u111 111),Z4968,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1500,(R Z5672 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2516 113),(R Z7174 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1071,(R Z5142 u78 78),Z1071,Z1071⟩,⟨(R Z1778 u102 102),(R Z6246 u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2787,Z7458,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z309 8),Z4243,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1160,Z5292,Z1160,Z1160⟩,⟨(R Z2044 u111 111),Z6822,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4620,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z5482 u102 102),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u107 Z2278 107),Z6973,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3432⟩,⟨⟨Z906,(R Z5014 u96 96),Z906,Z906⟩,⟨Z1533,(R Z5717 u102 102),Z1533,Z1533⟩,⟨(R u113 Z2549 113),(R Z7307 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4068,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1100,(R (R Z5169 u78 78) u102 102),Z1100,Z1100⟩,⟨Z1853,Z6434,Z1853,Z1853⟩,⟨Z2828,Z7574,Z2828,Z2828⟩⟩,⟨⟨(R u8 Z359 8),Z4336,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1183,(R Z5330 u96 96),Z1183,Z1183⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6871,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u45 Z622 45),Z4728,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1385 u28 28),(R Z5532 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2326 109),Z7009,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3465⟩,⟨⟨Z970,(R Z5058 u78 78),Z970,Z970⟩,⟨Z1579,(R Z5755 u96 96),Z1579,Z1579⟩,⟨(R u113 Z2602 113),(R Z7335 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1008,(R Z5088 u78 78),Z1008,Z1008⟩,⟨Z1615,(R Z5817 u102 102),Z1615,Z1615⟩,⟨(R u120 Z2666 120),(R Z7373 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4144 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,(R Z5225 u96 96),Z1127,Z1127⟩,⟨Z1887,Z6742,Z1887,Z1887⟩,⟨(R u49 Z2902 49),Z7708,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z459,Z4511,Z459,Z459⟩,⟨Z1206,Z5424,Z1206,Z1206⟩,⟨(R u43 Z2225 43),(R Z6923 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3237⟩,⟨⟨(R Z746 u16 16),Z4946,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1466,Z5576,Z1466,Z1466⟩,⟨(R u49 Z2499 49),Z7070,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1032 92),(R Z5127 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6037 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2731,Z7420,Z2731,Z2731⟩⟩,⟨⟨Z272,Z4192,Z272,Z272⟩,⟨Z1147,(R Z5268 u96 96),Z1147,Z1147⟩,⟨Z1969,Z6781,Z1969,Z1969⟩,(R u90 Z2988 90)⟩,⟨⟨(R u43 Z531 43),(R Z4566 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1279 u26 26),(R Z5464 u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2250 43),Z6950,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4978,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1509,(R Z5684 u102 102),Z1509,Z1509⟩,⟨(R u113 Z2521 113),(R Z7183 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R (R (R Z5149 u78 78) u96 96) u102 102),Z1082,Z1082⟩,⟨(R Z1782 u102 102),(R Z6274 u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2809 u56 56),Z7479,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z340,Z4256,Z340,Z340⟩,⟨Z1165,Z5302,Z1165,Z1165⟩,⟨Z2049,Z6849,Z2049,Z2049⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4638 u102 102),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1345 90) 92),Z5491,(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u45 Z2301 45),Z6977,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3437⟩,⟨⟨(R u90 Z923 90),Z5023,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R Z1545 u26 26) u62 62),(R Z5725 u102 102),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u113 Z2553 113),(R Z7315 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4083 u96 96),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1104,(R Z5180 u78 78),Z1104,Z1104⟩,⟨Z1862,Z6586,Z1862,Z1862⟩,⟨(R u120 Z2869 120),Z7599,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u8 Z366 8),Z4376,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1187,(R Z5373 u96 96),Z1187,Z1187⟩,⟨Z2155,Z6886,Z2155,Z2155⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z634 45),(R Z4909 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1394 92),(R Z5542 u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2336 45),Z7017,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3491⟩,⟨⟨Z981,(R (R Z5063 u78 78) u96 96),Z981,Z981⟩,⟨Z1583,(R (R Z5762 u96 96) u102 102),Z1583,Z1583⟩,⟨(R u113 Z2613 113),(R Z7339 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z988,(R Z5070 u78 78),Z988,Z988⟩,⟨Z1588,(R Z5773 u96 96),Z1588,Z1588⟩,⟨Z2628,(R Z7347 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z160 8),Z4100,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1109,Z5208,Z1109,Z1109⟩,⟨Z1875,Z6719,Z1875,Z1875⟩,⟨(R u120 Z2878 120),Z7612,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u8 Z376 8),Z4398,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1192,Z5384,Z1192,Z1192⟩,⟨Z2178,Z6895,Z2178,Z2178⟩,(R u126 Z3189 126)⟩,⟨⟨(R u109 Z664 109),(R Z4914 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 (R u90 Z1441 90) 92),(R Z5550 u96 96),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u112 Z2479 112),Z7027,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1021,(R Z5095 u78 78),Z1021,Z1021⟩,⟨(R Z1620 u96 96),(R Z5836 u102 102),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u49 Z2688 49),(R Z7388 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4154 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,(R Z5248 u96 96),Z1133,Z1133⟩,⟨(R u45 Z1899 45),(R Z6767 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2946,Z7782,Z2946,Z2946⟩⟩,⟨⟨(R Z484 u26 26),(R Z4524 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u8 Z1218 8),Z5447,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u107 Z2232 107),(R Z6928 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3263 u111 111)⟩,⟨⟨Z752,Z4957,Z752,Z752⟩,⟨Z1475,Z5660,Z1475,Z1475⟩,⟨(R u113 Z2509 113),Z7110,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R Z5132 u78 78),Z1044,Z1044⟩,⟨Z1742,Z6066,Z1742,Z1742⟩,⟨(R (R Z2760 u56 56) u62 62),Z7430,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4214 u96 96),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1153,(R Z5276 u96 96),Z1153,Z1153⟩,⟨Z2020,Z6797,Z2020,Z2020⟩,(R u43 Z3005 43)⟩,⟨⟨(R u107 Z551 107),(R Z4588 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1287 90),(R Z5472 u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2271 107),Z6963,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3394⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5003,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1516,Z5697,Z1516,Z1516⟩,⟨(R u49 Z2526 49),(R Z7296 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3962,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1093,(R (R Z5157 u78 78) u102 102),Z1093,Z1093⟩,⟨(R u107 Z1818 107),Z6402,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2818 120),Z7535,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z348 u72 72),Z4326,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1176,(R Z5317 u96 96),Z1176,Z1176⟩,⟨(R u112 Z2080 112),Z6857,(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u92 Z603 92),Z4663,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u90 Z1351 90),Z5521,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 Z2310 45),Z7001,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3455⟩,⟨⟨Z941,(R Z5035 u102 102),Z941,Z941⟩,⟨Z1572,Z5735,Z1572,Z1572⟩,⟨(R u113 Z2558 113),(R Z7324 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z993,(R (R Z5078 u78 78) u96 96),Z993,Z993⟩,⟨Z1592,(R Z5790 u102 102),Z1592,Z1592⟩,⟨(R Z2650 u56 56),(R Z7363 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4122 u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1113,(R Z5214 u102 102),Z1113,Z1113⟩,⟨Z1880,Z6725,Z1880,Z1880⟩,⟨(R (R u120 Z2887 120) u128 128),Z7655,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z406,(R Z4484 u102 102),Z406,Z406⟩,⟨Z1196,(R Z5396 u102 102),Z1196,Z1196⟩,⟨(R Z2204 u110 110),Z6911,(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩,⟨⟨(R Z692 u16 16),Z4922,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u92 Z1448 92),(R Z5560 u102 102),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R Z7055 u16 16),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3817,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,(R Z5103 u78 78),Z1025,Z1025⟩,⟨Z1627,Z5861,Z1627,Z1627⟩,⟨(R u113 Z2708 113),Z7402,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,(R Z4164 u78 78),Z244,Z244⟩,⟨Z1140,(R Z5258 u96 96),Z1140,Z1140⟩,⟨Z1950,(R Z6772 u16 16),Z1950,Z1950⟩,⟨(R (R Z2972 u26 26) u62 62),Z7792,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u90 Z501 90),Z4552,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u120 Z1240 120),(R Z5454 u96 96),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u107 Z2239 107),Z6938,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3320⟩,⟨⟨(R Z773 u111 111),Z4963,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1492,(R Z5665 u96 96),Z1492,Z1492⟩,⟨(R u113 Z2513 113),Z7145,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1067,(R Z5139 u78 78),Z1067,Z1067⟩,⟨Z1754,Z6182,Z1754,Z1754⟩,⟨(R u120 Z2773 120),Z7455,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u8 Z305 8),Z4228,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1157,(R Z5286 u102 102),Z1157,Z1157⟩,⟨Z2038,Z6809,Z2038,Z2038⟩,(R u107 Z3028 107)⟩,⟨⟨(R u107 Z558 107),Z4609,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 (R u90 Z1334 90) 92),Z5478,(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6967,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3412⟩,⟨⟨Z896,Z5011,Z896,Z896⟩,⟨Z1521,(R Z5711 u96 96),Z1521,Z1521⟩,⟨(R u49 Z2530 49),(R Z7302 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1097,(R Z5164 u78 78),Z1097,Z1097⟩,⟨Z1840,Z6422,Z1840,Z1840⟩,⟨(R u120 Z2822 120),Z7571,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4331 u96 96),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1180,Z5321,Z1180,Z1180⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6866,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3105⟩,⟨⟨(R u92 Z611 92),Z4684,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1371,Z5526,Z1371,Z1371⟩,⟨(R u109 Z2323 109),Z7005,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3462⟩,⟨⟨Z960,Z5044,Z960,Z960⟩,⟨Z1576,Z5751,Z1576,Z1576⟩,⟨(R u49 Z2587 49),(R Z7330 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,(R Z5082 u78 78),Z1001,Z1001⟩,⟨Z1612,Z5804,Z1612,Z1612⟩,⟨(R u120 Z2660 120),(R Z7367 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z194,(R Z4132 u78 78),Z194,Z194⟩,⟨Z1124,Z5221,Z1124,Z1124⟩,⟨Z1884,(R Z6732 u16 16),Z1884,Z1884⟩,⟨(R (R u120 Z2891 120) u128 128),Z7661,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4502,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1201,Z5420,Z1201,Z1201⟩,⟨(R u43 Z2218 43),(R Z6919 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3211⟩,⟨⟨Z696,Z4937,Z696,Z696⟩,⟨(R u92 (R u90 Z1455 90) 92),Z5569,(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u49 Z2492 49),(R Z7060 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z3822,Z35,Z35⟩,⟨(R u92 Z1029 92),(R Z5108 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R (R Z1646 u16 16) u28 28),Z6005,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2720 113),Z7417,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4180 u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1144,Z5262,Z1144,Z1144⟩,⟨Z1965,(R Z6777 u16 16),Z1965,Z1965⟩,(R u126 Z2983 126)⟩,⟨⟨(R u43 Z516 43),(R (R Z4560 u96 96) u102 102),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1275 u26 26),Z5458,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2244 43),Z6942,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3325⟩,⟨⟨(R u112 Z810 112),(R Z4969 u96 96),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1503,Z5677,Z1503,Z1503⟩,⟨(R u113 Z2517 113),(R Z7175 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1072,(R Z5145 u78 78),Z1072,Z1072⟩,⟨(R Z1779 u102 102),(R Z6250 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2801,Z7459,Z2801,Z2801⟩⟩,⟨⟨(R u8 Z310 8),Z4244,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1161,Z5295,Z1161,Z1161⟩,⟨(R Z2046 u111 111),Z6823,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z587 u16 16),(R Z4624 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1341 90),(R Z5485 u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2298 45),Z6974,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3433⟩,⟨⟨(R Z907 u26 26),(R Z5015 u96 96),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1540 u26 26),Z5719,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u113 Z2550 113),(R Z7308 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4080,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1101,(R (R Z5171 u78 78) u102 102),Z1101,Z1101⟩,⟨Z1856,Z6438,Z1856,Z1856⟩,⟨Z2830,Z7584,Z2830,Z2830⟩⟩,⟨⟨(R u8 Z360 8),Z4346,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1184,Z5339,Z1184,Z1184⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6872,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u45 Z625 45),(R Z4905 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u92 Z1387 92),Z5536,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2327 109),Z7010,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3467⟩,⟨⟨Z971,(R Z5059 u78 78),Z971,Z971⟩,⟨Z1580,(R Z5758 u96 96),Z1580,Z1580⟩,⟨(R u113 Z2603 113),(R Z7336 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,(R Z5090 u78 78),Z1016,Z1016⟩,⟨Z1616,(R Z5820 u102 102),Z1616,Z1616⟩,⟨(R u120 Z2671 120),(R Z7374 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4146 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1128,Z5229,Z1128,Z1128⟩,⟨Z1888,Z6758,Z1888,Z1888⟩,⟨(R u113 Z2928 113),Z7772,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z466,Z4512,Z466,Z466⟩,⟨(R u8 Z1207 8),Z5425,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u107 Z2226 107),(R Z6924 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R Z747 u16 16),Z4951,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1467,Z5585,Z1467,Z1467⟩,⟨(R u49 Z2505 49),Z7073,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1033 92),(R (R Z5128 u78 78) u96 96),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6042,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2734,Z7425,Z2734,Z2734⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4196,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1148,(R (R Z5269 u96 96) u102 102),Z1148,Z1148⟩,⟨Z1996,Z6784,Z1996,Z1996⟩,(R u126 Z2989 126)⟩,⟨⟨(R u107 Z542 107),(R Z4568 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1281 90),(R (R Z5465 u96 96) u102 102),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2251 43),Z6953,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4991,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1510,(R Z5686 u102 102),Z1510,Z1510⟩,⟨Z2522,Z7261,Z2522,Z2522⟩,Z3602⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨Z1083,(R (R Z5150 u78 78) u96 96),Z1083,Z1083⟩,⟨Z1784,Z6298,Z1784,Z1784⟩,⟨(R Z2810 u56 56),Z7483,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z341,(R Z4274 u96 96),Z341,Z341⟩,⟨Z1166,Z5311,Z1166,Z1166⟩,⟨Z2050,Z6850,Z2050,Z2050⟩,(R u107 Z3045 107)⟩,⟨⟨Z593,(R Z4640 u102 102),Z593,Z593⟩,⟨(R u92 (R u90 Z1346 90) 92),Z5493,(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u45 Z2306 45),Z6978,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3439⟩,⟨⟨(R u90 Z926 90),Z5026,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u90 Z1550 90),(R Z5726 u102 102),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u113 Z2554 113),(R Z7318 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u8 Z147 8),(R Z4084 u96 96),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1105,(R Z5182 u78 78),Z1105,Z1105⟩,⟨Z1863,Z6713,Z1863,Z1863⟩,⟨(R u120 Z2870 120),Z7600,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u8 Z369 8),Z4379,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1188,(R (R Z5374 u96 96) u102 102),Z1188,Z1188⟩,⟨Z2174,Z6888,Z2174,Z2174⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z657 109),(R Z4910 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1395 92),(R (R Z5543 u96 96) u102 102),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2338 45),Z7020,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3493⟩,⟨⟨Z983,(R Z5064 u78 78),Z983,Z983⟩,⟨Z1584,(R (R Z5765 u96 96) u102 102),Z1584,Z1584⟩,⟨(R u113 Z2614 113),(R Z7340 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R Z5072 u78 78),Z989,Z989⟩,⟨Z1589,(R Z5776 u96 96),Z1589,Z1589⟩,⟨Z2644,(R Z7348 u16 16),Z2644,Z2644⟩⟩,⟨⟨Z161,Z4110,Z161,Z161⟩,⟨Z1110,Z5210,Z1110,Z1110⟩,⟨Z1876,Z6722,Z1876,Z1876⟩,⟨(R u120 Z2879 120),Z7652,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4472,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1193,Z5389,Z1193,Z1193⟩,⟨Z2201,Z6897,Z2201,Z2201⟩,(R u126 Z3193 126)⟩,⟨⟨(R Z665 u78 78),(R Z4915 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 (R u90 Z1442 90) 92),Z5553,(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z7029,(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3811,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,(R Z5096 u78 78),Z1022,Z1022⟩,⟨(R Z1621 u96 96),Z5840,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2693 49),(R Z7389 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4156 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1134,Z5252,Z1134,Z1134⟩,⟨(R u109 Z1930 109),(R Z6768 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2968 u26 26) u62 62),Z7783,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z485 u26 26),Z4532,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1223 u56 56),Z5448,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u107 Z2233 107),Z6933,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 Z3271 64)⟩,⟨⟨Z755,(R Z4958 u102 102),Z755,Z755⟩,⟨Z1477,Z5662,Z1477,Z1477⟩,⟨(R u113 Z2510 113),Z7112,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1063,(R Z5135 u78 78),Z1063,Z1063⟩,⟨Z1743,Z6073,Z1743,Z1743⟩,⟨(R u126 (R u120 Z2762 120) 126),Z7432,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4216 u96 96),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1154,Z5279,Z1154,Z1154⟩,⟨Z2021,Z6800,Z2021,Z2021⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z554 107),(R Z4592 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1292,(R Z5473 u102 102),Z1292,Z1292⟩,⟨(R u107 Z2272 107),Z6964,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5004 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1517,(R Z5708 u96 96),Z1517,Z1517⟩,⟨(R u49 Z2527 49),(R Z7298 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4050 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1094,(R Z5158 u78 78),Z1094,Z1094⟩,⟨(R u107 Z1827 107),Z6406,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2819 120),Z7567,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z349 u72 72),Z4328,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1177,Z5318,Z1177,Z1177⟩,⟨(R u120 Z2081 120),Z6858,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u92 Z605 92),Z4664,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u90 Z1353 90),(R Z5522 u96 96),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2311 45),Z7002,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3456⟩,⟨⟨Z957,Z5036,Z957,Z957⟩,⟨Z1573,Z5737,Z1573,Z1573⟩,⟨Z2575,(R Z7325 u16 16),Z2575,Z2575⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z995,(R Z5079 u78 78),Z995,Z995⟩,⟨Z1609,(R Z5793 u102 102),Z1609,Z1609⟩,⟨(R Z2651 u56 56),(R Z7364 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z191,(R Z4124 u78 78),Z191,Z191⟩,⟨Z1114,Z5215,Z1114,Z1114⟩,⟨Z1881,Z6726,Z1881,Z1881⟩,⟨(R (R u120 Z2888 120) u128 128),Z7656,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z4486,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1197,Z5400,Z1197,Z1197⟩,⟨Z2205,Z6912,Z2205,Z2205⟩,(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩,⟨⟨(R Z693 u16 16),(R Z4927 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1449 92),(R Z5563 u102 102),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),(R Z7056 u16 16),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1026 92),(R Z5104 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u64 Z1629 64),Z5953,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2714 113),Z7406,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,(R Z4166 u78 78),Z247,Z247⟩,⟨Z1141,Z5259,Z1141,Z1141⟩,⟨Z1955,(R Z6773 u16 16),Z1955,Z1955⟩,⟨(R u126 Z2973 126),Z7797,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4554 u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1248 u72 72) u96 96),Z5455,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u107 Z2240 107),Z6939,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3321⟩,⟨⟨(R Z774 u111 111),Z4965,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1494,(R Z5666 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2514 113),Z7146,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1068,(R (R Z5140 u78 78) u102 102),Z1068,Z1068⟩,⟨Z1755,(R Z6234 u16 16),Z1755,Z1755⟩,⟨(R u126 (R u120 Z2775 120) 126),Z7456,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u8 Z307 8),Z4232,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1158,(R Z5289 u102 102),Z1158,Z1158⟩,⟨Z2041,Z6812,Z2041,Z2041⟩,(R u107 Z3031 107)⟩,⟨⟨Z559,Z4611,Z559,Z559⟩,⟨(R u92 (R u90 Z1335 90) 92),Z5480,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u107 Z2276 107),Z6968,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3417⟩,⟨⟨(R Z904 u26 26),(R Z5012 u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1522,(R Z5714 u96 96),Z1522,Z1522⟩,⟨(R u49 Z2531 49),(R Z7303 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1098,(R (R Z5165 u78 78) u102 102),Z1098,Z1098⟩,⟨Z1849,Z6426,Z1849,Z1849⟩,⟨(R u120 Z2823 120),Z7572,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4332 u96 96),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1181,Z5324,Z1181,Z1181⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6869,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u45 Z3119 45)⟩,⟨⟨Z613,Z4690,Z613,Z613⟩,⟨(R Z1383 u28 28),Z5529,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2324 109),Z7006,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3463⟩,⟨⟨Z962,Z5046,Z962,Z962⟩,⟨Z1577,(R (R Z5753 u96 96) u102 102),Z1577,Z1577⟩,⟨(R u49 Z2588 49),(R Z7332 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,(R Z5085 u78 78),Z1002,Z1002⟩,⟨Z1613,Z5806,Z1613,Z1613⟩,⟨(R u120 Z2661 120),(R Z7368 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4135 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1125,Z5223,Z1125,Z1125⟩,⟨Z1885,Z6736,Z1885,Z1885⟩,⟨(R (R u120 Z2892 120) u128 128),Z7675,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4504,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1203,Z5422,Z1203,Z1203⟩,⟨(R u43 Z2223 43),(R Z6920 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u64 Z3213 64)⟩,⟨⟨(R Z697 u16 16),Z4940,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1459 92),Z5571,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u49 Z2495 49),(R Z7062 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1030 92),(R Z5112 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1678,Z6006,Z1678,Z1678⟩,⟨(R u113 Z2725 113),Z7418,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4186 u78 78),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1145,Z5265,Z1145,Z1145⟩,⟨Z1966,Z6779,Z1966,Z1966⟩,(R u126 Z2984 126)⟩,⟨⟨(R u43 Z519 43),(R Z4562 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1276 u26 26),Z5461,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2245 43),Z6943,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3326⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),Z4973,(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1506,Z5679,Z1506,Z1506⟩,⟨(R u113 Z2518 113),(R Z7176 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5147 u78 78),Z1076,Z1076⟩,⟨(R Z1780 u102 102),(R Z6258 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2804,Z7464,Z2804,Z2804⟩⟩,⟨⟨Z318,Z4252,Z318,Z318⟩,⟨Z1163,Z5297,Z1163,Z1163⟩,⟨(R Z2047 u111 111),Z6824,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4626 u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u90 Z1342 90),(R Z5487 u102 102),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2299 45),Z6975,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3434⟩,⟨⟨(R Z908 u26 26),(R Z5018 u96 96),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1541 u26 26) u62 62),Z5722,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u113 Z2551 113),(R Z7309 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4081 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1102,(R Z5175 u78 78),Z1102,Z1102⟩,⟨Z1858,Z6442,Z1858,Z1858⟩,⟨Z2831,Z7597,Z2831,Z2831⟩⟩,⟨⟨(R u8 Z363 8),Z4348,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1185,Z5354,Z1185,Z1185⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6884,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u45 Z627 45),(R Z4906 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u92 Z1388 92),Z5539,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z7012,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3488⟩,⟨⟨Z979,(R Z5061 u78 78),Z979,Z979⟩,⟨Z1581,(R Z5760 u96 96),Z1581,Z1581⟩,⟨(R u113 Z2604 113),(R Z7337 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1017 92),(R (R Z5092 u78 78) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1617,(R Z5822 u102 102),Z1617,Z1617⟩,⟨Z2678,(R Z7375 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z226 65),(R Z4148 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1130,Z5232,Z1130,Z1130⟩,⟨Z1889,(R Z6764 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2934 113),Z7776,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z472,(R Z4514 u96 96),Z472,Z472⟩,⟨(R u8 Z1209 8),Z5428,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u107 Z2228 107),(R Z6925 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R Z748 u16 16),Z4952,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1468,(R Z5653 u96 96),Z1468,Z1468⟩,⟨(R u113 Z2506 113),Z7078,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1035 92),(R Z5129 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6050,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2756 u56 56) u62 62),Z7427,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4198,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1149,(R Z5270 u96 96),Z1149,Z1149⟩,⟨Z2006,Z6787,Z2006,Z2006⟩,(R u126 (R u90 Z2990 90) 126)⟩,⟨⟨(R u107 Z545 107),(R Z4578 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1283 90),(R Z5466 u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2252 43),Z6959,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4992 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1513,Z5690,Z1513,Z1513⟩,⟨(R u49 Z2523 49),(R Z7293 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨Z1089,(R (R Z5151 u78 78) u96 96),Z1089,Z1089⟩,⟨(R u43 Z1789 43),Z6302,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2815 120),Z7503,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z343,(R Z4276 u96 96),Z343,Z343⟩,⟨Z1167,Z5313,Z1167,Z1167⟩,⟨(R u8 Z2053 8),Z6851,(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z3047⟩,⟨⟨(R u92 Z597 92),(R Z4648 u102 102),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z5496,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u45 Z2307 45),Z6979,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3451⟩,⟨⟨(R u90 Z927 90),Z5028,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u126 (R u90 Z1552 90) 126),(R Z5729 u102 102),(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨(R u113 Z2555 113),(R Z7320 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4088,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1106,(R Z5191 u78 78),Z1106,Z1106⟩,⟨Z1866,(R Z6715 u16 16),Z1866,Z1866⟩,⟨(R u120 Z2872 120),Z7601,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u8 Z372 8),Z4380,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1189,(R Z5375 u96 96),Z1189,Z1189⟩,⟨Z2175,Z6889,Z2175,Z2175⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z659 109),(R (R Z4911 u78 78) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1397,(R Z5544 u96 96),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7022,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3495⟩,⟨⟨Z984,(R (R Z5065 u78 78) u102 102),Z984,Z984⟩,⟨Z1585,(R (R Z5767 u96 96) u102 102),Z1585,Z1585⟩,⟨(R u113 Z2616 113),(R Z7341 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z990,(R Z5073 u78 78),Z990,Z990⟩,⟨Z1590,(R Z5778 u96 96),Z1590,Z1590⟩,⟨Z2648,(R Z7350 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R Z188 u72 72),Z4112,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1111,(R Z5212 u96 96),Z1111,Z1111⟩,⟨Z1877,Z6723,Z1877,Z1877⟩,⟨(R u120 Z2882 120),Z7653,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4476 u96 96),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1194,(R Z5391 u102 102),Z1194,Z1194⟩,⟨(R Z2202 u110 110),(R Z6901 u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u126 Z3202 126)⟩,⟨⟨Z677,(R Z4918 u78 78),Z677,Z677⟩,⟨(R u92 (R u90 Z1443 90) 92),Z5556,(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),Z7031,(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1023 92),(R Z5099 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R Z1622 u96 96),Z5842,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2694 49),(R Z7390 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4158 u78 78) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1137,Z5255,Z1137,Z1137⟩,⟨(R u109 Z1931 109),(R Z6770 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2970 u26 26),Z7787,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),Z4542,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u120 Z1231 120),Z5451,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u107 Z2234 107),Z6934,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64)⟩,⟨⟨Z758,Z4959,Z758,Z758⟩,⟨Z1489,(R Z5663 u96 96),Z1489,Z1489⟩,⟨(R u113 Z2511 113),Z7137,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,(R Z5137 u78 78),Z1064,Z1064⟩,⟨Z1744,Z6085,Z1744,Z1744⟩,⟨(R u126 Z2769 126),Z7453,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z300,Z4220,Z300,Z300⟩,⟨Z1155,Z5282,Z1155,Z1155⟩,⟨Z2022,Z6801,Z2022,Z2022⟩,(R u43 Z3016 43)⟩,⟨⟨(R u107 Z556 107),Z4596,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1293,Z5474,Z1293,Z1293⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6965,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3397⟩,⟨⟨Z883,Z5005,Z883,Z883⟩,⟨Z1518,(R (R Z5709 u96 96) u102 102),Z1518,Z1518⟩,⟨(R u49 Z2528 49),(R Z7299 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4052 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R Z5159 u78 78),Z1095,Z1095⟩,⟨Z1833,Z6414,Z1833,Z1833⟩,⟨(R u120 Z2820 120),Z7569,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z350 u72 72),(R Z4329 u96 96),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1178,(R Z5319 u102 102),Z1178,Z1178⟩,⟨(R u120 (R u112 Z2083 112) 120),Z6863,(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,(R u92 Z3098 92)⟩,⟨⟨(R u92 Z608 92),Z4672,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u90 Z1358 90),Z5523,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2312 45),Z7003,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3458⟩,⟨⟨Z958,Z5039,Z958,Z958⟩,⟨Z1574,Z5740,Z1574,Z1574⟩,⟨(R u49 Z2576 49),(R Z7327 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z996,(R (R Z5080 u78 78) u102 102),Z996,Z996⟩,⟨Z1610,(R Z5795 u102 102),Z1610,Z1610⟩,⟨Z2652,(R Z7365 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R Z192 u72 72),(R Z4126 u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1115,Z5216,Z1115,Z1115⟩,⟨Z1882,Z6728,Z1882,Z1882⟩,⟨(R u120 Z2889 120),Z7658,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4488,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1198,Z5405,Z1198,Z1198⟩,⟨(R u43 Z2214 43),(R Z6917 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 (R Z3209 u110 110) 126)⟩,⟨⟨(R Z694 u16 16),Z4931,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 (R u90 Z1453 90) 92),(R Z5565 u102 102),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u49 Z2490 49),(R Z7057 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,(R (R Z5105 u78 78) u96 96),Z1027,Z1027⟩,⟨(R u64 Z1634 64),(R Z5966 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2718 113),Z7411,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z256,(R Z4168 u78 78),Z256,Z256⟩,⟨Z1142,(R Z5260 u102 102),Z1142,Z1142⟩,⟨Z1962,(R Z6774 u16 16),Z1962,Z1962⟩,⟨(R u126 Z2978 126),Z7798,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4556 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1254,(R Z5456 u102 102),Z1254,Z1254⟩,⟨(R (R u107 Z2241 107) u111 111),Z6940,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3322⟩,⟨⟨(R Z775 u111 111),Z4967,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1497,(R Z5671 u96 96),Z1497,Z1497⟩,⟨(R u113 Z2515 113),Z7149,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1070,(R Z5141 u78 78),Z1070,Z1070⟩,⟨Z1756,(R Z6242 u16 16),Z1756,Z1756⟩,⟨(R u126 Z2778 126),Z7457,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u8 Z308 8),Z4241,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1159,(R Z5291 u102 102),Z1159,Z1159⟩,⟨(R Z2043 u111 111),Z6820,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u107 Z3033 107)⟩,⟨⟨Z565,Z4612,Z565,Z565⟩,⟨(R u92 (R u90 Z1336 90) 92),(R Z5481 u102 102),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u107 Z2277 107),Z6971,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3418⟩,⟨⟨(R Z905 u26 26),(R (R Z5013 u96 96) u102 102),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1527,(R Z5716 u96 96),Z1527,Z1527⟩,⟨(R u49 Z2532 49),(R Z7304 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4064,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1099,(R (R Z5166 u78 78) u102 102),Z1099,Z1099⟩,⟨Z1850,Z6430,Z1850,Z1850⟩,⟨Z2827,Z7573,Z2827,Z2827⟩⟩,⟨⟨(R u8 Z357 8),Z4334,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1182,Z5326,Z1182,Z1182⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6870,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z618,Z4692,Z618,Z618⟩,⟨(R Z1384 u28 28),Z5531,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2325 109),Z7007,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3464⟩,⟨⟨Z967,Z5055,Z967,Z967⟩,⟨Z1578,(R Z5754 u96 96),Z1578,Z1578⟩,⟨(R u49 Z2591 49),(R Z7334 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R Z5087 u78 78),Z1005,Z1005⟩,⟨Z1614,Z5815,Z1614,Z1614⟩,⟨(R u120 Z2665 120),(R Z7372 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4142 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1126,Z5224,Z1126,Z1126⟩,⟨Z1886,Z6739,Z1886,Z1886⟩,⟨Z2893,Z7701,Z2893,Z2893⟩⟩,⟨⟨Z455,Z4509,Z455,Z455⟩,⟨(R u8 Z1204 8),(R Z5423 u102 102),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u43 Z2224 43),(R Z6921 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u64 Z3220 64)⟩,⟨⟨Z724,(R Z4942 u96 96),Z724,Z724⟩,⟨(R (R u92 Z1464 92) u96 96),Z5574,(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u49 Z2496 49),(R Z7063 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,(R Z5114 u78 78),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6007,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2726 113),Z7419,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z267,(R Z4188 u78 78),Z267,Z267⟩,⟨Z1146,Z5267,Z1146,Z1146⟩,⟨Z1967,Z6780,Z1967,Z1967⟩,(R u126 (R u90 Z2985 90) 126)⟩,⟨⟨(R u43 Z522 43),(R Z4564 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1278 u26 26),Z5463,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2246 43),Z6944,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4976,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1507,(R Z5681 u102 102),Z1507,Z1507⟩,⟨(R u113 Z2519 113),(R Z7179 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1078,(R (R Z5148 u78 78) u96 96),Z1078,Z1078⟩,⟨Z1781,(R Z6262 u16 16),Z1781,Z1781⟩,⟨Z2807,Z7475,Z2807,Z2807⟩⟩,⟨⟨Z320,Z4254,Z320,Z320⟩,⟨Z1164,Z5300,Z1164,Z1164⟩,⟨(R Z2048 u111 111),Z6833,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4628 u102 102),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1344 90) 92),Z5488,(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u45 Z2300 45),Z6976,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3436⟩,⟨⟨(R u90 Z920 90),(R Z5020 u96 96),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R Z1544 u26 26) u62 62),Z5724,(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨(R u113 Z2552 113),(R Z7311 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3654⟩⟩,⟨⟨⟨Z141,(R Z4082 u96 96),Z141,Z141⟩,⟨Z1103,(R Z5177 u78 78),Z1103,Z1103⟩,⟨Z1859,Z6458,Z1859,Z1859⟩,⟨(R u120 Z2867 120),Z7598,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u8 Z365 8),Z4360,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1186,(R Z5363 u96 96),Z1186,Z1186⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6885 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u45 Z628 45),(R Z4907 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1391 92),Z5541,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2334 45),Z7016,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3489⟩,⟨⟨Z980,(R Z5062 u78 78),Z980,Z980⟩,⟨Z1582,(R (R Z5761 u96 96) u102 102),Z1582,Z1582⟩,⟨(R u113 Z2605 113),(R Z7338 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R Z5093 u78 78),Z1018,Z1018⟩,⟨Z1618,(R Z5825 u102 102),Z1618,Z1618⟩,⟨Z2681,(R Z7377 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4150 u78 78) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1131,Z5234,Z1131,Z1131⟩,⟨Z1890,(R Z6765 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2937 113),Z7777,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z477,(R Z4516 u96 96),Z477,Z477⟩,⟨(R u8 Z1213 8),Z5430,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u107 Z2229 107),(R Z6926 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R Z749 u16 16),Z4955,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1471,(R Z5655 u102 102),Z1471,Z1471⟩,⟨(R u113 Z2507 113),Z7098,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R (R Z5130 u78 78) u102 102),Z1038,Z1038⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6054,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2757 u56 56),Z7428,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4210,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1151,(R Z5271 u96 96),Z1151,Z1151⟩,⟨Z2017,Z6788,Z2017,Z2017⟩,(R u126 (R u90 Z2991 90) 126)⟩,⟨⟨(R u107 Z547 107),(R Z4580 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1284 90),(R Z5467 u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6960,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5001,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1514,Z5692,Z1514,Z1514⟩,⟨(R u49 Z2524 49),(R Z7294 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3890,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1090,(R (R Z5154 u78 78) u96 96),Z1090,Z1090⟩,⟨Z1807,Z6314,Z1807,Z1807⟩,⟨(R u120 Z2816 120),Z7507,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z346,Z4314,Z346,Z346⟩,⟨Z1168,Z5315,Z1168,Z1168⟩,⟨(R u8 Z2056 8),Z6852,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z3052⟩,⟨⟨(R u92 Z599 92),Z4650,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5498,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u45 Z2308 45),Z6980,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3452⟩,⟨⟨Z932,(R Z5030 u102 102),Z932,Z932⟩,⟨(R u126 Z1554 126),(R Z5731 u102 102),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u113 Z2556 113),(R Z7321 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4092 u102 102),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1107,Z5193,Z1107,Z1107⟩,⟨Z1870,Z6716,Z1870,Z1870⟩,⟨(R u120 Z2873 120),Z7602,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4383 u96 96),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1190,(R Z5376 u96 96),Z1190,Z1190⟩,⟨Z2176,Z6892,Z2176,Z2176⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z660 109),(R Z4912 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1401,(R Z5545 u96 96),Z1401,Z1401⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7023,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3496⟩,⟨⟨Z985,(R Z5066 u78 78),Z985,Z985⟩,⟨Z1586,(R Z5768 u96 96),Z1586,Z1586⟩,⟨(R u113 Z2617 113),(R Z7344 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25722 ok25722)
