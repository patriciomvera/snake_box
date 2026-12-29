import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s30123 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 198933) (lf 8319478382252080) (lf 3589)) (node (lf 15277104901262) (lf 7470652178059288) (lf 15277104901262) (lf 15277104901262)) (node (lf 95803) (lf 14519710525452) (lf 95803) (lf 95803)) (node (lf 38427) (lf 7329638200133644) (lf 38427) (lf 38427))) (node (node (lf 27017941639) (lf 211273) (lf 27017941639) (lf 27017941639)) (node (lf 14103629321) (lf 23395327006) (lf 14103629321) (lf 14103629321)) (node (lf 50684064) (lf 31733923948) (lf 50684064) (lf 50684064)) (node (lf 124611) (lf 13488094214158) (lf 124611) (lf 124611))) (node (node (lf 7259957204161670) (lf 42807320) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8468585999) (lf 34135407656) (lf 8468585999) (lf 8468585999)) (node (lf 5984586550283110412) (lf 16385212210224) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 55885) (lf 14316510158890) (lf 55885) (lf 55885))) (node (node (lf 14592728181394) (lf 14175560022032) (lf 14592728181394) (lf 14592728181394)) (node (lf 32664022707) (lf 27429214266) (lf 32664022707) (lf 32664022707)) (node (lf 15421268400272) (lf 8385168833792008) (lf 15421268400272) (lf 15421268400272)) (node (lf 126707) (lf 16789594470436) (lf 126707) (lf 126707)))) (node (node (node (lf 99979) (lf 218399) (lf 31165806648) (lf 99979)) (node (lf 15418974875792) (lf 27420301336) (lf 15418974875792) (lf 15418974875792)) (node (lf 17205014647962) (lf 14526153000972) (lf 17205014647962) (lf 17205014647962)) (node (lf 104091) (lf 8385581687526412) (lf 104091) (lf 104091))) (node (node (lf 3938827) (lf 217429) (lf 3938827) (lf 3938827)) (node (lf 31319216807) (lf 25005945886) (lf 31319216807) (lf 31319216807)) (node (lf 7473132551373956) (lf 15972892200996) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61196997) (lf 11289873106964) (lf 61196997) (lf 61196997))) (node (node (lf 9575653213215752) (lf 44123688) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 23802500751) (lf 8950048037044270) (lf 23802500751) (lf 23802500751)) (node (lf 8318658068976780) (lf 31730751548) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32138698415) (lf 31717382200) (lf 32138698415) (lf 32138698415))) (node (node (lf 48049799) (lf 6556269740055568) (lf 48049799) (lf 48049799)) (node (lf 8202250789) (lf 8951424842508352) (lf 8202250789) (lf 8202250789)) (node (lf 8600134121530564) (lf 18269368328) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 64082136) (lf 22296426534) (lf 64082136) (lf 64082136)))) (node (node (node (lf 51712645) (lf 203051) (lf 15970863194172) (lf 51712645)) (node (lf 15690632610948) (lf 47212572) (lf 15690632610948) (lf 15690632610948)) (node (lf 8740695583) (lf 28357195790) (lf 8740695583) (lf 8740695583)) (node (lf 65119) (lf 15961736378380) (lf 65119) (lf 65119))) (node (node (lf 4830534739116168196) (lf 204137) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 31590274699) (lf 34132786206) (lf 31590274699) (lf 31590274699)) (node (lf 5911824443228325896) (lf 14523476500522) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64872167) (lf 8597238751192084) (lf 64872167) (lf 64872167))) (node (node (lf 28093784717) (lf 48793146) (lf 28093784717) (lf 28093784717)) (node (lf 8737021481) (lf 26890768436) (lf 8737021481) (lf 8737021481)) (node (lf 8389164252630158) (lf 16386966215788) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 56881) (lf 11429460593700) (lf 56881) (lf 56881))) (node (node (lf 14864921996424) (lf 7261194137665552) (lf 14864921996424) (lf 14864921996424)) (node (lf 32796664996) (lf 28507678796) (lf 32796664996) (lf 32796664996)) (node (lf 108231) (lf 8319473013542920) (lf 108231) (lf 108231)) (node (lf 34291182814) (lf 8315766725174314) (lf 34291182814) (lf 34291182814)))) (node (node (node (lf 43855495) (lf 212283) (lf 43855495) (lf 43855495)) (node (lf 31052357287) (lf 66649116) (lf 31052357287) (lf 31052357287)) (node (lf 98881) (lf 28363538470) (lf 98881) (lf 98881)) (node (lf 58981) (lf 21512091662) (lf 58981) (lf 58981))) (node (node (lf 21378702987) (lf 211867) (lf 21378702987) (lf 21378702987)) (node (lf 16015909) (lf 25008567336) (lf 16015909) (lf 16015909)) (node (lf 104011) (lf 16383600024618) (lf 104011) (lf 104011)) (node (lf 16042568028328) (lf 11704364717092) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 11416119827) (lf 53577292) (lf 11416119827) (lf 11416119827)) (node (lf 25816292520) (lf 8950049110786102) (lf 25816292520) (lf 25816292520)) (node (lf 25469513) (lf 7328538151626760) (lf 25469513) (lf 25469513)) (node (lf 64349875) (lf 12254094320676) (lf 64349875) (lf 64349875))) (node (node (lf 9998691925767188) (lf 8951006083193872) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 16929599868054) (lf 14521856968712) (lf 16929599868054) (lf 16929599868054)) (node (lf 59093717) (lf 11703822603276) (lf 59093717) (lf 59093717)) (node (lf 222127) (lf 8390121199556650) (lf 222127) (lf 222127))))) (node (node (node (node (lf 4650039322884967428) (lf 217369) (lf 23906512946) (lf 4650039322884967428)) (node (lf 25946308241) (lf 23393754136) (lf 25946308241) (lf 25946308241)) (node (lf 8471209515) (lf 15346491738124) (lf 8471209515) (lf 8471209515)) (node (lf 113363) (lf 11426239368204) (lf 113363) (lf 113363))) (node (node (lf 22722974341) (lf 221513) (lf 22722974341) (lf 22722974341)) (node (lf 7661177353) (lf 7260371382986782) (lf 7661177353) (lf 7661177353)) (node (lf 104131) (lf 32807665780) (lf 104131) (lf 104131)) (node (lf 28627557) (lf 16374323247118) (lf 28627557) (lf 28627557))) (node (node (lf 74257) (lf 26221245468) (lf 74257) (lf 74257)) (node (lf 6319525391) (lf 6767929756511278) (lf 6319525391) (lf 6319525391)) (node (lf 31863445133) (lf 55343160) (lf 31863445133) (lf 31863445133)) (node (lf 62248140) (lf 23664291888) (lf 62248140) (lf 62248140))) (node (node (lf 77335) (lf 6414432739015696) (lf 77335) (lf 77335)) (node (lf 8527424342803602) (lf 7895892866672698) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 109267) (lf 7329775102217224) (lf 109267) (lf 109267)) (node (lf 66973427) (lf 8388196248887332) (lf 66973427) (lf 66973427)))) (node (node (node (lf 68101) (lf 204069) (lf 15970863194168) (lf 68101)) (node (lf 26147) (lf 8951419473799192) (lf 26147) (lf 26147)) (node (lf 16021045) (lf 16247763818508) (lf 16021045) (lf 16021045)) (node (lf 25475669) (lf 6908250365648908) (lf 25475669) (lf 25475669))) (node (node (lf 40704651) (lf 210267) (lf 40704651) (lf 40704651)) (node (lf 31317117577) (lf 25811255326) (lf 31317117577) (lf 31317117577)) (node (lf 20746823) (lf 16385209064484) (lf 20746823) (lf 20746823)) (node (lf 62245541) (lf 8596276678510612) (lf 62245541) (lf 62245541))) (node (node (lf 23794622093) (lf 45696558) (lf 23794622093) (lf 23794622093)) (node (lf 32124526223) (lf 27694505006) (lf 32124526223) (lf 32124526223)) (node (lf 14919441935) (lf 32804497468) (lf 14919441935) (lf 14919441935)) (node (lf 16455422287022) (lf 27959271484) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 9855475836790792) (lf 23391656976) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 15718443557) (lf 7262026287585352) (lf 15718443557) (lf 15718443557)) (node (lf 45639) (lf 18269894664) (lf 45639) (lf 45639)) (node (lf 66975467) (lf 16377544472614) (lf 66975467) (lf 66975467)))) (node (node (node (lf 43330181) (lf 197939) (lf 16386402865212) (lf 43330181)) (node (lf 7394316839) (lf 47737884) (lf 7394316839) (lf 7394316839)) (node (lf 17062723103) (lf 15972886433806) (lf 17062723103) (lf 17062723103)) (node (lf 130783) (lf 16236615334924) (lf 130783) (lf 130783))) (node (node (lf 14038137640068) (lf 215409) (lf 14038137640068) (lf 14038137640068)) (node (lf 16105366963338) (lf 23397948456) (lf 16105366963338) (lf 16105366963338)) (node (lf 31327621831) (lf 29975146538) (lf 31327621831) (lf 31327621831)) (node (lf 60657319) (lf 13488899520532) (lf 60657319) (lf 60657319))) (node (node (lf 28097979017) (lf 14594751899712) (lf 28097979017) (lf 28097979017)) (node (lf 12866065) (lf 30112006196) (lf 12866065) (lf 12866065)) (node (lf 13040393805) (lf 5779876012365832) (lf 13040393805) (lf 13040393805)) (node (lf 28627505) (lf 6274522567693348) (lf 28627505) (lf 28627505))) (node (node (lf 15481371) (lf 7191375148781584) (lf 15481371) (lf 15481371)) (node (lf 8470687283) (lf 8951426721556558) (lf 8470687283) (lf 8470687283)) (node (lf 126687) (lf 8313288797461516) (lf 126687) (lf 126687)) (node (lf 65121) (lf 13491852310570) (lf 65121) (lf 65121)))) (node (node (node (lf 5509489161) (lf 209815) (lf 5509489161) (lf 5509489161)) (node (lf 8104935117636742) (lf 6555859302240286) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8740696625) (lf 28366159920) (lf 8740696625) (lf 8740696625)) (node (lf 118501) (lf 8314800894396430) (lf 118501) (lf 118501))) (node (node (lf 23529857679) (lf 26210220048) (lf 23529857679) (lf 23529857679)) (node (lf 28604977) (lf 7894516061208616) (lf 28604977) (lf 28604977)) (node (lf 54367883) (lf 28366106672) (lf 54367883) (lf 54367883)) (node (lf 29152811) (lf 13491071125540) (lf 29152811) (lf 29152811))) (node (node (lf 11422413333) (lf 55674452) (lf 11422413333) (lf 11422413333)) (node (lf 25816289424) (lf 27696602166) (lf 25816289424) (lf 25816289424)) (node (lf 28105874121) (lf 11703821554696) (lf 28105874121) (lf 28105874121)) (node (lf 125557) (lf 22027464740) (lf 125557) (lf 125557))) (node (node (lf 10069194215795726) (lf 34129116176) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 7664855577) (lf 15347295998984) (lf 7664855577) (lf 7664855577)) (node (lf 59093705) (lf 21511567372) (lf 59093705) (lf 59093705)) (node (lf 206089) (lf 23638603824) (lf 206089) (lf 206089))))) (node (node (node (node (lf 83589) (lf 215325) (lf 23907039282) (lf 83589)) (node (lf 30241272465) (lf 24467500056) (lf 30241272465) (lf 30241272465)) (node (lf 5660817894048289818) (lf 14523468636172) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 114387) (lf 6274519346467852) (lf 114387) (lf 114387))) (node (node (lf 27022144137) (lf 210255) (lf 27022144137) (lf 27022144137)) (node (lf 14107828777) (lf 6767927609027614) (lf 14107828777) (lf 14107828777)) (node (lf 5840189336398889988) (lf 15348108648484) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30726757) (lf 8389842563551246) (lf 30726757) (lf 30726757))) (node (node (lf 6581132809) (lf 83484) (lf 6581132809) (lf 6581132809)) (node (lf 14910510607) (lf 7049679613228078) (lf 14910510607) (lf 14910510607)) (node (lf 29717011085) (lf 31730751544) (lf 29717011085) (lf 29717011085)) (node (lf 33349199) (lf 16241460828208) (lf 33349199) (lf 33349199))) (node (node (lf 40185491) (lf 6766963657297936) (lf 40185491) (lf 40185491)) (node (lf 7664330261) (lf 34140126266) (lf 7664330261) (lf 7664330261)) (node (lf 109141) (lf 11700580406280) (lf 109141) (lf 109141)) (node (lf 64868023) (lf 8315216432485414) (lf 64868023) (lf 64868023)))) (node (node (node (lf 18092549) (lf 200999) (lf 31165807676) (lf 18092549)) (node (lf 91811) (lf 41434140) (lf 91811) (lf 91811)) (node (lf 17070621) (lf 29972569102) (lf 17070621) (lf 17070621)) (node (lf 24422941) (lf 12250873095180) (lf 24422941) (lf 24422941))) (node (node (lf 44899979) (lf 213345) (lf 44899979) (lf 44899979)) (node (lf 15965644998792) (lf 27421874206) (lf 15965644998792) (lf 15965644998792)) (node (lf 60661447) (lf 15348109172774) (lf 60661447) (lf 60661447)) (node (lf 8601235784829092) (lf 11702191019028) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 28089589385) (lf 51210292) (lf 28089589385) (lf 28089589385)) (node (lf 32123997839) (lf 30110433326) (lf 32123997839) (lf 32123997839)) (node (lf 6020685853485730830) (lf 32002333758) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 29153897) (lf 31717382206) (lf 29153897) (lf 29153897))) (node (node (lf 9857679021582344) (lf 6767925729979408) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 15719492117) (lf 7895482428857416) (lf 15719492117) (lf 15719492117)) (node (lf 36375) (lf 16373517940744) (lf 36375) (lf 36375)) (node (lf 17488499299514) (lf 12117459623978) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 10228231) (lf 208179) (lf 16386939738174) (lf 10228231)) (node (lf 5299825683971458054) (lf 52465692) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8471207455) (lf 29972572180) (lf 8471207455) (lf 8471207455)) (node (lf 30257029793) (lf 8388193027661836) (lf 30257029793) (lf 30257029793))) (node (node (lf 27418237572) (lf 202101) (lf 27418237572) (lf 27418237572)) (node (lf 12867085) (lf 7260372725164072) (lf 12867085) (lf 12867085)) (node (lf 31329723081) (lf 29975149610) (lf 31329723081) (lf 31329723081)) (node (lf 12673603213496360) (lf 16375128553492) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 75283) (lf 14045659568200) (lf 75283) (lf 75283)) (node (lf 8737018385) (lf 7471893155181622) (lf 8737018385) (lf 8737018385)) (node (lf 10892382737) (lf 8383519566338056) (lf 10892382737) (lf 10892382737)) (node (lf 53841) (lf 7330053738222628) (lf 53841) (lf 53841))) (node (node (lf 49102491) (lf 26881331216) (lf 49102491) (lf 49102491)) (node (lf 8470160935) (lf 30120394836) (lf 8470160935) (lf 8470160935)) (node (lf 126615) (lf 5991532539160588) (lf 126615) (lf 126615)) (node (lf 199555) (lf 16378081343530) (lf 199555) (lf 199555)))) (node (node (node (lf 4757210232804084740) (lf 219457) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 7661178405) (lf 22590017566) (lf 7661178405) (lf 7661178405)) (node (lf 17070649) (lf 58540092) (lf 17070649) (lf 17070649)) (node (lf 117411) (lf 11701385712654) (lf 117411) (lf 117411))) (node (node (lf 27824823947) (lf 42803216) (lf 27824823947) (lf 27824823947)) (node (lf 28592653) (lf 7261747114709032) (lf 28592653) (lf 28592653)) (node (lf 14651005509) (lf 29976722480) (lf 14651005509) (lf 14651005509)) (node (lf 62248619) (lf 22322116646) (lf 62248619) (lf 62248619))) (node (node (lf 28628560531) (lf 17484863044704) (lf 28628560531) (lf 28628560531)) (node (lf 5514450355327091730) (lf 8952248134058038) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 28105872017) (lf 16376746007560) (lf 28105872017) (lf 28105872017)) (node (lf 64349909) (lf 16377276035108) (lf 64349909) (lf 64349909))) (node (node (lf 5155429569463331854) (lf 14039194286104) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8739121705) (lf 29966235656) (lf 8739121705) (lf 8739121705)) (node (lf 56988313) (lf 16376747056140) (lf 56988313) (lf 56988313)) (node (lf 200975) (lf 16241447172144) (lf 200975) (lf 200975))))) (node (node (node (node (lf 83591) (lf 210207) (lf 16791473518642) (lf 83591)) (node (lf 15414813339792) (lf 8950045084254232) (lf 15414813339792) (lf 15414813339792)) (node (lf 33603544234) (lf 29967282188) (lf 33603544234) (lf 33603544234)) (node (lf 108235) (lf 6907838048785420) (lf 108235) (lf 108235))) (node (node (lf 7048439726935172) (lf 221519) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 23800925861) (lf 8949358694788126) (lf 23800925861) (lf 23800925861)) (node (lf 30791799493) (lf 28362964004) (lf 30791799493) (lf 30791799493)) (node (lf 30722597) (lf 21513662484) (lf 30722597) (lf 30722597))) (node (node (lf 10876099081) (lf 13426109218846) (lf 10876099081) (lf 10876099081)) (node (lf 14914706959) (lf 7894104549651502) (lf 14914706959) (lf 14914706959)) (node (lf 31867640461) (lf 28374507580) (lf 31867640461) (lf 31867640461)) (node (lf 34288293583) (lf 16241729263666) (lf 34288293583) (lf 34288293583))) (node (node (lf 41758355) (lf 7892863572529168) (lf 41758355) (lf 41758355)) (node (lf 15719492147) (lf 27699223616) (lf 15719492147) (lf 15719492147)) (node (lf 6128983214411523092) (lf 7330462296989704) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64612584) (lf 22295900198) (lf 64612584) (lf 64612584)))) (node (node (node (lf 18106885) (lf 208167) (lf 14319978842172) (lf 18106885)) (node (lf 30783394469) (lf 17477328719900) (lf 30783394469) (lf 30783394469)) (node (lf 8740697647) (lf 14522663851022) (lf 8740697647) (lf 8740697647)) (node (lf 58043085) (lf 16374054809612) (lf 58043085) (lf 58043085))) (node (node (lf 7610893) (lf 221537) (lf 7610893) (lf 7610893)) (node (lf 15490603) (lf 28495620126) (lf 15490603) (lf 15490603)) (node (lf 10890807817) (lf 29974101030) (lf 10890807817) (lf 10890807817)) (node (lf 62771943) (lf 8315626333429780) (lf 62771943) (lf 62771943))) (node (node (lf 21647137417) (lf 17480967322678) (lf 21647137417) (lf 21647137417)) (node (lf 16378768215182) (lf 7260511774731316) (lf 16378768215182) (lf 16378768215182)) (node (lf 32132402831) (lf 16247781644368) (lf 32132402831) (lf 32132402831)) (node (lf 56937) (lf 16248977021032) (lf 56937) (lf 56937))) (node (node (lf 29167530633) (lf 6768200607888400) (lf 29167530633) (lf 29167530633)) (node (lf 32930883237) (lf 30117249096) (lf 32930883237) (lf 32930883237)) (node (lf 114393) (lf 8177086256685064) (lf 114393) (lf 114393)) (node (lf 33349183) (lf 8315629286219818) (lf 33349183) (lf 33349183)))) (node (node (node (lf 43848327) (lf 214327) (lf 8389851421921360) (lf 43848327)) (node (lf 31050257063) (lf 54041628) (lf 31050257063) (lf 31050257063)) (node (lf 17062194735) (lf 16246155302932) (lf 17062194735) (lf 17062194735)) (node (lf 15491736383648) (lf 8601223407130636) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 10615529999) (lf 215971) (lf 10615529999) (lf 10615529999)) (node (lf 28595749) (lf 7260510164118568) (lf 28595749) (lf 28595749)) (node (lf 8177095005538440) (lf 15971283161130) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 61197001) (lf 8317825356701716) (lf 61197001) (lf 61197001))) (node (node (lf 47000211) (lf 52528712) (lf 47000211) (lf 47000211)) (node (lf 25950510761) (lf 7261199237939254) (lf 25950510761) (lf 25950510761)) (node (lf 21273161) (lf 8313288260590600) (lf 21273161) (lf 21273161)) (node (lf 12955422593949744) (lf 12116655366180) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 3899402765) (lf 27418204176) (lf 3899402765) (lf 3899402765)) (node (lf 24608853655) (lf 15343269451784) (lf 24608853655) (lf 24608853655)) (node (lf 23374361) (lf 8313701114325004) (lf 23374361) (lf 23374361)) (node (lf 203659) (lf 8317003675764778) (lf 203659) (lf 203659)))) (node (node (node (lf 4758337233298133508) (lf 202053) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 6587436553) (lf 6556271619103774) (lf 6587436553) (lf 6587436553)) (node (lf 98992) (lf 28374548560) (lf 98992) (lf 98992)) (node (lf 118435) (lf 12113702576142) (lf 118435) (lf 118435))) (node (node (lf 27829018247) (lf 13426107645976) (lf 27829018247) (lf 27829018247)) (node (lf 6589011471) (lf 27424495656) (lf 6589011471) (lf 6589011471)) (node (lf 5984586550283113540) (lf 15972895346736) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 65918635) (lf 22858985514) (lf 65918635) (lf 65918635))) (node (node (lf 28635902613) (lf 7188076613873680) (lf 28635902613) (lf 28635902613)) (node (lf 24609384083) (lf 25818595386) (lf 24609384083) (lf 24609384083)) (node (lf 30253882001) (lf 11288263542792) (lf 30253882001) (lf 30253882001)) (node (lf 64334517) (lf 14315683870756) (lf 64334517) (lf 64334517))) (node (node (lf 7821947101064334) (lf 6766277536267288) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 10981929802819624) (lf 15352396292104) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 47643) (lf 6274107029604364) (lf 47643) (lf 47643)) (node (lf 213265) (lf 8317004481071152) (lf 213265) (lf 213265)))))) (node (node (node (node (node (lf 9733) (lf 211225) (lf 8389847126954032) (lf 9733)) (node (lf 21650813585) (lf 22588444696) (lf 21650813585) (lf 21650813585)) (node (lf 8471737907) (lf 28361955340) (lf 8471737907) (lf 8471737907)) (node (lf 63003) (lf 8174063136557068) (lf 63003) (lf 63003))) (node (node (lf 27022135943) (lf 213321) (lf 27022135943) (lf 27022135943)) (node (lf 7663276581) (lf 8948808938970142) (lf 7663276581) (lf 7663276581)) (node (lf 35395) (lf 31985818707) (lf 35395) (lf 35395)) (node (lf 100003) (lf 14312731080718) (lf 100003) (lf 100003))) (node (node (lf 7259959083474570) (lf 51195928) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 14914708015) (lf 6415948594047022) (lf 14914708015) (lf 14914708015)) (node (lf 28105348805) (lf 16795918460976) (lf 28105348805) (lf 28105348805)) (node (lf 31871060172) (lf 15965777612842) (lf 31871060172) (lf 31871060172))) (node (node (lf 7471476828873860) (lf 37763088) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8527424343074466) (lf 7895480549809210) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 15421268398224) (lf 5992768952880136) (lf 15421268398224) (lf 15421268398224)) (node (lf 130807) (lf 16239836560420) (lf 130807) (lf 130807)))) (node (node (node (lf 83603) (lf 220447) (lf 31703726136) (lf 83603)) (node (lf 18979) (lf 7473263518194712) (lf 18979) (lf 18979)) (node (lf 8740173365) (lf 14527763619852) (lf 8740173365) (lf 8740173365)) (node (lf 128667) (lf 12113433092108) (lf 128667) (lf 128667))) (node (node (lf 11278859) (lf 221525) (lf 11278859) (lf 11278859)) (node (lf 31317118601) (lf 8949633572697118) (lf 31317118601) (lf 31317118601)) (node (lf 8036082504795268) (lf 16246159497252) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196965) (lf 11289874155540) (lf 61196965) (lf 61196965))) (node (node (lf 9575653213214728) (lf 51204136) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 32124526251) (lf 26889195566) (lf 32124526251) (lf 32124526251)) (node (lf 8318657665534092) (lf 31733897276) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 34288279215) (lf 31985818680) (lf 34288279215) (lf 34288279215))) (node (node (lf 6414433838244998) (lf 6767375974161424) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8202250773) (lf 30115151936) (lf 8202250773) (lf 8202250773)) (node (lf 7755433910044820) (lf 14311925772296) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 128635) (lf 14315952306214) (lf 128635) (lf 128635)))) (node (node (node (lf 39131781) (lf 204075) (lf 16245742149692) (lf 39131781)) (node (lf 8034428933981316) (lf 17478939338780) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 17062723127) (lf 29967808526) (lf 17062723127) (lf 17062723127)) (node (lf 48671) (lf 16236615333900) (lf 48671) (lf 48671))) (node (node (lf 27552717451) (lf 207209) (lf 27552717451) (lf 27552717451)) (node (lf 12805221467274) (lf 6415535471877160) (lf 12805221467274) (lf 12805221467274)) (node (lf 5912387943877872648) (lf 15348110221354) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62770887) (lf 19879981076) (lf 62770887) (lf 62770887))) (node (node (lf 28097979021) (lf 51213370) (lf 28097979021) (lf 28097979021)) (node (lf 12869161) (lf 27427641396) (lf 12869161) (lf 12869161)) (node (lf 8389164117101710) (lf 16386969361516) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 29139505) (lf 8174203796737060) (lf 29139505) (lf 29139505))) (node (node (lf 14864921995400) (lf 7894512839983120) (lf 14864921995400) (lf 14864921995400)) (node (lf 32796664980) (lf 30118297676) (lf 32796664980) (lf 32796664980)) (node (lf 126675) (lf 8390116636153864) (lf 126675) (lf 126675)) (node (lf 34291178718) (lf 22832771114) (lf 34291178718) (lf 34291178718)))) (node (node (node (lf 52252295) (lf 203069) (lf 52252295) (lf 52252295)) (node (lf 6415535501558918) (lf 6133646834028574) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8740698681) (lf 29974151206) (lf 8740698681) (lf 8740698681)) (node (lf 54887) (lf 16376747580430) (lf 54887) (lf 54887))) (node (node (lf 27821153931) (lf 213375) (lf 27821153931) (lf 27821153931)) (node (lf 12864013) (lf 8949634914874408) (lf 12864013) (lf 12864013)) (node (lf 20748875) (lf 16385210637354) (lf 20748875) (lf 20748875)) (node (lf 120427) (lf 12116681580580) (lf 120427) (lf 120427))) (node (node (lf 11422411283) (lf 54085198) (lf 11422411283) (lf 11422411283)) (node (lf 23802237072) (lf 26891292726) (lf 23802237072) (lf 23802237072)) (node (lf 13040390673) (lf 8172963088050184) (lf 13040390673) (lf 13040390673)) (node (lf 64874163) (lf 12254094844964) (lf 64874163) (lf 64874163))) (node (node (lf 9998691925767180) (lf 28491950096) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 33065618582) (lf 15346490689544) (lf 33065618582) (lf 33065618582)) (node (lf 56994505) (lf 12116139466764) (lf 56994505) (lf 56994505)) (node (lf 198921) (lf 8601227433662506) (lf 198921) (lf 198921))))) (node (node (node (node (lf 69253) (lf 220441) (lf 23907037234) (lf 69253)) (node (lf 30241275537) (lf 24199063576) (lf 30241275537) (lf 30241275537)) (node (lf 5658706694147429402) (lf 14522126453772) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 113355) (lf 8314938064915468) (lf 113355) (lf 113355))) (node (node (lf 22722978441) (lf 211277) (lf 22722978441) (lf 22722978441)) (node (lf 14107824677) (lf 24200636446) (lf 14107824677) (lf 14107824677)) (node (lf 100933) (lf 15346766466084) (lf 100933) (lf 100933)) (node (lf 30724709) (lf 15962004814862) (lf 30724709) (lf 30724709))) (node (node (lf 2285640201) (lf 26222821404) (lf 2285640201) (lf 2285640201)) (node (lf 14910510631) (lf 24473267246) (lf 14910510631) (lf 14910510631)) (node (lf 31864494789) (lf 58488888) (lf 31864494789) (lf 31864494789)) (node (lf 31871060172) (lf 23664293936) (lf 31871060172) (lf 31871060172))) (node (node (lf 8139287) (lf 21244165136) (lf 8139287) (lf 8139287)) (node (lf 92725) (lf 28502960186) (lf 92725) (lf 92725)) (node (lf 108227) (lf 8174200038640648) (lf 108227) (lf 108227)) (node (lf 64874167) (lf 8319476771639332) (lf 64874167) (lf 64874167)))) (node (node (node (lf 3412485) (lf 207141) (lf 16245742149688) (lf 3412485)) (node (lf 84643) (lf 30104666136) (lf 84643) (lf 84643)) (node (lf 8202775069) (lf 16385202773004) (lf 8202775069) (lf 8202775069)) (node (lf 25475661) (lf 7330462833860620) (lf 25475661) (lf 25475661))) (node (node (lf 44898955) (lf 212315) (lf 44898955) (lf 44898955)) (node (lf 31319216777) (lf 8950045889560606) (lf 31319216777) (lf 31319216777)) (node (lf 54366919) (lf 14522670142502) (lf 54366919) (lf 54366919)) (node (lf 64342725) (lf 6274245542300692) (lf 64342725) (lf 64342725))) (node (node (lf 28089589389) (lf 51207214) (lf 28089589389) (lf 28089589389)) (node (lf 23533014671) (lf 8951010109725742) (lf 23533014671) (lf 23533014671)) (node (lf 6020685853485732934) (lf 31197024318) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17486886575278) (lf 31180509244) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 9857674860046344) (lf 8948807059921936) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 15718443541) (lf 7895344989902920) (lf 15718443541) (lf 15718443541)) (node (lf 61017) (lf 14311925774344) (lf 61017) (lf 61017)) (node (lf 66975419) (lf 8177090283216934) (lf 66975419) (lf 66975419)))) (node (node (node (lf 51718789) (lf 199987) (lf 16386939738172) (lf 51718789)) (node (lf 5298136284355380230) (lf 48788508) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8471211567) (lf 16246153730062) (lf 8471211567) (lf 8471211567)) (node (lf 114335) (lf 8316999649232908) (lf 114335) (lf 114335))) (node (node (lf 14038137640068) (lf 218023) (lf 14038137640068) (lf 14038137640068)) (node (lf 8245948290253962) (lf 8948810281147432) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 31325523593) (lf 28364535850) (lf 31325523593) (lf 31325523593)) (node (lf 8671741968485542) (lf 14313536387092) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 28097987217) (lf 50415168) (lf 28097987217) (lf 28097987217)) (node (lf 17064465) (lf 34138553396) (lf 17064465) (lf 17064465)) (node (lf 21274189) (lf 9638996088840) (lf 21274189) (lf 21274189)) (node (lf 55889) (lf 11704337454116) (lf 55889) (lf 55889))) (node (node (lf 15482395) (lf 7261743893483536) (lf 15482395) (lf 15482395)) (node (lf 7664854567) (lf 30118821966) (lf 7664854567) (lf 7664854567)) (node (lf 114327) (lf 8383657542163468) (lf 114327) (lf 114327)) (node (lf 65089) (lf 14316489177130) (lf 65089) (lf 65089)))) (node (node (node (lf 9804456457) (lf 211265) (lf 9804456457) (lf 9804456457)) (node (lf 8104935922943110) (lf 6766965536346142) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17071673) (lf 29976772656) (lf 17071673) (lf 17071673)) (node (lf 120549) (lf 8385169639098382) (lf 120549) (lf 120549))) (node (node (lf 27824824975) (lf 13426105548816) (lf 27824824975) (lf 27824824975)) (node (lf 28598797) (lf 25813876776) (lf 28598797) (lf 28598797)) (node (lf 8247326714725514) (lf 29976719408) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62773995) (lf 14315704852516) (lf 62773995) (lf 62773995))) (node (node (lf 11422415381) (lf 17483252431956) (lf 11422415381) (lf 11422415381)) (node (lf 91699) (lf 8951011183467574) (lf 91699) (lf 91699)) (node (lf 30253883085) (lf 21510518792) (lf 30253883085) (lf 30253883085)) (node (lf 25579378755636) (lf 14315683868708) (lf 25579378755636) (lf 25579378755636))) (node (node (lf 10069198377858070) (lf 11565283686424) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8739122729) (lf 15348101308424) (lf 8739122729) (lf 8739122729)) (node (lf 115417) (lf 13490529011724) (lf 115417) (lf 115417)) (node (lf 208137) (lf 13492657616944) (lf 208137) (lf 208137))))) (node (node (node (node (lf 99973) (lf 217373) (lf 15966836652082) (lf 99973)) (node (lf 30249665177) (lf 7049676660438040) (lf 30249665177) (lf 30249665177)) (node (lf 25145726619) (lf 15348102357004) (lf 25145726619) (lf 25145726619)) (node (lf 114379) (lf 11701116228620) (lf 114379) (lf 114379))) (node (node (lf 5921439234722948) (lf 213327) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14105727497) (lf 7260508821941278) (lf 14105727497) (lf 14105727497)) (node (lf 5840189336935760900) (lf 29973573668) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28625477) (lf 8390117441460238) (lf 28625477) (lf 28625477))) (node (node (lf 10876100105) (lf 99868) (lf 10876100105) (lf 10876100105)) (node (lf 8468057615) (lf 7190417102631982) (lf 8468057615) (lf 8468057615)) (node (lf 31864494733) (lf 32002333752) (lf 31864494733) (lf 31864494733)) (node (lf 33349167) (lf 23932727346) (lf 33349167) (lf 33349167))) (node (node (lf 41759383) (lf 7048438636105744) (lf 41759383) (lf 41759383)) (node (lf 15718443571) (lf 7191381591232576) (lf 15718443571) (lf 15718443571)) (node (lf 15725791765) (lf 7330049980126216) (lf 15725791765) (lf 15725791765)) (node (lf 64875241) (lf 12116923801638) (lf 64875241) (lf 64875241)))) (node (node (node (lf 9705989) (lf 202023) (lf 31703727164) (lf 9705989)) (node (lf 84517) (lf 17475986537500) (lf 84517) (lf 84517)) (node (lf 16017949) (lf 14521858541582) (lf 16017949) (lf 16017949)) (node (lf 24418845) (lf 18806239244) (lf 24418845) (lf 24418845))) (node (node (lf 44906123) (lf 215393) (lf 44906123) (lf 44906123)) (node (lf 15966585310344) (lf 7895476791712798) (lf 15966585310344) (lf 15966585310344)) (node (lf 54365831) (lf 29974097958) (lf 54365831) (lf 54365831)) (node (lf 29151847) (lf 8315214016566292) (lf 29151847) (lf 29151847))) (node (node (lf 23798817423) (lf 13426115510326) (lf 23798817423) (lf 23798817423)) (node (lf 12118160657550) (lf 8952247060316206) (lf 12118160657550) (lf 12118160657550)) (node (lf 32132931271) (lf 14527778299972) (lf 32132931271) (lf 32132931271)) (node (lf 56941) (lf 16244145182788) (lf 56941) (lf 56941))) (node (node (lf 21649239701) (lf 7893825645210640) (lf 21649239701) (lf 21649239701)) (node (lf 15717386773) (lf 27701320776) (lf 15717386773) (lf 15717386773)) (node (lf 60951) (lf 14311925775368) (lf 60951) (lf 60951)) (node (lf 130687) (lf 12117460672554) (lf 130687) (lf 130687)))) (node (node (node (lf 10231303) (lf 219445) (lf 8317831799152708) (lf 10231303)) (node (lf 5299825684776764422) (lf 17481623703580) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17062196783) (lf 14522665423892) (lf 17062196783) (lf 17062196783)) (node (lf 30255981217) (lf 8319473550413836) (lf 30255981217) (lf 30255981217))) (node (node (lf 73231) (lf 205173) (lf 73231) (lf 73231)) (node (lf 28598827) (lf 24203257896) (lf 28598827) (lf 28598827)) (node (lf 31327621769) (lf 14526160865322) (lf 31327621769) (lf 31327621769)) (node (lf 61198025) (lf 16787446986772) (lf 61198025) (lf 61198025))) (node (node (lf 13380115) (lf 14045667956808) (lf 13380115) (lf 13380115)) (node (lf 17064489) (lf 7894105623393334) (lf 17064489) (lf 17064489)) (node (lf 25469519) (lf 5991119685426184) (lf 25469519) (lf 25469519)) (node (lf 53809) (lf 8174478674646052) (lf 53809) (lf 53809))) (node (node (lf 49100435) (lf 8950593766330384) (lf 49100435) (lf 49100435)) (node (lf 5586648824694721558) (lf 34146942036) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 8670640303869078) (lf 6202638773266444) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 199939) (lf 16790399776810) (lf 199939) (lf 199939)))) (node (node (node (lf 4758337232222555140) (lf 222127) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5513169417) (lf 8948396622106654) (lf 5513169417) (lf 5513169417)) (node (lf 17068593) (lf 58540094) (lf 17068593) (lf 17068593)) (node (lf 120551) (lf 8174475721856014) (lf 120551) (lf 120551))) (node (node (lf 27829018251) (lf 37783056) (lf 27829018251) (lf 27829018251)) (node (lf 28604941) (lf 7472853348814888) (lf 28604941) (lf 28604941)) (node (lf 10891856397) (lf 14526162438192) (lf 10891856397) (lf 10891856397)) (node (lf 65920747) (lf 16240118650918) (lf 65920747) (lf 65920747))) (node (node (lf 28635900563) (lf 66668158) (lf 28635900563) (lf 28635900563)) (node (lf 5516420955310679586) (lf 34139077686) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 30253883025) (lf 5851894024521736) (lf 30253883025) (lf 30253883025)) (node (lf 64349877) (lf 16789594468388) (lf 64349877) (lf 64349877))) (node (node (lf 21650814615) (lf 39860248) (lf 21650814615) (lf 21650814615)) (node (lf 8739121689) (lf 28355623944) (lf 8739121689) (lf 8739121689)) (node (lf 111257) (lf 5851894561392652) (lf 111257) (lf 111257)) (node (lf 203023) (lf 16378886649904) (lf 203023) (lf 203023))))) (node (node (node (node (lf 99975) (lf 213279) (lf 16241715608626) (lf 99975)) (node (lf 15418974878872) (lf 7472851201331224) (lf 15418974878872) (lf 15418974878872)) (node (lf 33603544218) (lf 28356671500) (lf 33603544218) (lf 33603544218)) (node (lf 128723) (lf 7330050516997132) (lf 128723) (lf 128723))) (node (node (lf 7048439728771718) (lf 211285) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 22726658697) (lf 6768202486936606) (lf 22726658697) (lf 22726658697)) (node (lf 30791801541) (lf 29973576740) (lf 30791801541) (lf 30791801541)) (node (lf 26511909) (lf 21513664532) (lf 26511909) (lf 26511909))) (node (node (lf 10884489737) (lf 42810398) (lf 10884489737) (lf 10884489737)) (node (lf 5444222897855681550) (lf 25010140206) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8318658068976836) (lf 29985120316) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34288293551) (lf 41973816) (lf 34288293551) (lf 34288293551))) (node (node (lf 48049811) (lf 22586347536) (lf 48049811) (lf 48049811)) (node (lf 7126927893) (lf 8951012525644864) (lf 7126927893) (lf 7126927893)) (node (lf 32940337861) (lf 8315624722817032) (lf 32940337861) (lf 32940337861)) (node (lf 64612568) (lf 14315952304166) (lf 64612568) (lf 64612568)))) (node (node (node (lf 37032581) (lf 214313) (lf 15969252575292) (lf 37032581)) (node (lf 30783392389) (lf 45636636) (lf 30783392389) (lf 30783392389)) (node (lf 8740697631) (lf 15347297571854) (lf 8740697631) (lf 8740697631)) (node (lf 30122813644) (lf 18806765580) (lf 30122813644) (lf 30122813644))) (node (node (lf 10342375949) (lf 197987) (lf 10342375949) (lf 10342375949)) (node (lf 5372024291182003210) (lf 8951420279105566) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14112033289) (lf 16246160021542) (lf 14112033289) (lf 14112033289)) (node (lf 64869095) (lf 12251945788436) (lf 64869095) (lf 64869095))) (node (node (lf 23794621065) (lf 15419384053818) (lf 23794621065) (lf 23794621065)) (node (lf 90673) (lf 24474840116) (lf 90673) (lf 90673)) (node (lf 8389164252632262) (lf 16383609986128) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29151825) (lf 16386952846444) (lf 29151825) (lf 29151825))) (node (node (lf 11015690987656) (lf 7894100523119632) (lf 11015690987656) (lf 11015690987656)) (node (lf 32930883221) (lf 34143796296) (lf 32930883221) (lf 32930883221)) (node (lf 111303) (lf 8317823746088968) (lf 111303) (lf 111303)) (node (lf 6885977045520137278) (lf 8385998030921770) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 52236935) (lf 201017) (lf 8390126299830352) (lf 52236935)) (node (lf 24606232199) (lf 17482429013020) (lf 24606232199) (lf 24606232199)) (node (lf 17062194719) (lf 16795911120916) (lf 17062194719) (lf 17062194719)) (node (lf 15491736379552) (lf 10189557213198) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 10615537167) (lf 199555) (lf 10615537167) (lf 10615537167)) (node (lf 16012813) (lf 24471694376) (lf 16012813) (lf 16012813)) (node (lf 8177644761352328) (lf 15972893773866) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61196969) (lf 8319474624155668) (lf 61196969) (lf 61196969))) (node (node (lf 47001235) (lf 17481641819208) (lf 47001235) (lf 47001235)) (node (lf 23802499729) (lf 7472305472045110) (lf 23802499729) (lf 23802499729)) (node (lf 10891858449) (lf 10188750858248) (lf 10891858449) (lf 10891858449)) (node (lf 30729779) (lf 8174890991509540) (lf 30729779) (lf 30729779))) (node (node (lf 8194894349) (lf 8950868644239376) (lf 8194894349) (lf 8194894349)) (node (lf 24608590998) (lf 15343537888264) (lf 24608590998) (lf 24608590998)) (node (lf 25473609) (lf 8595176093132812) (lf 25473609) (lf 25473609)) (node (lf 205711) (lf 8317828309491754) (lf 205711) (lf 205711)))) (node (node (node (lf 20573393543) (lf 204101) (lf 20573393543) (lf 20573393543)) (node (lf 14105727527) (lf 6767377853209630) (lf 14105727527) (lf 14105727527)) (node (lf 98976) (lf 29985161296) (lf 98976) (lf 98976)) (node (lf 124651) (lf 8315625528123406) (lf 124651) (lf 124651))) (node (node (lf 27829026447) (lf 13770107686936) (lf 27829026447) (lf 27829026447)) (node (lf 14911036971) (lf 27692932136) (lf 14911036971) (lf 14911036971)) (node (lf 5984022775292528652) (lf 16246162642992) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 61707947) (lf 22858987562) (lf 61707947) (lf 61707947))) (node (node (lf 28635900549) (lf 7469551592681488) (lf 28635900549) (lf 28635900549)) (node (lf 32662973107) (lf 8950049647657018) (lf 32662973107) (lf 32662973107)) (node (lf 30253879953) (lf 7329637663262728) (lf 30253879953) (lf 30253879953)) (node (lf 16868812368052) (lf 15964957603876) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 15277240431766) (lf 7047752515075096) (lf 15277240431766) (lf 15277240431766)) (node (lf 10981448363298840) (lf 15972884860936) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 42571) (lf 11288799365132) (lf 42571) (lf 42571)) (node (lf 215313) (lf 8177091625394224) (lf 215313) (lf 215313)))))) (node (node (node (node (node (lf 5639) (lf 213273) (lf 8390122004863024) (lf 5639)) (node (lf 25946308249) (lf 8948395816800280) (lf 25946308249) (lf 25946308249)) (node (lf 8471737899) (lf 29972568076) (lf 8471737899) (lf 8471737899)) (node (lf 6237280849675981850) (lf 8314800625960972) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 20573393541) (lf 214345) (lf 20573393541) (lf 20573393541)) (node (lf 6587435529) (lf 6415946446563358) (lf 6587435529) (lf 6587435529)) (node (lf 101059) (lf 31999213678) (lf 101059) (lf 101059)) (node (lf 8530729332999330) (lf 15962004813838) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 7259959083474566) (lf 26216517660) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 14911036943) (lf 24204830766) (lf 14911036943) (lf 14911036943)) (node (lf 31864494795) (lf 28366633010) (lf 31864494795) (lf 31864494795)) (node (lf 62248164) (lf 16240655521834) (lf 62248164) (lf 62248164))) (node (node (lf 14592727393412) (lf 17474107488272) (lf 14592727393412) (lf 14592727393412)) (node (lf 8527149196461202) (lf 27697650746) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 15421267873936) (lf 11425701448712) (lf 15421267873936) (lf 15421267873936)) (node (lf 126695) (lf 7331840444631076) (lf 126695) (lf 126695)))) (node (node (node (lf 99987) (lf 198949) (lf 31972685880) (lf 99987)) (node (lf 20003) (lf 27688737816) (lf 20003) (lf 20003)) (node (lf 17070651) (lf 15352397340684) (lf 17070651) (lf 17070651)) (node (lf 8811378329097370) (lf 12113434140684) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 11279883) (lf 210263) (lf 11279883) (lf 11279883)) (node (lf 23800924809) (lf 7261196016713758) (lf 23800924809) (lf 23800924809)) (node (lf 8036632260609156) (lf 16247770109988) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64346853) (lf 11289874679828) (lf 64346853) (lf 64346853))) (node (node (lf 19499129481) (lf 12392902453294) (lf 19499129481) (lf 19499129481)) (node (lf 23802498703) (lf 27426068526) (lf 23802498703) (lf 23802498703)) (node (lf 8318658068973708) (lf 31999188028) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 17486886587598) (lf 41974844) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 78361) (lf 7189588442373136) (lf 78361) (lf 78361)) (node (lf 15719494197) (lf 8952249476235328) (lf 15719494197) (lf 15719494197)) (node (lf 8600134121530516) (lf 15961199505416) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33355323) (lf 15965226039334) (lf 33355323) (lf 33355323)))) (node (node (node (lf 43326085) (lf 216367) (lf 16383181627452) (lf 43326085)) (node (lf 15692243223684) (lf 13768341875740) (lf 15692243223684) (lf 15692243223684)) (node (lf 8740691487) (lf 29967809550) (lf 8740691487) (lf 8740691487)) (node (lf 115423) (lf 16374054811660) (lf 115423) (lf 115423))) (node (node (lf 27552717445) (lf 209257) (lf 27552717445) (lf 27552717445)) (node (lf 16105367754402) (lf 6556272961281064) (lf 16105367754402) (lf 16105367754402)) (node (lf 5912387943877871624) (lf 14523744937002) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62770855) (lf 16787446984724) (lf 62770855) (lf 62770855))) (node (node (lf 23798817417) (lf 13770118172736) (lf 23798817417) (lf 23798817417)) (node (lf 17064495) (lf 27696077876) (lf 17064495) (lf 17064495)) (node (lf 107089) (lf 16799283079276) (lf 107089) (lf 107089)) (node (lf 55913) (lf 8314941286140964) (lf 55913) (lf 55913))) (node (node (lf 79387) (lf 25807585296) (lf 79387) (lf 79387)) (node (lf 32796657812) (lf 34144844876) (lf 32796657812) (lf 32796657812)) (node (lf 108183) (lf 5780013988191244) (lf 108183) (lf 108183)) (node (lf 34290130142) (lf 16240641863722) (lf 34290130142) (lf 34290130142)))) (node (node (node (lf 6977933276680327) (lf 203071) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8104935923207842) (lf 6344753068134430) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8740698673) (lf 28364587050) (lf 8740698673) (lf 8740698673)) (node (lf 58983) (lf 5992632319232014) (lf 58983) (lf 58983))) (node (node (lf 21378702983) (lf 217471) (lf 21378702983) (lf 21378702983)) (node (lf 28598821) (lf 7190828614189096) (lf 28598821) (lf 28598821)) (node (lf 54368971) (lf 16795916888106) (lf 54368971) (lf 54368971)) (node (lf 29153899) (lf 22053679140) (lf 29153899) (lf 29153899))) (node (node (lf 7121154581) (lf 54101582) (lf 7121154581) (lf 7121154581)) (node (lf 25816292496) (lf 27428165686) (lf 25816292496) (lf 25816292496)) (node (lf 21271057) (lf 8313700577454088) (lf 21271057) (lf 21271057)) (node (lf 65922739) (lf 8386134664569892) (lf 65922739) (lf 65922739))) (node (node (lf 9998691925764108) (lf 30102568976) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 16929599868054) (lf 15346759126024) (lf 16929599868054) (lf 16929599868054)) (node (lf 111317) (lf 12253578421260) (lf 111317) (lf 111317)) (node (lf 200969) (lf 23638077488) (lf 200969) (lf 200969))))) (node (node (node (node (lf 71301) (lf 211229) (lf 16379155083314) (lf 71301)) (node (lf 30249665183) (lf 8949220450527256) (lf 30249665183) (lf 30249665183)) (node (lf 5660817894048293930) (lf 15346760174604) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 128733) (lf 8385306809617420) (lf 128733) (lf 128733))) (node (node (lf 27017945737) (lf 212301) (lf 27017945737) (lf 27017945737)) (node (lf 14103628297) (lf 8949221255833630) (lf 14103628297) (lf 14103628297)) (node (lf 11428729413) (lf 14522669618212) (lf 11428729413) (lf 11428729413)) (node (lf 27576901) (lf 16374323248142) (lf 27576901) (lf 27576901))) (node (node (lf 6581132813) (lf 26894700572) (lf 6581132813) (lf 6581132813)) (node (lf 8468059663) (lf 8949360842271790) (lf 8468059663) (lf 8468059663)) (node (lf 28105345677) (lf 58489912) (lf 28105345677) (lf 28105345677)) (node (lf 62245068) (lf 23664294960) (lf 62245068) (lf 62245068))) (node (node (lf 14430743) (lf 8947707548285968) (lf 14430743) (lf 14430743)) (node (lf 8202250803) (lf 30113579066) (lf 8202250803) (lf 8202250803)) (node (lf 124627) (lf 8314937528044552) (lf 124627) (lf 124627)) (node (lf 66973415) (lf 8390120394250276) (lf 66973415) (lf 66973415)))) (node (node (node (lf 5509637) (lf 208165) (lf 16248963387448) (lf 5509637)) (node (lf 85667) (lf 34131213336) (lf 85667) (lf 85667)) (node (lf 16021021) (lf 16795909023756) (lf 16021021) (lf 16021021)) (node (lf 25475613) (lf 8315625259687948) (lf 25475613) (lf 25475613))) (node (node (lf 53287563) (lf 207763) (lf 53287563) (lf 53287563)) (node (lf 12117354301576) (lf 26885001246) (lf 12117354301576) (lf 12117354301576)) (node (lf 60658375) (lf 15347303863334) (lf 60658375) (lf 60658375)) (node (lf 64342693) (lf 11427312061460) (lf 64342693) (lf 64342693))) (node (node (lf 21647138441) (lf 13426114986036) (lf 21647138441) (lf 21647138441)) (node (lf 32123999911) (lf 28499814446) (lf 32123999911) (lf 32123999911)) (node (lf 6020121941324106766) (lf 31730751550) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17486885526702) (lf 31717382204) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 9857679021583380) (lf 24196966416) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8201194005) (lf 27432884296) (lf 8201194005) (lf 8201194005)) (node (lf 45591) (lf 15961199507464) (lf 45591) (lf 45591)) (node (lf 65922747) (lf 8319477040074790) (lf 65922747) (lf 65922747)))) (node (node (node (lf 51726981) (lf 202035) (lf 16799258171452) (lf 51726981)) (node (lf 5299825684777029154) (lf 50364444) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8471211551) (lf 16247764342798) (lf 8471211551) (lf 8471211551)) (node (lf 115297) (lf 8177086793555980) (lf 115297) (lf 115297))) (node (node (lf 27418237578) (lf 199029) (lf 27418237578) (lf 27418237578)) (node (lf 12867109) (lf 6415947788740648) (lf 12867109) (lf 12867109)) (node (lf 31327621829) (lf 29975148586) (lf 31327621829) (lf 31327621829)) (node (lf 119401) (lf 15962810120212) (lf 119401) (lf 119401))) (node (node (lf 7329364009621640) (lf 51216448) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 33329) (lf 6768205708162102) (lf 33329) (lf 33329)) (node (lf 10892384785) (lf 7327988395808776) (lf 10892384785) (lf 10892384785)) (node (lf 55857) (lf 11704338502692) (lf 55857) (lf 55857))) (node (node (lf 41760403) (lf 7472850127589392) (lf 41760403) (lf 41760403)) (node (lf 15986880051) (lf 8952251355283534) (lf 15986880051) (lf 15986880051)) (node (lf 126663) (lf 11015017211916) (lf 126663) (lf 126663)) (node (lf 49729) (lf 15965762910250) (lf 49729) (lf 49729)))) (node (node (node (lf 9808650761) (lf 213313) (lf 9808650761) (lf 9808650761)) (node (lf 86569) (lf 7048440515153950) (lf 86569) (lf 86569)) (node (lf 17071665) (lf 58540088) (lf 17071665) (lf 17071665)) (node (lf 124645) (lf 11426507803662) (lf 124645) (lf 124645))) (node (node (lf 27829019279) (lf 13770105589776) (lf 27829019279) (lf 27829019279)) (node (lf 16009741) (lf 8950047231737896) (lf 16009741) (lf 16009741)) (node (lf 105037) (lf 28366108720) (lf 105037) (lf 105037)) (node (lf 65919723) (lf 16239850215460) (lf 65919723) (lf 65919723))) (node (node (lf 4974933052512019460) (lf 58803808) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 7933291059) (lf 28501911606) (lf 7933291059) (lf 7933291059)) (node (lf 28105874065) (lf 14315161690120) (lf 28105874065) (lf 28105874065)) (node (lf 13096641922902068) (lf 15964957601828) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 10069198377858062) (lf 12389920552984) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8739122713) (lf 29966233608) (lf 8739122713) (lf 8739122713)) (node (lf 59093657) (lf 15964430192652) (lf 59093657) (lf 59093657)) (node (lf 199949) (lf 14317294483504) (lf 199949) (lf 199949))))) (node (node (node (node (lf 71303) (lf 218397) (lf 16241715607602) (lf 71303)) (node (lf 30249665169) (lf 25004373016) (lf 30249665169) (lf 30249665169)) (node (lf 33737762475) (lf 14523737072652) (lf 33737762475) (lf 33737762475)) (node (lf 128735) (lf 11701117277196) (lf 128735) (lf 128735))) (node (node (lf 7047339141565572) (lf 215375) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14107824649) (lf 7893827524258846) (lf 14107824649) (lf 14107824649)) (node (lf 28642218693) (lf 28362962980) (lf 28642218693) (lf 28642218693)) (node (lf 28625445) (lf 11703824700436) (lf 28625445) (lf 28625445))) (node (node (lf 10884489743) (lf 34142485532) (lf 10884489743) (lf 10884489743)) (node (lf 14914706983) (lf 7260785847333934) (lf 14914706983) (lf 14914706983)) (node (lf 29715958413) (lf 58489916) (lf 29715958413) (lf 29715958413)) (node (lf 29138479) (lf 23932729394) (lf 29138479) (lf 29138479))) (node (node (lf 40185479) (lf 7259544870211600) (lf 40185479) (lf 40185479)) (node (lf 8201201189) (lf 26893914176) (lf 8201201189) (lf 8201201189)) (node (lf 6128983214411523140) (lf 8315212405953544) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64344793) (lf 7330466323521574) (lf 64344793) (lf 64344793)))) (node (node (node (lf 9710085) (lf 204071) (lf 31972686908) (lf 9710085)) (node (lf 5263726380768838660) (lf 12392068042780) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 11122667829094428) (lf 15346492262414) (lf 11122667829094428) (lf 11122667829094428)) (node (lf 59095765) (lf 14312462643212) (lf 59095765) (lf 59095765))) (node (node (lf 53302923) (lf 217441) (lf 53302923) (lf 53302923)) (node (lf 15966585309320) (lf 27690310686) (lf 15966585309320) (lf 15966585309320)) (node (lf 8106588688450694) (lf 28363487270) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 27577895) (lf 8385582761268244) (lf 27577895) (lf 27577895))) (node (node (lf 28093784719) (lf 47793718) (lf 28093784719) (lf 28093784719)) (node (lf 8385998717799566) (lf 34136980526) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 28105870991) (lf 16246167885892) (lf 28105870991) (lf 28105870991)) (node (lf 29153873) (lf 16381584137284) (lf 29153873) (lf 29153873))) (node (node (lf 21649239689) (lf 24465402896) (lf 21649239689) (lf 21649239689)) (node (lf 5552520258781471764) (lf 8951013599386696) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 6165082517612825622) (lf 7331836686534664) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33355375) (lf 7330466860392490) (lf 33355375) (lf 33355375)))) (node (node (node (lf 37556871) (lf 210231) (lf 8390124689217604) (lf 37556871)) (node (lf 24607806119) (lf 53516316) (lf 24607806119) (lf 24607806119)) (node (lf 17062196767) (lf 14523470733332) (lf 17062196767) (lf 17062196767)) (node (lf 15491736383696) (lf 8389842295115788) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 6316368399) (lf 207221) (lf 6316368399) (lf 6316368399)) (node (lf 16012837) (lf 8949222598010920) (lf 16012837) (lf 16012837)) (node (lf 8177645701663940) (lf 14527771484202) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61197993) (lf 16237689076756) (lf 61197993) (lf 61197993))) (node (node (lf 39660179) (lf 14595423774792) (lf 39660179) (lf 39660179)) (node (lf 12866065) (lf 25012237366) (lf 12866065) (lf 12866065)) (node (lf 13040393745) (lf 9776435043336) (lf 13040393745) (lf 13040393745)) (node (lf 27566641) (lf 8315216164049956) (lf 27566641) (lf 27566641))) (node (node (lf 49100427) (lf 7262018771392528) (lf 49100427) (lf 49100427)) (node (lf 5588619561984091174) (lf 34150087776) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 25473621) (lf 10189287729164) (lf 25473621) (lf 25473621)) (node (lf 201607) (lf 15965762911274) (lf 201607) (lf 201607)))) (node (node (node (lf 4758337233296296964) (lf 198981) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14103629349) (lf 6345165384997918) (lf 14103629349) (lf 14103629349)) (node (lf 11263474171670576) (lf 28371402820) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 124647) (lf 8315213211259918) (lf 124647) (lf 124647))) (node (node (lf 23529856647) (lf 51191824) (lf 23529856647) (lf 23529856647)) (node (lf 89647) (lf 26887622696) (lf 89647) (lf 89647)) (node (lf 14651005453) (lf 14527773057072) (lf 14651005453) (lf 14651005453)) (node (lf 62772939) (lf 12117486886954) (lf 62772939) (lf 62772939))) (node (node (lf 24333593221) (lf 66684542) (lf 24333593221) (lf 24333593221)) (node (lf 5516420680164066322) (lf 7261199774810170) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 30253882057) (lf 5992631513925640) (lf 30253882057) (lf 30253882057)) (node (lf 64342741) (lf 22027991076) (lf 64342741) (lf 64342741))) (node (node (lf 21650814607) (lf 17475181230104) (lf 21650814607) (lf 21650814607)) (node (lf 7664325145) (lf 29966236680) (lf 7664325145) (lf 7664325145)) (node (lf 47691) (lf 5992632050796556) (lf 47691) (lf 47691)) (node (lf 206095) (lf 16791205083184) (lf 206095) (lf 206095))))) (node (node (node (node (lf 75403) (lf 215327) (lf 16283704) (lf 75403)) (node (lf 15418974878864) (lf 26883428376) (lf 15418974878864) (lf 15418974878864)) (node (lf 33603540122) (lf 29967284236) (lf 33603540122) (lf 33603540122)) (node (lf 108187) (lf 8174475453420556) (lf 108187) (lf 108187))) (node (node (lf 7048439728771716) (lf 212309) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 31317118629) (lf 7471889933956126) (lf 31317118629) (lf 31317118629)) (node (lf 28642216581) (lf 14527769911332) (lf 28642216581) (lf 28642216581)) (node (lf 62247653) (lf 16239310198804) (lf 62247653) (lf 62247653))) (node (node (lf 4902734445166467080) (lf 51199006) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 5444222897855679502) (lf 8949635720180782) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 7754883078391948) (lf 31193878588) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 34288291535) (lf 41974840) (lf 34288291535) (lf 34288291535))) (node (node (lf 41758343) (lf 8948394743058448) (lf 41758343) (lf 41758343)) (node (lf 15717393957) (lf 7895893671979072) (lf 15717393957) (lf 15717393957)) (node (lf 32941386437) (lf 12250336224264) (lf 32941386437) (lf 32941386437)) (node (lf 33081643224) (lf 15965226037286) (lf 33081643224) (lf 33081643224)))) (node (node (node (lf 39129733) (lf 197931) (lf 16244131530812) (lf 39129733)) (node (lf 12392097727620) (lf 17478134029340) (lf 12392097727620) (lf 12392097727620)) (node (lf 17062723131) (lf 15348102881294) (lf 17062723131) (lf 17062723131)) (node (lf 49759) (lf 13487825778700) (lf 49759) (lf 49759))) (node (node (lf 20193805) (lf 209251) (lf 20193805) (lf 20193805)) (node (lf 25144678027) (lf 30106239006) (lf 25144678027) (lf 25144678027)) (node (lf 14114132489) (lf 16247770634278) (lf 14114132489) (lf 14114132489)) (node (lf 61198023) (lf 12251946837012) (lf 61198023) (lf 61198023))) (node (node (lf 28089588361) (lf 48788515) (lf 28089588361) (lf 28089588361)) (node (lf 12869137) (lf 25011713076) (lf 12869137) (lf 12869137)) (node (lf 7825252091006094) (lf 16385220598864) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 29151793) (lf 5992772710976548) (lf 29151793) (lf 29151793))) (node (node (lf 14864921996436) (lf 25002275856) (lf 14864921996436) (lf 14864921996436)) (node (lf 32930876053) (lf 7895482965728332) (lf 32930876053) (lf 32930876053)) (node (lf 126681) (lf 8388192490790920) (lf 126681) (lf 126681)) (node (lf 34291445487) (lf 8597104265027626) (lf 34291445487) (lf 34291445487)))) (node (node (node (lf 43851399) (lf 205113) (lf 8390129521055848) (lf 43851399)) (node (lf 31052354215) (lf 55617564) (lf 31052354215) (lf 31052354215)) (node (lf 17062190623) (lf 28363014180) (lf 17062190623) (lf 17062190623)) (node (lf 15491735330976) (lf 8313701382760462) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 4865508142411944966) (lf 201607) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 28604971) (lf 8949360036965416) (lf 28604971) (lf 28604971)) (node (lf 8177645701663880) (lf 16246161070122) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 31332864681) (lf 8390118246766612) (lf 31332864681) (lf 31332864681))) (node (node (lf 47003283) (lf 14595960645708) (lf 47003283) (lf 47003283)) (node (lf 25950510737) (lf 7894517940256822) (lf 25950510737) (lf 25950510737)) (node (lf 25469517) (lf 10188751906824) (lf 25469517) (lf 25469517)) (node (lf 64875251) (lf 8315628480913444) (lf 64875251) (lf 64875251))) (node (node (lf 9996488740972556) (lf 7895474912664592) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 33065624742) (lf 28361953288) (lf 33065624742) (lf 33065624742)) (node (lf 25473561) (lf 11291505739788) (lf 25473561) (lf 25473561)) (node (lf 206083) (lf 8319477576945706) (lf 206083) (lf 206083)))) (node (node (node (lf 22720877191) (lf 206149) (lf 22720877191) (lf 22720877191)) (node (lf 7661178377) (lf 7259959066123294) (lf 7661178377) (lf 7661178377)) (node (lf 50684064) (lf 31193907304) (lf 50684064) (lf 50684064)) (node (lf 120515) (lf 19074674702) (lf 120515) (lf 120515))) (node (node (lf 6132957785691270) (lf 14044985595928) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 6589009423) (lf 8951009304419368) (lf 6589009423) (lf 6589009423)) (node (lf 5984585725245949964) (lf 16247773255728) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 121453) (lf 22858988586) (lf 121453) (lf 121453))) (node (node (lf 12389946041476) (lf 20438855696) (lf 12389946041476) (lf 12389946041476)) (node (lf 25146254995) (lf 7895068232945722) (lf 25146254995) (lf 25146254995)) (node (lf 15421268400328) (lf 8174062599686152) (lf 15421268400328) (lf 15421268400328)) (node (lf 126583) (lf 16239836559396) (lf 126583) (lf 126583))) (node (node (lf 15277240431758) (lf 7188490004479000) (lf 15277240431758) (lf 15277240431758)) (node (lf 10981929802813464) (lf 16246152157192) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 42523) (lf 11288800413708) (lf 42523) (lf 42523)) (node (lf 216337) (lf 8317829114798128) (lf 216337) (lf 216337)))))) (node (node (node (node (node (lf 9735) (lf 214297) (lf 8601228238968880) (lf 9735)) (node (lf 30241275545) (lf 6345164579691544) (lf 30241275545) (lf 30241275545)) (node (lf 8202774059) (lf 14521858017292) (lf 8202774059) (lf 8202774059)) (node (lf 114397) (lf 8385169370662924) (lf 114397) (lf 114397))) (node (node (lf 22720877189) (lf 216393) (lf 22720877189) (lf 22720877189)) (node (lf 14105727525) (lf 6556683935967262) (lf 14105727525) (lf 14105727525)) (node (lf 102083) (lf 32002359406) (lf 102083) (lf 102083)) (node (lf 117349) (lf 16236883769358) (lf 117349) (lf 117349))) (node (node (lf 7259959083209862) (lf 26220194844) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8468059687) (lf 6556823522405422) (lf 8468059687) (lf 8468059687)) (node (lf 28105348749) (lf 16246163167282) (lf 28105348749) (lf 28105348749)) (node (lf 31871060172) (lf 16790411339818) (lf 31871060172) (lf 31871060172))) (node (node (lf 14592728181380) (lf 6132957760207888) (lf 14592728181380) (lf 14592728181380)) (node (lf 8527424074368146) (lf 8951011720338490) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 43603) (lf 11425702497288) (lf 43603) (lf 43603)) (node (lf 126647) (lf 8317827504185380) (lf 126647) (lf 126647)))) (node (node (node (lf 6836920372497540) (lf 199973) (lf 32779565112) (lf 6836920372497540)) (node (lf 22051) (lf 28494047256) (lf 22051) (lf 22051)) (node (lf 8740173341) (lf 16246153205772) (lf 8740173341) (lf 8740173341)) (node (lf 113245) (lf 12113434664972) (lf 113245) (lf 113245))) (node (node (lf 37558923) (lf 214359) (lf 37558923) (lf 37558923)) (node (lf 31319216805) (lf 7472302250819614) (lf 31319216805) (lf 31319216805)) (node (lf 8036632797480068) (lf 16383598451748) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62245573) (lf 8385170444404756) (lf 62245573) (lf 62245573))) (node (node (lf 21647138445) (lf 13424502794286) (lf 21647138445) (lf 21647138445)) (node (lf 32124526247) (lf 7473266470984750) (lf 32124526247) (lf 32124526247)) (node (lf 106063) (lf 32002333756) (lf 106063) (lf 106063)) (node (lf 17486886587566) (lf 26348652604) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 7656974857) (lf 7893275889392656) (lf 7656974857) (lf 7656974857)) (node (lf 7664323093) (lf 34141699136) (lf 7664323093) (lf 7664323093)) (node (lf 8599858840176788) (lf 16236078460936) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66975475) (lf 16240104994854) (lf 66975475) (lf 66975475)))) (node (node (node (lf 51714693) (lf 220463) (lf 16248963387452) (lf 51714693)) (node (lf 85543) (lf 14043220831260) (lf 85543) (lf 85543)) (node (lf 17062723119) (lf 15352397864974) (lf 17062723119) (lf 17062723119)) (node (lf 114383) (lf 16786373244940) (lf 114383) (lf 114383))) (node (node (lf 19364385924) (lf 205711) (lf 19364385924) (lf 19364385924)) (node (lf 16103756350602) (lf 7893279110618152) (lf 16103756350602) (lf 16103756350602)) (node (lf 27030030985) (lf 28364533802) (lf 27030030985) (lf 27030030985)) (node (lf 64868007) (lf 19880507412) (lf 64868007) (lf 64868007))) (node (node (lf 28093784713) (lf 14044996081728) (lf 28093784713) (lf 28093784713)) (node (lf 12869137) (lf 28501387316) (lf 12869137) (lf 12869137)) (node (lf 10892384841) (lf 11013942417416) (lf 10892384841) (lf 10892384841)) (node (lf 28627537) (lf 6204153822991396) (lf 28627537) (lf 28627537))) (node (node (lf 8141339) (lf 8950044010512400) (lf 8141339) (lf 8141339)) (node (lf 93751) (lf 28508203086) (lf 93751) (lf 93751)) (node (lf 114375) (lf 9776971914252) (lf 114375) (lf 114375)) (node (lf 17557085609182) (lf 22833297450) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 70153) (lf 205119) (lf 70153) (lf 70153)) (node (lf 8104385361822854) (lf 6415121812836382) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17071677) (lf 29975199786) (lf 17071677) (lf 17071677)) (node (lf 6381115388755739682) (lf 11289068849166) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 27821153927) (lf 219519) (lf 27821153927) (lf 27821153927)) (node (lf 16015885) (lf 7261197358891048) (lf 16015885) (lf 16015885)) (node (lf 61709003) (lf 14523746509872) (lf 61709003) (lf 61709003)) (node (lf 28628523) (lf 22053681188) (lf 28628523) (lf 28628523))) (node (node (lf 11416121877) (lf 55658068) (lf 11416121877) (lf 11416121877)) (node (lf 13217941770384) (lf 7895480012938294) (lf 13217941770384) (lf 13217941770384)) (node (lf 25469457) (lf 8384069322156040) (lf 25469457) (lf 25469457)) (node (lf 8813030826419378) (lf 8597240898675748) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 81439) (lf 8952243033784336) (lf 81439) (lf 81439)) (node (lf 8739122741) (lf 14522662278152) (lf 8739122741) (lf 8739122741)) (node (lf 56994457) (lf 21511565324) (lf 56994457) (lf 56994457)) (node (lf 201993) (lf 16241447170096) (lf 201993) (lf 201993))))) (node (node (node (node (lf 75397) (lf 212253) (lf 16791473516594) (lf 75397)) (node (lf 25946305169) (lf 7049401782529048) (lf 25946305169) (lf 25946305169)) (node (lf 5660817894048293914) (lf 14522663326732) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113307) (lf 6204150601765900) (lf 113307) (lf 113307))) (node (node (lf 27022140041) (lf 216397) (lf 27022140041) (lf 27022140041)) (node (lf 7663276553) (lf 6556821374921758) (lf 7663276553) (lf 7663276553)) (node (lf 5840188786643076100) (lf 15347303339044) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27576869) (lf 8319473818849294) (lf 27576869) (lf 27576869))) (node (node (lf 10876100109) (lf 28505319452) (lf 10876100109) (lf 10876100109)) (node (lf 14914706987) (lf 6768204634420270) (lf 14914706987) (lf 14914706987)) (node (lf 31867642573) (lf 31197024312) (lf 31867642573) (lf 31867642573)) (node (lf 122479) (lf 14317315465264) (lf 122479) (lf 122479))) (node (node (lf 14433815) (lf 6344751189086224) (lf 14433815) (lf 14433815)) (node (lf 7664330277) (lf 8952248670928954) (lf 7664330277) (lf 7664330277)) (node (lf 108179) (lf 6204150064894984) (lf 108179) (lf 108179)) (node (lf 66973367) (lf 11704606938150) (lf 66973367) (lf 66973367)))) (node (node (node (lf 9703941) (lf 197927) (lf 27938290748) (lf 9703941)) (node (lf 87715) (lf 13215362726940) (lf 87715) (lf 87715)) (node (lf 8740170269) (lf 28361956366) (lf 8740170269) (lf 8740170269)) (node (lf 24422989) (lf 8597100238495756) (lf 24422989) (lf 24422989))) (node (node (lf 40705675) (lf 211297) (lf 40705675) (lf 40705675)) (node (lf 15966585310372) (lf 8950595645378590) (lf 15966585310372) (lf 15966585310372)) (node (lf 52792967) (lf 14523475451942) (lf 52792967) (lf 52792967)) (node (lf 60132005) (lf 6204151675507732) (lf 60132005) (lf 60132005))) (node (node (lf 23794622089) (lf 47269428) (lf 23794622089) (lf 23794622089)) (node (lf 32123999887) (lf 8951422426589230) (lf 32123999887) (lf 32123999887)) (node (lf 6020685853485732878) (lf 31733897278) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 8953285932850350) (lf 31985818684) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 9857679021583368) (lf 8949219376785424) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 15719492133) (lf 7473269960645704) (lf 15719492133) (lf 15719492133)) (node (lf 42567) (lf 16236078462984) (lf 42567) (lf 42567)) (node (lf 65918651) (lf 8390120662685734) (lf 65918651) (lf 65918651)))) (node (node (node (lf 3936775) (lf 205107) (lf 16799526607932) (lf 3936775)) (node (lf 5299825134215644166) (lf 17480549957660) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062196791) (lf 16385203297294) (lf 17062196791) (lf 17062196791)) (node (lf 12391577405141072) (lf 8317824282959884) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 27417449604) (lf 200053) (lf 27417449604) (lf 27417449604)) (node (lf 16015915) (lf 7049266491058216) (lf 16015915) (lf 16015915)) (node (lf 31325522569) (lf 28364536874) (lf 31325522569) (lf 31325522569)) (node (lf 27562537) (lf 16237689075732) (lf 27562537) (lf 27562537))) (node (node (lf 7330463521249416) (lf 17480969944128) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 25105) (lf 7190418176373814) (lf 25105) (lf 25105)) (node (lf 21274185) (lf 8313150821636104) (lf 21274185) (lf 21274185)) (node (lf 28615217) (lf 11704339026980) (lf 28615217) (lf 28615217))) (node (node (lf 41760395) (lf 7895062595801104) (lf 41760395) (lf 41760395)) (node (lf 8470687271) (lf 34145369166) (lf 8470687271) (lf 8470687271)) (node (lf 102039) (lf 5780426305054732) (lf 102039) (lf 102039)) (node (lf 197891) (lf 16240641865770) (lf 197891) (lf 197891)))) (node (node (node (lf 9808654857) (lf 215361) (lf 9808654857) (lf 9808654857)) (node (lf 6587436581) (lf 7259546749259806) (lf 6587436581) (lf 6587436581)) (node (lf 8740172337) (lf 55394364) (lf 8740172337) (lf 8740172337)) (node (lf 117443) (lf 6204150870201358) (lf 117443) (lf 117443))) (node (node (lf 23529856651) (lf 14044983498768) (lf 23529856651) (lf 23529856651)) (node (lf 28604965) (lf 7191378370007080) (lf 28604965) (lf 28604965)) (node (lf 10354461197) (lf 29976721456) (lf 10354461197) (lf 10354461197)) (node (lf 62248651) (lf 11704633152550) (lf 62248651) (lf 62248651))) (node (node (lf 24333593235) (lf 58820192) (lf 24333593235) (lf 24333593235)) (node (lf 7395894803) (lf 30112530486) (lf 7395894803) (lf 7395894803)) (node (lf 30253883081) (lf 16239307053064) (lf 30253883081) (lf 30253883081)) (node (lf 25579375077428) (lf 16239836557348) (lf 25579375077428) (lf 25579375077428))) (node (node (lf 10069198377856014) (lf 12802238986264) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 7664849433) (lf 28355622920) (lf 7664849433) (lf 7664849433)) (node (lf 111305) (lf 16239308101644) (lf 111305) (lf 111305)) (node (lf 203021) (lf 15966568216624) (lf 203021) (lf 203021))))) (node (node (node (node (lf 75399) (lf 220445) (lf 16379155085362) (lf 75399)) (node (lf 13215790084240) (lf 25809682456) (lf 13215790084240) (lf 13215790084240)) (node (lf 25145463962) (lf 28356669452) (lf 25145463962) (lf 25145463962)) (node (lf 114331) (lf 11701117801484) (lf 114331) (lf 114331))) (node (node (lf 7048438653193348) (lf 216399) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 5335924988247820296) (lf 24469072926) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 30789702341) (lf 29973575716) (lf 30789702341) (lf 30789702341)) (node (lf 30722629) (lf 12253580518420) (lf 30722629) (lf 30722629))) (node (node (lf 6581131785) (lf 13216058474526) (lf 6581131785) (lf 6581131785)) (node (lf 14910508559) (lf 7471892081439790) (lf 14910508559) (lf 14910508559)) (node (lf 31863442061) (lf 28371355708) (lf 31863442061) (lf 31863442061)) (node (lf 17074789935) (lf 23932730418) (lf 17074789935) (lf 17074789935))) (node (node (lf 48050839) (lf 7470651104317456) (lf 48050839) (lf 48050839)) (node (lf 8201201173) (lf 27430787136) (lf 8201201173) (lf 8201201173)) (node (lf 6128138514200037396) (lf 12112897269768) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33081643224) (lf 8315628749348902) (lf 33081643224) (lf 33081643224)))) (node (node (node (lf 18098693) (lf 207143) (lf 32779566140) (lf 18098693)) (node (lf 24337795717) (lf 44060700) (lf 24337795717) (lf 24337795717)) (node (lf 8740697655) (lf 15346760698894) (lf 8740697655) (lf 8740697655)) (node (lf 59095757) (lf 16236615331852) (lf 59095757) (lf 59095757))) (node (node (lf 72205) (lf 220075) (lf 72205) (lf 72205)) (node (lf 87595) (lf 8951007962242078) (lf 87595) (lf 87595)) (node (lf 102985) (lf 29974100006) (lf 102985) (lf 102985)) (node (lf 29150759) (lf 12114507882516) (lf 29150759) (lf 29150759))) (node (node (lf 28097979023) (lf 51211318) (lf 28097979023) (lf 28097979023)) (node (lf 16378903745678) (lf 6556824327711796) (lf 16378903745678) (lf 16378903745678)) (node (lf 32132931215) (lf 16246171031632) (lf 32132931215) (lf 32132931215)) (node (lf 29153841) (lf 16383194750032) (lf 29153841) (lf 29153841))) (node (node (lf 21649238665) (lf 8949356815739920) (lf 21649238665) (lf 21649238665)) (node (lf 24340417173) (lf 28506630216) (lf 24340417173) (lf 24340417173)) (node (lf 111315) (lf 8316999112361992) (lf 111315) (lf 111315)) (node (lf 33355327) (lf 8174891796815914) (lf 33355327) (lf 33355327)))) (node (node (node (lf 39654023) (lf 213303) (lf 8319482677219408) (lf 39654023)) (node (lf 23532490375) (lf 17482160576540) (lf 23532490375) (lf 23532490375)) (node (lf 8470158879) (lf 28358768660) (lf 8470158879) (lf 8470158879)) (node (lf 7931769028452512) (lf 8390117173024780) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 10611335695) (lf 203659) (lf 10611335695) (lf 10611335695)) (node (lf 11291149) (lf 6556822717099048) (lf 11291149) (lf 11291149)) (node (lf 7614145052117128) (lf 15352405205034) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 31333388969) (lf 16375128554516) (lf 31333388969) (lf 31333388969))) (node (node (lf 40708755) (lf 52512328) (lf 40708755) (lf 40708755)) (node (lf 17064465) (lf 8949636793922614) (lf 17064465) (lf 17064465)) (node (lf 21274129) (lf 7328125834763272) (lf 21274129) (lf 21274129)) (node (lf 41521) (lf 8385584908751908) (lf 41521) (lf 41521))) (node (node (lf 12803069781130) (lf 7895337473710096) (lf 12803069781130) (lf 12803069781130)) (node (lf 5588619561984091158) (lf 14518635730952) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 23374409) (lf 10189288777740) (lf 23374409) (lf 23374409)) (node (lf 201987) (lf 16240641866794) (lf 201987) (lf 201987)))) (node (node (node (lf 4758337233298133510) (lf 200005) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 7663276583) (lf 6415534129699870) (lf 7663276583) (lf 7663276583)) (node (lf 50684064) (lf 29982015556) (lf 50684064) (lf 50684064)) (node (lf 118467) (lf 8385581955961870) (lf 118467) (lf 118467))) (node (node (lf 27824823943) (lf 13424765463576) (lf 27824823943) (lf 27824823943)) (node (lf 6589011495) (lf 8950596987555880) (lf 6589011495) (lf 6589011495)) (node (lf 14649952781) (lf 15352406777904) (lf 14649952781) (lf 14649952781)) (node (lf 62772907) (lf 12254925841450) (lf 62772907) (lf 62772907))) (node (node (lf 28628560517) (lf 10464695169040) (lf 28628560517) (lf 28628560517)) (node (lf 25146780339) (lf 7894518477127738) (lf 25146780339) (lf 25146780339)) (node (lf 28105347729) (lf 11288262494216) (lf 28105347729) (lf 28105347729)) (node (lf 64342709) (lf 13491047004196) (lf 64342709) (lf 64342709))) (node (node (lf 21650812559) (lf 5921852599843864) (lf 21650812559) (lf 21650812559)) (node (lf 8739115545) (lf 14527762571272) (lf 8739115545) (lf 8739115545)) (node (lf 63069) (lf 6203738284902412) (lf 63069) (lf 63069)) (node (lf 211217) (lf 16241447173168) (lf 211217) (lf 211217))))) (node (node (node (node (lf 83595) (lf 217375) (lf 27938289720) (lf 83595)) (node (lf 7894515137982608) (lf 8950594840072216) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 17205014647962) (lf 29967285260) (lf 17205014647962) (lf 17205014647962)) (node (lf 128715) (lf 8315212942824460) (lf 128715) (lf 128715))) (node (node (lf 71179) (lf 214357) (lf 71179) (lf 71179)) (node (lf 23800925833) (lf 7894102402167838) (lf 23800925833) (lf 23800925833)) (node (lf 8036632798268098) (lf 15352403632164) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64344805) (lf 6274108103346196) (lf 64344805) (lf 64344805))) (node (node (lf 9575653213215756) (lf 13426111840296) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 23802500775) (lf 25815449646) (lf 23802500775) (lf 23802500775)) (node (lf 8317833031813260) (lf 31197024316) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 34288291503) (lf 26348652600) (lf 34288291503) (lf 34288291503))) (node (node (lf 48053911) (lf 6415532250651664) (lf 48053911) (lf 48053911)) (node (lf 15717393941) (lf 28504533056) (lf 15717393941) (lf 15717393941)) (node (lf 32939281045) (lf 7330599735944200) (lf 32939281045) (lf 32939281045)) (node (lf 64606424) (lf 16240104992806) (lf 64606424) (lf 64606424)))) (node (node (node (lf 43324037) (lf 199979) (lf 16381571008572) (lf 43324037)) (node (lf 15692244011682) (lf 12531118139420) (lf 15692244011682) (lf 15692244011682)) (node (lf 8740695599) (lf 29967806478) (lf 8740695599) (lf 8740695599)) (node (lf 48719) (lf 14312462645260) (lf 48719) (lf 48719))) (node (node (lf 20199949) (lf 201065) (lf 20199949) (lf 20199949)) (node (lf 31590276779) (lf 8952244912832542) (lf 31590276779) (lf 31590276779)) (node (lf 5912387943877872708) (lf 16385209588774) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61197991) (lf 12251947361300) (lf 61197991) (lf 61197991))) (node (node (lf 23798817421) (lf 48842298) (lf 23798817421) (lf 23798817421)) (node (lf 25135) (lf 25817022516) (lf 25135) (lf 25135)) (node (lf 8389164252632206) (lf 16248990390376) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 56913) (lf 11429459545124) (lf 56913) (lf 56913))) (node (node (lf 14863981684872) (lf 8949631693648912) (lf 14863981684872) (lf 14863981684872)) (node (lf 24340154516) (lf 27702369356) (lf 24340154516) (lf 24340154516)) (node (lf 111255) (lf 8599298724896776) (lf 111255) (lf 111255)) (node (lf 17557085609182) (lf 12254899627050) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 52240007) (lf 210235) (lf 52240007) (lf 52240007)) (node (lf 24607805063) (lf 58769436) (lf 24607805063) (lf 24607805063)) (node (lf 5733016363415923758) (lf 29973626916) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 52837) (lf 8384070127462414) (lf 52837) (lf 52837))) (node (node (lf 4866635141830415366) (lf 213919) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 28595725) (lf 7894103744345128) (lf 28595725) (lf 28595725)) (node (lf 8177645701662856) (lf 16247771682858) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61182633) (lf 8601224480872468) (lf 61182633) (lf 61182633))) (node (node (lf 76309) (lf 53560908) (lf 76309) (lf 76309)) (node (lf 25950507665) (lf 25817546806) (lf 25950507665) (lf 25950507665)) (node (lf 21273105) (lf 6906325683415048) (lf 21273105) (lf 21273105)) (node (lf 65923827) (lf 12254093272100) (lf 65923827) (lf 65923827))) (node (node (lf 9998687764228108) (lf 27686640656) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 33065624726) (lf 29972566024) (lf 33065624726) (lf 33065624726)) (node (lf 23368217) (lf 11428944694284) (lf 23368217) (lf 23368217)) (node (lf 209815) (lf 8389846321647658) (lf 209815) (lf 209815)))) (node (node (node (lf 22722974343) (lf 209221) (lf 22722974343) (lf 22722974343)) (node (lf 14107824679) (lf 7893277768440862) (lf 14107824679) (lf 14107824679)) (node (lf 50684064) (lf 31730778220) (lf 50684064) (lf 50684064)) (node (lf 120483) (lf 19075201038) (lf 120483) (lf 120483))) (node (node (lf 7258857692533894) (lf 14594741413912) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 14911036967) (lf 30108860456) (lf 14911036967) (lf 14911036967)) (node (lf 5984586550283113484) (lf 16383601597488) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 55909) (lf 13491876431914) (lf 55909) (lf 55909))) (node (node (lf 14588969297028) (lf 11976528377872) (lf 14588969297028) (lf 14588969297028)) (node (lf 32664021683) (lf 26892341306) (lf 32664021683) (lf 32664021683)) (node (lf 14390073069712) (lf 8314800089090056) (lf 14390073069712) (lf 14390073069712)) (node (lf 33353271) (lf 16377276037156) (lf 33353271) (lf 33353271))) (node (node (lf 15277240429710) (lf 21246262296) (lf 15277240429710) (lf 15277240429710)) (node (lf 10981929802289176) (lf 15343538936844) (lf 10981929802289176) (lf 10981929802289176)) (node (lf 63051) (lf 11288800937996) (lf 63051) (lf 63051)) (node (lf 220433) (lf 8388197859500080) (lf 220433) (lf 220433)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x253618f2418d2e2c98925424d1b642450170d78fc33f09015862c90a25361870318ba585fcd72370617b43d91a746391a5830c45602284796b6c0ba13351a3115a18d45ed1b64174fbf115809a35784853eccfb24194ccf3338fbe45e518324380be29c8d8625a50c73518d5285f9b7141ece063edcdda3778c4926fc4563568ec2122801e1c2447711584761c5a18521ad1ba41f44776d989be11d8fb621a4fa314c845618f907a1208cd2335a19911dc53211d845611384526c99b3e18f907a1208cd233584ca1bb8fa141ec01600684ce339858d3edc53211588023ed9b2618f8fa21618cd600684813edc80a6d54fa318f858911de1966da845611f847611e486b8309ac226f85328659b6a4609b7e2c98d2e115886a006802a04f84823348d521339b7617a863e6c98dce15d907a3e8a1b921ae0c226f85328659b6a4609b7e21a808a6b08b2634b806e2418ede4698fb643d89266b689da09f819121ada9a8309ac226f85328659b6a4609b7e2c98d2e6d19b5623183b621a90c63ec91a23b7518326f85321158d5a120801a0229a9a6d585e616d9b766c98de218f858d26fc9be6d550cb0a986e13eac14615d8dc63738e0a6dd49bf6d991826df8d5a11589be20088066cf877286249bf1159b126d9a1d26c9a17a6d188c61e7844a3ea9a9a26fa1aa19186426de9aae35b80a612990663ec90ca3dc88bd26fdb126d19b661e791826df8d5a112a0c26b084560068162120848a6ab84da15387720299b726cf89be0a9a1cd875cfb642761ab115858e378a1a985ec5ea18a862685e4fab6c49b466d9879e4609b7e356844a8309ac2115808a055848212284da15387726dc9b3e35a82a61b890963ea906212685ea18a858e37b9b79874db466d99b121e791826df8d5a112a0c26b08456183880a16d9a9a022848212284da15387726dc9b3e35a82a6126a1cf86986e1872db26871cde238251836c49b46460879e6d961c3242809a357894586fce726de61b733d8e09860c90a0268d5e252616f3788591460db128309ac26d1a1b6136854e6dc8d1635aa1822c88b266da890a0268d5e252896e36891823ed90ba85b87f1860db1286d854e6dc8d6a34584da112a1be3e8905e12689be17a80a66aba18242d8faa4678edd860db461fc88c28609ad986fcd1686ed19a3b761b78309ac26d1a1966da8d2e2c9a1b66dc8ede13f8d6a112919a4678fa23ea905e42d849a1fc85ea23086c186de0c26b0a1966da8b2601b845635184820229a9a6d58d2e2418ede4698fb643d892617985b62769b766c9a1b33788e0d86ac5e66dd618309986c9830c456024a0c26dd8d52120848a15387161db877a6dc9b3e6df8d1686061a7418a1a346e9095830c0926d184568699a9a83087161db877a6d59b3e6df84523ad8d2286084823358ed64668fa2424a1a21b988022039b260558591868c7926d9619f11484fe1e5a19d860ceb6114a1a26d160c38699a9a0249b46115848a11e8d0e3518d5a14c9b726df9b128309b268609b7e136a1aa063a1af09f9ad986acd6a00e814e6aba1764178fa2466830a2c88edd830c456024a0c211ea1a66a6815616386b685461a71799b55868c4da14c854e6c49b721e58ed64668fa24179092867c9be00386e9866c4ce45dc02a1634a4b2df87c528fca4a3058a3d43cd1ae43c50eb3b0870d11dc0926b0808a6a68052007801a24184563358cda3438d463548d5a11d9b726dd9b7e27b8b2624990ea3e8905e45da19a16f9b25866c58e17a8646190863e6de9aae6c48dca35980a61128cce1298eb61e3870a6cf6197115809a3578481864cdf605a8591861e1866b09b461d19b55863cd5a862cec21c3801e1226187024848a3569b466dfa1831d29b5585fce926dd617b6ab9b7a0588e1b37b858d384ce123358e1985dc44e029861212761733fba16b4709031082cb6a40e91b24534207081802a08253974e58aca2aca1694e5e17285a8a964e561732af8aae5d4616f6d588e26d1616b4ea8a9e4e461670288d6a127616305a8c49443d196443615f3228bd22bd8cad856cc8a2c48bc22e961573228bd632c60ff323a0fd854c156063614f196a14b37b8e51851cdf2163614384a8e4984fc83e84ecf5e3d68d0984de0e2100a1330e7804d26fcd6a12849b326f8b7626c612f3458da184acdea3798c49849cbe20df61232f88381847d1be44e611b3188b2e0efa11744f91b2408611331683be327a10f40791be458610b2f48c8a2b7a0fa3058ca9841c2f20df610332389562728ad229e60ff2558a8183ec9563228ade29e60f73d58f8583ccc8a2ba8c6e32a60ef3d58eca1c34e5b37b8595395ce5a3398e5583ad0324709005839cbe60e051cf410916e47348330e48856207438737d8c490ddc3862df837520bc832311882d838c3320e68401837c6ae2af817608f60db321838e83460d70e883f5834c88283260cf39d8e6a82360cb0c783d5831c1520568c49830ccfe335809212260bf0ac8709) (ReplayFast.packedGroup 6 0x1ee62f70c5a1bd8bcc32e2f383798bbcc1a307883587ecc9687e62eb322a2dd8b9ca6e08162e3046a12142bc10a03d804d1ebc7ae20790ae430d1be43050ab47090a98b7cbda32c62db38d8f11452d1c24528b693c4cf123c68d09472d1ca44bd19644b62d7035835d8abc2ce0d64f833258f568ab8f818b4c6da20c4b4b0bc8b498b3cb1a31262cb35f8dc18b1cf0e3cd62c31ae88f18afcb620d562bb03583558adcd4611f60d7325a0d58accbb62b18c9d8abcb922e8a0d58aac1da840622f2c4a22d411d0e641162a731b8af232b50b31eb91b242c62a3459900f46c900d8a7cf0a3c08d098a6cb6a40191c2452629732483f63118f81891cc7a0e58c9e45791c20c588a2891624b89290318a4cf523d38d098a3c6227f94f8f3248f563e3628b2c48c722d262872c48b492d0c92a2d05e1b34e8e09237de3a2379e198a0cb122d0627f0e4884e0f0627b0f0a277407900989cc38e0c59a9a0f560eb83a835904ec316879413704d801604e626f34e8dc189ace3638f8d09899cee63bb8d09898c2ce6d9cb0e6d9625f1bb882d896c6da80862571bb8835894cbe60de624f1f487ad892d1c2457624740c83d56cccc960cf83f545bcbe66cc502b45b902a0f062430e781c20fc61bf2ec8b0e86f50e345b90e1888cde2163621f08583bd886cf0e0cfa20f1bb87bd87ec33e83561eb25589b9879cc8621d83960f561e31ae88fd874c98a44ed13a46f910544fd1b244f61bf2cc835a86ed13a46f9009869cf566dfcf066decc923e05b7344e91be40d5b672cc913e46c90220f05b3f35c8f7d6ccc32e0de5b272c48eea84a8d09407d1be4075b130cb9af73c787bd6abc38e8369a9b0f097ef40c91c240650cb0c9a0d5427cf06426cef2425cbca3cd50872ee8c9d420cc7224a8b45386c1561968e19417c0e641791b63f14d933648d8e2e9507f37b8e4d3eacf563d0cf1e3e04dcb1168d923d04cc733d8cfe0ae870d253ccfe33980b2133400b11d9af6002a1ba6cc400b6d985ea0689b3e11d9af6111894e6df873a34c8eb600288126c9864218f86466ab9b126de80a61e88d6e129905e41891b646e904a42586ea001a1fa11a400b0689b3e2539b7e3ad84766bd873a6d985ea1118dca6c9800a6c4864a3ea9aae052857642091ae426a1e9002cdca6c981a26cf894e6df8eb611d9af61ce9b6617a84461e886e6427918e41a90863319aae1949b7a3748d6e0024cc705280a63318575372c1a26cf894e6df8eb611d9af61ce9b6617a8446190863e1919aae6c49b7a1e880a635b86e686984a5253c4766bd8dca2538d0e34a9b768719b2611d9af6372894e3479b7234a9b7632f90c9372cdc63729b7a41f97ed372cdc637297ef6dd90673528e093eac63e193a1d26c9494f6d981a26cf894e8799b6617a81a26cf84766bd84463ea9b7a191864e1949b266c49aae20480a6052857642091ae419a1fa1254fab3329b6617a81a26cf84766bd844635b9b1218f864a6c99aae204814a15d908246b909a87886e5253c94e6dd907e3ea9b7941fc4766bd864616c9b253eac94e3999b75253d7ee6dc894e6c4864e86f494f6d981a26cf8d4a5fb9b72253a1c66c9881217a84766bd84461e884ea126905e41891b646e904a41f846a3ea85761cd9a9a04f814a6b09aae02197f3094818d5fbcd4a11d9af63828de26c990cb43285ae6a650cb3528e0a3758dda3788cfe3398e1206897ee5fc8a2e28ca0c64329b121508f263ca8dc226b8b9e03187be13450cb6d981a26cf9b2620485ea11d9af6111848e1e88672094818e0219ac21cd90ca427918e41a9086002c4a60028575880cbde3cd41a30689b3211d9af686ec5c26d561af1e78d6e8885b6b0598c49068db56880a21a6a684766bd97ee5fc85de16a9b766c9882620aa20e86ba21a6a69b4611884766bd84460559b56065874217780520239b766da8de234d858e18fa1ba6c4905e138a21d066c19a00681a1433d0ce463908588fcce6382623b2f78ba588dcbe60df51773628dee45d84d5880c4626d584768809af586dccda86d4777118877588cc64a35f85426b647770ac877643a50b741391ba42d622f31a8b4988acf0e889cbde36f8f39888c446138862a12661bb11d9af618f9b126d984e286e6217058a215887d1b64128469331ccc612950fb45690f9886c4766bd85da6d56217190858d884d17a412620f2848a32312620b02182f9881cd6a368620317685aa1779a9a6c99b7685bc15685b61ff2418b26248494f35284766bd805201c806a0199b6a6b09a9a2428b3e25361fb1389b4587dcbc62e961f334f8dc187bc0962cf830987ac6e6879c7926d161e31c79b453d0c0c61344f333cc8b7a3d061df3758e09876c3aa0e9804d3f6d1ba3f661d33749b79873ccf63934f9f3e78011872c44a1e586e53e9cfa600450c73548e0911dc4766cc90c66d584766cc85d26dd859e87261bb17a844a1e7849a1258d6e0299b7a1979aad86ac08a28b819d866c90a253ca2e)) (q (ReplayFast.packedGroup 6 0x92ecc6e85562a38a8a3ed92dc91627d61d32468c5e874a37d92cc8aa8e164af0c581ae0d5900e46e64ab0538195929cba20fd64a325481ae92891b9900e4022cc64a343889858afc98a2618b268af649f2f48cb1913cbde2e78ba226da44e3ce649b0cf9af5925cc3e29149332f18eea24ca281924c0aa04a648f04aa48b00b82f9921cf566de648344b903d91fe3e626d647b28d808e2526477021818d91cc57a20e646f0e8840191ac03a0be64673918a7d44ec98a44e8b2946ed03a44a91b9918c076065802a04a645f2558a79913ced2913645b0208941915cb7e10064533528f39913c9162ca644b2738c49911cb9e29e64432f58ca98f0c3160e383d1047c11e2f78dbe8f0643f4728a5590ec91a8df89f290dd11e4506397317891a8e5a37d90cc332013642f3108a8590acd9a3ce64273558945908c9ca29d641f38a8a61906cbd632e64173008a598f8cc660b3a2ae246a3e1904cf1e6de640f2f48ca9902cd4225164073988a55900e1ba0d563ff12a87c58fecc6a2f08ca98fdc09a35784898fcc9c629563ef316a3d18fac6ee1ed63e72e68f3d8f8e1ba8df63df12a87b58f1cbde36f89b68ebcb9a3ce634f2828c498accc6e32a62733888a55898cd4224f62473c38f39859cc6a32c50871f7908584dc07a0208b45846c0b62e9611324da281841cb9a26a5b270248b4d470c9f2295912244551bf3b89b2546ecc7e8f151b7318a34d46ccc8689c51af318a261467cc9684d51972c3a11931ecc7a844518f2eea245462c7628eb517731ea2b1456c45e45d5157140a165454cbce84143db32183d9125c44a12546eb11486e91b9c4521b946e311486e1127c44a12744a711284a5126c44a12645771138575247c90624749232418921249c9062494a5b31f8a592cccb0e2cc4b2b2c38b290f8cc860f843d332183d10f7cc860f74f773208f75298cc7e2984a5731f8a55297cc7e297446b1118469004d1ae0044fcf46b8fcd3e9d1ba3e9514f46e919d43bd1ba43b504f46e904d447d1964474ffb4658ff92dad1b22da507746c90753ebd1be3eb511b46f9119302d1c230250bf47090bd434d0d246250ff43490fd3fad15a3fa4fd34568fd142ed18e42e4f9f46d8f9d302d1523024faf4558c092dad14e2da40133eb80118f6cd6a128c44a12863d70c783d732183d58f4cbba327cc7a3274b432f18c722d063cf0c983f5834cc868345b3f3249b3d8a9cc8a8a963832f9a381863c06e8636217117a2156b6c45a6b64e1b1178e1943ac46243a51a31dc91a126fc77226f614f362a14d851c45e85160f7324a0f583bc46283b4e5b1178e59122c4561224487115848524fc90a24f494b24289493b3cb1a3b3447f115847d120c456120447b1158479134c45a13444d711684d5161c45e1614cb73228cb532ccc8a32c4caf3228cad32acc8a32a44cf11684cd132c45a13244c711684c52d1cb122d14b4f2c48b4d275c91227549432428941251c90a2514a7b3238a7932ecc8a32e496b2438969165c45e165458b1178589164c45e164458f117858d29fcc8e29f4a773238a752a0cc8e2a04a873238a853dfcc923df4f873248f851c3c4621c3471311887111c2c4621c24707118870582fc46282f63cb0cba0e50ffcc960ff43f332583f10fdcc960fd43fb32583f93e2cc923e2616f117a16d88cc45a88c6193117a19183ccbd283c60e3325a0e1100cc96100495b2568ba58f1c3d23008a598f0c9562b889b9421c31a0d7cbba31e835e8a890858efc9ca29063bb01d81258edc28e04d5b3f3c69b3d8eccc8e2558ba58ebc7561d99ed18ead0c240d6243325a2418e9c9962e95a072c99a058e8cd46370639f0cb837d8e6ced23cd639744e897d072c1c2072804d8e4e27a0d4638f272a38b31b8ad628d50cb322840e432638732183160f5627f31882ce89f62b7115a2b5442cada28d50e346c91092cbcb0e0b3a27e8458b2d410d04243888e9439e36a23a502f439902d40ccc620b3835289da27d1a0d0321a091c243588e98e0cf0e3cf4f433258f41062c18a013637f2c38b2d8dec1760f16377318a3730b3a1bd8dbc0da091636b40790d98d9c0de8d8c952261635f4488fed8becc668be615f108a15d6d9cc626d9635b2f98f358d5c4561e063533cf8d7a2e9634f0b59b658d2cf063cd6347246897d8d0c2d60f063371e0a3361e14fbb004915a3ee633f34e8d098cec3160d660cb32188b68324fab3248fa98cdc092120633304683758cbcc8622ba0c98cad01e3fc4fff4398ffd8c9c3524038ff5448d1c2448622301d818d0d8c45e88843530d88b5a0d462df322840e8b763233018bee0f04b432c48b418c7c1762a6823d420cb12420631b21f88e98c5cb7e2e88f358c4c1d211062af2eca2ad8c3c32632584060fc83820de81c20b790ad423d0e6423508b46590898c2c2ce0f04b4b2c48b498c1e2760d642e70bd82e60136303325833e0e884018bfc39221582ca0f062fb05d83bd1eec9ca31247b71ed8ba2) (ReplayFast.packedGroup 6 0x7af67571cb872a75067532f684228a9674f2f684260de6647104a6459d2c1f68c0674710788ed9d0cec21c264ab01d824a92a57532ae97519cfca962a797555d4caa62b097519ceddb27c3874e81567372678d4202089499cacbe60bca28a9ca8b4d845cb32845a2f92cacbae2ca645334ea451057c2ae057804d9a8c0ba9a867337129eb21789fe19cbcdb63ce61cb3ada1c99cacf0e0cb9f7f3ce837e7cec082350899e2515e873788e0f3548e0d6d2c08a0675b17191858d6bedb167b69e8613e9af96c5db4a13885126c55b4b6d284e67ce5e93008803e0635c6337ba59d708ca7a3945bf36fc9c627df85da7085c6316a85ae7185bf37a49ec216d9bf19c9c29623d67239c89ef216b9c7d9c8c5b616a9c019c7df9670d85da7a8671b1e2a7170ac87119b3e7169b39c2a16c9bf99b3c5be9b367177219efa16b9f9d9c4e71216d85da7aa671370f85aa702670f16fa0859c2c2520a18a799c1c01a00e82fd9c0c3ea05781f99bfe6fe9c09fae16d9c919c0c5ba1799c2d9bfe0667e385be71d66fb2898b019bdc36e04966f33548481936cbaa9365fab7ea88122019f997eae0622039fa99bbcffe45c66eb10283f59b9c65a13266e3934830f2ea830d9b7c17609166db2b58ca99b5cd5a11f66d36f085aa6ee66cf1789e99975e5d640d54eb226889653a66cb831a4759b1e10e0f166c3191a6bf37b85899aec54a11e50a70c6902b2eea3051dac76a40a90a52fccd5211f43cb02183090eec3ba2fc83c99adca5e2fa8c9d9acc08e92a66af024809a2d166ab33b8cfa39466a73358e519a8c4d63c68d8a3df669f38096859a6c82e20d83aa1634bf72fd8a559a5d03e44b903a32181ae2548b6a2fd8a5992fe4be40d669340d8176319a4bd9a3c9522da66832f08c6a8a0a6828a14ec71c18eca3b19b799a2c3a210c66878a1a2820aca68302582f999fcc1a3078839420c9d20134bc72f19081715cabe05d9c55713dc4e0ed9fd190fc0860238b4584cce2e25489c690f8f75072e65a072833b99683fe0fe833a84c4f133c48f8999ec08a97a6677053820199ce2a28ab666f8a4a2db6dea2da3e1666b30f8a35999cd5634266630e88835997c3a20fe41cf25981ce29e665b0e683320fd665750886da50a66533f491858c1c2ca316a3068bf664f01d8191992c9c6297643b0e9870990cc33a90c62732ac89c6254a271901cab2271a40690e664707483f998ccc6e98c60eb0b38bb20e3a0e9990cae632d663f5e48e2a59764a79298cb22de8b7e8a564a73078c1a9299b7998ecbd22bd8cb98dccc620c6a37198dc38e8e166332bc8cb598bc1b698ae5aa0f84b2b317891a2ca60eb0c7a0ea8f564af254a4ad989cc1a6de66232df8cb1980e6025c76617985a6269889f661769c1d989c59a17185c270a662316a85ae71266179859eb26fb85b67a366179859bea1739e99987c59a17285c27e7661b16a85b27f86617168859e6fe6613024a60f3568489982e60a98388ba229951d983d4ee22a960d982e60622788b653c660722b889622c95458bdcc528bd6603226957d97fc31683aa38597ecc5e271a3963a2a43992bc0d692b499326889922e965f735e8d762e965f33148b31874cab287465ef31789fe90d8b3197acd5212265e70c68359978d6da55c88b65e965df246a37d976c836851882d862e18a26a65a30b2a5a1975d01e0f1624b89e83550c3e24a96343030c3801e0c047031c086ee3bd65d30068129887cbd68b1502f0c5838e2ec82ce318a4022cc9136451a16a40ba21e0f45b730f59b722cc65cf022818d972c16201365c71af88f1970c68e09065bf29b8b0596ecdee196858d96dcde243165b33c3a5661bb8f3a1ed87861e08092351853a12065af407a52196ae48229865a73058ca9968c7d20d6659f055858d966c0b28ee618b020a189965c1b60f4659325481b2298658f3148c9d962cb7629d658736d8f31960ce463e2657f85aa4d195ecf0e8d28f3e6de8f8a3bba57735ca29195ccf0695bdb7a3e2a34a95acf3e3d48f4e35c8d3e34265672df8b7a883656322883d9957c08a1224dbb36b8dba342655b3758d09955c6b223c65533e8882d953c6ee3d58835933c1ae9338a5d952cdbe3cf654715f8839950c1ae0f4653f8a49b7992cc39692c5087034908538ece3a38c8d0994ecba26de439f0b5a395078c04e0e781e20fc60cb0e3a0c994dc38e0f5653325a8ba52cacb2a90d8a01935e4d60f4652f8c78e6e27f493f355893d94ac14e06365272558a75948c38e0f0651f197a1493b3cf023b3651b0238941945cba20de6513023a50f3558949942c9528fc41eb2528d4e29041df07781ea01365078928c9d940c1160dd64ff045838193ec7023b364f72dd8b9e0df64f336d8d0993bc9ca2a164eb357a189939c12284964e32e88381937c3260e064db2cca11e4588c9d935cb6229664d322683968f564cf30083d1932c9562c0644f913a125931cdd638361672f0a165930c0b215764bf40783bd))) (q (q (ReplayFast.packedGroup 6 0x176983d18cd81a9e78de21628c2a9a686fe163801a010a7a6055a76265e863261a85da5ff4633606a79e378858e055858a30aa69a1bf801a010a7a665e965618c94cd595d8561769951533d81a9e78de21628c2a9a686fe163801a010a7a6055802a65098523238c923dca79a595a5c6294a82253384c60a2829660c97ca64f67a7354a85a9e4c54e120597b9e7a7626219a4e65e8f723238c929e69656697ca52638829668d581b697a7a66069886624997b18c8626693a79265b581b9e99a5e606989a62486321899a869e49979606e7a669785e6177981a62467a76148c8e32581628858206083a7a6335a5c600584825fd581b606986a5ff8fa2718986e18a989d606c632189a84e718a792606684f6548fa265f58933248c96624950259a994222a9635697cc2a30b8b922dc9a2a697a84e177815664d8586a158835a13d83ea139a29a14cc92325956e981a60a54c5853614a852718a7a6a0198e6643986218c94f5a16cde21178b8e2e48fa23548d9634268536148c2a30ba85220da85a9e78de216380421bf845e2e38b921b0a822354854e3428fa2365685b2e48b725fda8571dc8f35614e7e209f9852a14c88e162983e68a8de2a13c5e669758531b0a7e20a2827e30b8c2a65088369e1876e5fd8de2163802a6149e1a15858531358cd2382583360c9a1560ec1b255a57f75fd983a60485de61467a73238c969e9684b0558361a11c63e20e59bf66f999a16c9a4566fc5aa17799bd62fd8d663885c262f51571129155966c276966684302c8125a0fcce616359ef67b85c268d683b69199de172992da0de836697a16e66885aa64da6f3022a6f1a0dc5ba17799a264d8156164808aa0cccd61205927174859e649682f0558585a0acd46a09c08a12057cb14484e25f25927697a16e668583360c85da649682360298be17698e1a07cd7e1325827a07982660e85c2604681fa079922173992da07c5c617699dda06c3968e168173228c9610e811610d6813351a8119e1cc8a2e58c962dca785a04c5529f2c07e1205a1f151a7c95fde81217885da69157db5fd99265f6851a687681364b85e6652680f7a1a19628e680b15586d1a00e802a01cc92322a7b5a00cc9232299d79fc97455f5cd8a13442633238c8a26982622c157c767597c664885125f557c714785065f159d7675992614297d99ffc9a604b67fb1f7a0e9553cd7e134545f325945e55393f20b398a19f9c1ae61867df3248c969f9a7de9f6a7d39f495559f7e7e63248c9654896c25a6c8aa5a64cc333086e99f2cd7e9dbc0b213462573248c8a659d66a3e49661541d0e28d8488f3248c9622395069f294f5658cd8a13258933248c9659a950222d96155edc62266856433889651587c4da61f986a1458512624a76e5ed561b2e48b961f15507586888f2239505586cc9232594f654d88ba5bd54f73248c96590961e65094f5584ce2253e54f758494f622194ed584c89222d9611541cc92325950658e889253c55073248c9621d887a541556f3248c96982950655b9619650cc2e30aa2555fdd7f614a851265057f75fd85165f1591735fa7dd1eac7aa645996667584e21449961645c7aa136992264984ee14799169db97c5659c4da137850614299669db97d9658c4da1ea99629db97d59f3c0b213367af02c84c59dbc0b2884cd7e1335a039db81629eb8559562c21602780e1533cc9656294ce53188b6561558b3248c96539958a56555c753394e6562c8ae56e54cf22e88b253351cf4738f75534cc9256294d222e88a257154d33248c9653988a6534587b61e987618c99c561ec61e186989d181e2125b546031809a021819879680e7ce67846036279a621809a019fdce222a9990e0a59a799fccf925d367ef3ad8ed59f9cc969f9a7eb224888621e951d9f9cc92325a7e65ab887654c67e73248c9621b888255167e33228c9610e67df133803634267db22d889e54d561f3248c9658794f622a96419dbc6569db67d7028a7a19f4c89a5bd587b17a863218a987a9db99619f3c5ea18285fe622a76e65c67cb22888a655567c736284cd9f0cc8e325825e08167bf3228c969eec28a10e67b73e68f965ea488f3248c96223888a21c95459ecc0a212867af3238c9602a820d5b5c0a618ba7a155bc89a58e55273238c9232596d655b889e54956d73238c9222a889a5b567ab22a94cd562cc92325958a56588aa53167a709482059e8cd6e127679f3238c92395679b3238c92325950659581ae4d5660b3248c9698253433238c9653c962a06b93419e5c14e07f67933238c9237b8d8a397678f09c85599e2c16239667870df84359e0c34e501677f12f87c59cacef29ca658f2eaa58d9dec1ae57d677743490719dccd8a6b6676f3238c9605880ba08347ab1ea9a1e675850e64959f32f98f3d2d9c7461d39f011eac7aa67c851664847ab141852265047a71ea8b661e9676b0588656163676703180ba29e6763378a2159d7c65e163675b43f8fd59d5e75675d875a) (ReplayFast.packedGroup 6 0x2c998e65d088b65ad522f30b8c2a20d8b922e587be9f799e26499a29309c20e3098482022809201fa786397d8d663885ce6024c272e48b721bdcd5a3cd463366b85aa68d420fa0086f618c820e1ac922e686932a309997218f8e5d4cad4fa3978646698522f08386b21ae86321bd8e5e191864218f9a62622997248b8c8e9de8e224ca4e5f68a8c2e30a99a220ea8364d046f718c820e30b8c2a1bd86b23979a2a68693664dc883aa0d53731ae864255b98894d9da2a30b8c2a3248c965398c26a0da84665c4e5f08386f618c8e5e6689a2a4d0c5b660f522f3099a19397c6b21ae8c8e3248c96190863e62299726868c264ce95fa06b94e5309c4fe13884fa6959936a0497e91bdc632083a8063238c925cd8e5e1bd86466229a624dc8a521ad8c2663946f7397a8063248c8e5cd8c8a5d286f648b8aa64d0829666b984a16d9a354d0d81a633522fa018c92323973632595564e3a7e29f946f7397a80608393424dc987648b86f54d0cc923239736322974a09f82862a998f548bcc923239736322974a1ad938e4dc8aaa621988e16e961e6264e5fa0186320838c2e30a8c921909a2a20e936518cc20ea018c2e30a8c9218c8e5e48b9342190937d4d0e8063248e5e323922e5cd8c96555863208393424e3a7e255953434fc9342a018c923978c8e48b9736322974a08386b62a98c266185343a01820e18c8e5e48b93423248c8e5cd8c8a5d293721ad95da2a98c2663198f60a497be13e98d9309cc26303827e0a5984a68d85e61769a72a03993d4fce80618c8e5e48b8c9230b8c2a4dfc83a66693675bd885a52753433248c8e5cd864e192863e61d99c64dc8a52633829666b522f18c820e4df8e5e083a8063238c2e30a8c964d0954a586a7de548883620e86fa191864215e922e4fc93661ad94d61f78e2268953673258c8a10f936548be806325923248b8b8e2e594660ba804e03280fe42b86d1519cb962dc837e9ef83794d0ce5e083a8062e48b961f18c2e30aa7de20e86461908c8a22d96ba32396b23888aa6643989e69e81ae0a59361397ce5e3e493414dfc64e18f8f72671534354a8e5e08386ba18c8c923259342192863e666987655b954621694654d0c6ba324961a54d95264df8aaa4d086b2324864266b9992656879e56e84fa13f97d209899b54dfd37e226936d559e7e619098cd549cc8e32495265c3552b54a953654a820e30b8c2a20e863e19099421ae934332496e655b934154acf923975367636879e6314e5f08386ba18c8c8e30b8c2a3228c96397994220e8646190863e56b9366559952a388997e1e79a254d9cc8e32288b65b3936638881ae62755af3238c923228c9655f93ce5e696e206b934361b879e61f4e5f1ae8c8e3248c8a3258e5e55f93ce980979a5b881ae586864a18f9875397cc8e3228c96397953e559889e388952a586864e18f99c5397c6ba3238c8a22a88b64dd97065a98e2206b961a193864a62746330838c8e30b8c2a3248c8a15b883a18c8e5e1ae934220295ae58e971e4dd970622d81ae5a996121bd563b30b8c2a15b883a4d0880a324962b3e49721587cc8e322a6f9584c64a58655af3248c8a32595463e4953d534c0ce091534353498860838e5e1ae9a164d0953655bcc9255b81ae4f4556f3238c925e755373248c9656053430838c2e30a856e20e86324d0864e3dc9a4d53ecc8e3258e225375343325961a65b879e4d0a7aa56b54d30838c2e30a856e20e86323238c92194864a693961a65b9a161e7934256e8e2256c534313e84e213f97e264ba81268f4e5f30b8c2a15b883a2e48b969f787c6a01820e30b8c2a15b883a18c864e19286f6397880a69393423dc93733238c9232595565cd81ae4e353433238c924d09a5e5cd53433238c9622a8e225524e5f3238c923228c965bd95365bb96ea06ba7f64dc46f762185aa16e85b661a989a9bc97fd18ccb922e586b28ffa7dd083cc8e30b8c2a32486325ed883a223956e586820e1bd86be14c8e5661e8e5e4d0988616a98694d0cc8e3248e5632593429e6880a22a96126934e5f3238c92395987a325987667193429e68e2222a94f91bdd7b630b8c2a18c883a223956e586820e1168b922e587be1bd94d2397961e58a9992647851266f85165f499b62538d3a645562b30b8c2a20e94d2186a79e58a80b21338d7e58e85aa20285b64d08276604563b6859a3e145992d58ad62a16a97e21449a1558acc8e324992e654880a58e8e2258a4e5f5ed8c2e30a863220e888e55b961a0838e5e61e9891083cc8e325a7c208186be534820e6b6a23233484825f6556f3248c96982956ea14a60622896ad083cc8e3258016006820d5edd7b65f2581b60285b663857cb3238c96622820609998e55edc632895a79e5ed99c6693861216d85aa16e997e61599526a185329bc5657494925634254cf35f8532351848200584cd397cc8e3248d8a1338e5e005a83118ccc2a6068de29e7858a9a6858e1bf801a01081569e9863264d9a2a)) (q (ReplayFast.packedGroup 6 0x2de8a49656e4c204a595306a867a08f594b26da4ca26c593702c812d649ca7e2a189562c259233248f568588839647c6ee23c87b6954877d645c4561df56af06a83d9208c572208554722088765ab487b9fa887a551591338aa649643c01600681f9640cbd22b7a1e963bc9c606b83d29208a59639deba6069f71638dd0e73485aa73a58db6369fae80d880e81958db6369f9e2019f81636c812202a029635c90e2c58ba5633c64e3df58c77178b266e958bf2dea515628c46211687c1627dfd67fa8b2675b487b21d8879626c0aa01d812d4eecabe2ae8a964ee40f32c38c5e3eb40ef03b800203c58930cba4fd623cf1e622c32e8ff58871e2877e3b0871161fd23648e804d61ec3fa0ff8c1e98858772b8a45d61bc33e0ff586b2b98cae2dd8b7e29e8c420fc5533317a5dd21ec86e21e9531618cc668de58570c6a5a1614cbae874584b0a4a809221c8869f6583f2a9a73d60cc07a9bd58271c9a1c92d9cc5293647571d58b65606c59a9865813316a521237cc92237481b3558819602c53e96657ff362a6e55facc6e9b657e30c9a6e95f6cdee6c557d30559b495f2c07e9ae57c72f5a349456c65a45657370c99735301cbc230157bf106a4a55edc77a9844a6b856a3fa29a979b3618e515d2c32e9d350832a08a7e259908148bc6ee11c846e48b5743109a1655cdc40a835571f2c4a1f5470c9c6470570f035a5c142bc4060c9838289090ad237cb162438be63c18ba5232c8de23188ca78456f77ed9ffa167a0855bbce024b056eb24289128e256cf2f08c6a8a041db2448cfa2438cee2b981da29e56bb242891231b8af228d56b705f91dd5accc6e32c56a73c199f158ecf62312561f82b9ff639ba0b1076c1da3938a75586ce4e2a156130098cde576c54a12055cf2f889b556ee7229c7435f034835d56bc4669b385de9c454e731894e554dcc922c5890e519cf1e54d53437119c6e1699c2546dcd0a4d08f9a3e4946646d556f153a335559c54ea0a54674a692ea3c1909a3c1802601280364b495662df8be62f792064ac8ac255b923a6dea29648982fe3e28c4610482ce10091ea04a80d6519556f314a1a64a18f06463a58e595915e85a8f8a934926e1f1864e23c55674b48c923c18b162438ba68d28ed255988f648e92d28699286324956e107954a47a926e2b3a6e155bd22648e83964b492062168b95559cc520c9920623d841248991ea0b38ace93654f70e48b9546dd3423e48f9a34294f646d55572f28b45552cbe62c5890e3c395370cb8ba546dcf920098b16012890e49892ea4898f068698c92316870e4a188560e491b62f28ba654d82be0be83c20cb8326406926e95f923954dcf06012a1a61c3928646d8bca242a6262d151b748983924988856009804a0c292d22ea82d674b91b61c99d3154ac32689454f7342929a53d92e9549c8560e483c153dd4f6102841e3248b162438f062f98ba63cd832e0d99262869890a48e91ea48992863bd926e0e38c5a2158b469348c7240d92c2407a37953dd4f610491ea4989206489a1a62b38c5a4a194fb8fba10e8bf54f7012a1a61c3923a4a1926248192260c588562ee82ca31691b28c188a222687ea595926e8f792450c3c30e0f554e70b5838e6dc537f217937d535c2d275d549f0cf87c5519e5be6b0545f2f7a5494fcc3462e9537f0b58c626ab53732f9a3494d9c54e3cc53434b78d094cad32a4d09ee21caa0494d0c71e1c69efd4cadeca806874280b529f4a3891a4a45233055859148bc7b612d84ba87691af84e8835274c1c62748a7930be4c63818dda3df4c272548c662ef891a0b3a37e8e59136448a405301cc6a2d1481b2cf8949205c81a3018815303cdaa93c4b972ec91ad2dccd723798d09223cbd695c46fb3e2a56a6de46030588dee9d740fb03e820e23c44af85b866d043c01600a819503ec20e303982603e934262f82725f140fb0838c0e3228c9603e843a62f40fb083a806303982604380fa32295d232395ce12b8aa630944af0838c0e609828262f443f0238d4e866410f0838c0e609843e677992216a85de661810e67e443f0838c0e609843e64b859e174991e043994910fc20e3039826170859aa0e999a043d94285b40fb0838c0e62f820e303810e03e843ea058b962dca7e20e0443f3228c9610f98bd043e7de4ca40fb12b922e1bf86fa03e8462303a8060838c2e30a932a20e815615f888e013860204384b2156488f3248c964a7923222d9265180c04e3428086043878a34f856912bcc0ea01820e30b8c2a4ca883a53d9c62680860103ecc0ea01820e30b8c2a03e855a12b80ba4ca888e53d883a38686014d0cc0e083a7e262f532b64d9a2a17099e1309d9ee64f4c0f3098c0e4caa8169e1522f083922d4cac77a397cb922dc8f35303c20e3978c0e1db922d303c20e63598e21749902397859e633815686a98ee3038b722d1932a1dc922d4cae8062dc8b960de945e628820e63598e216798ce39785d2640a16e324878664486ee) (ReplayFast.packedGroup 6 0x22ea6098ccc41e8cc689f9bb823da26c56a15780b2135689745e90929ec8cca1ba40ef346897603ba75b9d6891d8a5c40a0c98f068a568932f9815f0e0837a02a807a057688f01fa88b3518485a21c16216168832c78b120c25a271de9a25a1fc09e0158216039687b34691569e7c91e9ccd0ee418604f9cca79d2d2cbce2d2601f37c85917b9dee67b3a0321d0a01d7b9dee67c0871e8135ee71c6872a7b958f763c98f631263ff3c3a3fd95bcf1e2f2a56da1dca7629f896607e68735558ef5a1bc0a617e849d9cce86e9cc85c21719c859cce86e71685da9cc686f17785e21729c499e7e86e9e79bee179a7319e7c5d29e7686f7ae9c0a1739ef9a1acd9294c686737c8589a18c2ca46c64d7448a16a935631f8d7a31da17c2ae0be63b32c4a85d5c7e3b25c7a85f2c68ef55c3caca5c3685b36f812264066132b1a61161ac1d661a84163058c1e29e8b9e0fc51cb4728f7594bc9c62a681ae31981760e383d2936903640f911a3fea52da15c32610383fda14c05634489ee762c9762475d437619d8a1d79d418c3c2d62199bad42be30e0e690ad37dcdf6163684f0b3a5fda11cbd632c8c1a6df683b0d087bda0dc2ce46c68330cb8f0e62868231f388e9913c36a0d9a44d369cdb2369a291989d12285aa625980d03e980912e2d48a61933c1ae85a91223e28e1e93365f33038f3d644ceea644611336d8f3d644cbca84455472a5991121ed54621e586b105986993ecbaa97c4f173c5a4f954ccbae54c589b09298998afcbbe8af522f115922d845cc6284565fb2a7a5f99a5caa29a561332a3a1310e7cbae0e7513b2eb91398f8cbb28f8653f3c7a53d900cbb29004c272a58c25292ca4a3cf64cb9328a390d7c7ea0d7681704d8009a03c4aa0cd680736f89b59fdc7729facec23bd63e72dda3e59f9cf9a3e4938d936c1ae9368a5d9f8c5421b367df2aaa4159f6cf9a5cf67c33e697319efc2d22d967ab3628e519e9cd5a3bd679f1759bf9579cf0a3cf532f4cb80d6579679b02484899e1cda63cf677b244890a291675f2c78b1a1c267573e496959d3cf92516673f84086522b467233e4979d0f7caa606d8e2a98083dd9c7cada0a750872b390859c6cbca8a266fb1bb882e1ed863e23c66f700d804224381fa29e6417448a16a06b83de0f68b6290566eb02299857fada3216a99a97e9e09a7e985a67fa66e70cb87bd9b8c0fe8e759171189915040c10284966db2728a7d1eecc8e1ee66bb24e8b459adc1b64ef41f32898a1229d41e707981f19a6d0ee45f662706ba4cf9338b62298662306a970d986ce462b465630e5a5612b4c9ca2b4a525984c0d6090660b0f68636422903d8b3cd0a84ea2cd981c9c6935c1ae935660340fa16a44b915e9ad656306aa5618bdc2d28bd64e32dea4e191ce1da91c804d977c2ce2cc65c300880460be65bb831819d968c85a89549df27780f1966d00e8ce657f336870d95cc5b277d656b0178d2a11a65530aca54f0248309206c09620665233c7a54e1bb8f8e20b83aa96e87b588bc88288b651b246948d909cb46909a285551c89255148c723188d278561e785aa1e5945c8ca792650b118845e20b64f3073a1d993acd4e352a281939c0860bf64db44c90460f464a72a7895206da4a5932cd4e38264b7271a4b55d7cac22a9975d930ccfe38264a72288e2a98a641f37e934216f85d67d8640b254a41d901c0aa01363f30c5831e508639705d891a465638b017846907ac1ea28e637b1a286ae4d442eb2fa83c5044c1120ba83758d1ca1a94663070359775895cc6605f83c5890c08a055a832163565359481ae4d45b736dc83d988bc88a58361f72728ada29061d305c83c5872c95225f61ab02e81f9866e43e064618b2a3a50985bc4aa3c787c5858cad632b493724d96cd82cc85e525569b22d9699451cffe45160af3c78f8d81cc4925984fdf0cba4e53eccfb23f760372aca345806ce026f75a872f49a85275cdf62755fd781c89ee71f5f832e18f7d7b8cbc288b5ecb2f489562b789ad790cfee0905e133fb823d74bc4aa8fa5ceb2f0a43e2805c5f2b789562f4a18a6405c473f68fc96e9cabe05e8e0227f5b7385c823d6d2ce3a3df5b1732189c606b8a9a63b83d22d78fae40d5a872b78ca969ed156028905d563c68a1a9958d69cca9606d9911302c9c64488c0a2d7a3f1698e04e1d69ee5697e7567b4a0121cd9d855b8cd92134563b3408cfa2449639586ccee2438cfa2449619599d6e222b9665695c54a66d5a371f187b63c5870d4bdd40203692f568ac09a93a5a270248485686e71a1e05a1705381f9680c2b21c359fb13184ca0308d91280cbc288ba42630149fb27e8bea28059ef266a409678c2b220d59c72de8b7e1ef495f257810626d59bf06b8a5966bd9ae79059b7356a82566bdd3a0d39add0cdc7b61f183361c359a33c78f89666c95e26e59933788589661c156065597f35684855c7cc8e255971d07cc1f2013595b656856965ec8a2a0659735b180d64da596f)))) (q (q (q (ReplayFast.packedGroup 6 0x469c736063505b831818d3e7c5428b2469705397f1113e6d65ed8d5a983a55e1368052026807e1a59bc66b7a8fe14c905a7829d3a799a9b279c99ae779844e051890635a80a203a8fc645e8f9e9ec82a61e389be78c505b16f9d2a77f9e0677c9dde25da8520d380a243f8fd603a46971369b9a1a59bde6f59a8ea3f85323499bda6ef9bce25d80a20d380ea3f290ee380891d414de226f49bc216e9bdd34cddc277685ba7734ccb34c8976146a38a414905a46990d23b58cca36869bfa6fa573177a571a6fde0a16a9e593b6cb223b65adf6b785be6b455db01f95d9a6ec0562799d89a6dc9e608c9391a6be9ae77085da77d69af16d85ae773677733d8ef5994cda299480e94f8e77636852f30d392ef4bc817a05f92ed4bcd2f205c93e1935e4d6a6b93b1a6cde7225d9e65a6bc17e4c164d705c817a52a5e237889e0a16d9e59788c5e616f9df56f1dbc617585be77a5bc778285a278846976f19bde1699bc10bac11683942df06b838e05c869608f8fee3fca4d640782e9078c41661b4113077919d03fc326044a1220e0837a2bf80fe0b781e1a6ae1962d369a7105a1f9949cbd22b7a5a6949647f2f7a47d952cbde3c3a549a63e98e54c69a36cc8c463d0586f074986d83ac8821f6a0e9a67cc620b3887621391b1a66cf0e2f9a38287c8f3553cc31e3bf88b653c69972548aa229859d367499ce1e5995d8dfc2ce8df69933e98fe206e698f44d9122862698b10aa155a61cc6297769830bda96997bcc0297b61170b38bb2845697f3bca719a5ecc6e2b58a39a5dcc620b383bda5ccf06889696f8ca83b9a5ad9ee3cc42e70b9a28542bcbe642b5ecf1089ecd8dbc6928db4b4b3bc8b49a59c8ba0f669630afa2f9a57e606406695b2f9a8e1a55cee23baa2695abc88a5ab6953074a65d6d2cbde3c1a34a3cf8eee3b98da66d2694f2f78f3da52c9ca840895628e824a26b69472f789b9a50ca1a9ac693f29b8e55689cd5a689882e99f87723b08fbea1c660b06aa609057c326057693b3569a25a4dc46211687b5a4ccf9257f5d8b3469d89a4bccca12849972e38b762e78b8297d85562658dc18c7df9a7d286127424a5b271a31e296692b07d8f7e30f8c462a18b9e100692723c864e66869233c38be68e08f3634fa7e9848c122848691f0c882de894622f2c08b422c1551f2c6870d53ce6960f854ef88b94f2547887253b54f321b887e53c54673249465a46c32a846622f21da22da45c5be7a3623f334a23d8e2cd328e26913204860e1e8960da43cba684a9799a42ca26384642b2efa5e5900cf0e42658932548c7e2ef8b0e0b38c6290083563b49006404914a4438efa90aa3612f6cbda1089891a41cfaaa19a6be3df623b3708f0e88e5e9b7a6a0cf833a082398a0857a6e08a8248e8e825581b7a6a61e6069f657a6deb27be85a67a6690300787117d1c4fa6b55d4314484fa7a05a637d184e27bc518b750918a6985ebf1d79ebd1cec7327b947271ce87261d49ec11ceded21cea011a3fc54e8ad68fb1538dc1a3dcc923c78ba630d9b7944ecab6246913998ac9522a881ae98a411b67c8d3e4dc40f70cb837e1f180f6046a869879cb5a87990198d0cc628d068f32f98f060c98c96103a2ea3048c1a3078ba63e191820fc669b1039ecd3b3cbe695246ff342a13a3b986fe3b349230168d1625d8b26248a0a79a68da17c2e0a67c38d267c260a734d8d2a82968ef10683f9a3acf0e1ef616331ba16146be20e0cba3ea3c386ee959a2c623d8f3e3bba68a35f91ad98bd16e8f2807a0c247033c3832e1ef8be68b1a38234f87018eac95298b4823228997a8ea8821a24e8920ff68e72f9832e3c38c8a88784265d2a8ae7b399f28f28776304899234fa5f61f0854637068e33e2a34a6de8f3e38f8d3e8a468df04b837da36c30a0df48230e4885a20868d79128d09057c40e2f6815ea15620f3c3a20da34c0c6133415f05783f58f5cbd63c18f2d410c7ce410a3d5a33cb8a2db837d945e136909631331aa13628061ff3bba17b34e8f31232c3f68c48401231e51623288c678d60333c18f894e6c65635f9ad94cbcd2e77e52f74bd932e03780d24e652f74bd94357c0c9e225c891d7b3cbda32e5dfb2c9a1fe85e8edd760c28606647671cf9e4a201881277d47633398dc11cfc8062039df9181c60611a473700a801a04b472b1cf87361d9875e1ca9d811cfe0321d89f021cf9ec11d8c72e1d89ecd80cdd3e751873275447671cd9d7a1ce9da51cdc7661d6873680c671300a801a04966cf9b3a71217985ba6fa5d93a33806a01c9d91a33dd4601b9eed0b6c2a60b646eb3ad86e9a32cd321d9806a11a68c70068481a30cd1e11a68971e5a895a2fc4e211a64ab9aca4aa26b68bb3118401979c7da97968b7105a639903caf690368b3108a2e98b5cbbe8b55e1306ba62678468af109a2e9981d12285a838e981586b2b99869652e8aa6528b09a2acbde2f58b09a29c02e00e8201372cdca1348d7e26d68a30588595982c38e) (ReplayFast.packedGroup 6 0xa72cf4a4ba695f04ea95e48142eb10182e9a57cc5677fcf964ba527300d8042009804a61f4c570c988dd04ecd023418cde33e8cee04e91b60d29dfa31592d22f5a86aa724c5732683120c6a95e3c18f9649c4a9324280260128bca31c9dfe8a0413b0d2923a04e9dfa489a99e4b4413b04ea16a45788760c592ca4b78bba2a492c2489884ea678c5a0f592d2a1882bea5f92612a4ca9231552734b892720cfa9bda73e9c62e569cb49b92261f69e4da71ced25f15dfb24280260128c0677e96cda70c38e89ee27a8ce69bf3c3a95da6ccbca3bc8b4d96acef22f3a5a9a57cc8a2f598d5a56c33ea3a688f154a88da27cd023378ef64dc4d33a6f8d31a25c0de6ad686b3c38c960cf98d5a14cd02a13cd063378cfa33b91b59a4c38e9a4a535a0dcc3630a8ba59fde89e32766ef216a1d1984e6ee98454fb31694f99fbce7e3a08e667fe648f9aba8894edc31692350cf05f81724ed48bf22f90ce15d67c71929ad99eccfb6786638b1d4a3899e4cd5a9fd676f02484819c5d11e27d63378d5a3350bac3260ba664344ba1890e7c9520e748331b58831983ca663955df33c79df1893c31a1b6a24d96ac2f22d3645b0bca97d8ffcef27b8613319486c9296c1ae1aba52e2d88a5963bd11627f51bb3bf88b284c4efb0cfa3fd2fec95238881ae96aa5412dac0d606ba4a246e8d9a3cf8efa9a58b6a2fea5413dac7e60b4a3392d7cc660e38c822718a9a63ba5429368b5e40d8f6a3eb62fb0e3a95e8be62bb2efa2b9250c942916837597fcb7a3df65d731ba8ad95dc42a23f65732b99ecd93fe6ae983648f2ef80d6928630b318a309834cc6605d838e975a0d18f1dd2a2389ad1861e186a1a51470b380d654c91469b76393109a845781c38e06a9e058d7c38e2e54a03008a5c22804b67190a885210c2d62d943d70e398125fb83d50e1c386210632f89d8355429c7d2429625b9c587121e2801e9e4556f55b8781881ccea3c8870e1ef619f01ea48d79ccc5a0e3a5068cb5e671f6831a793e27e788e2768ab5d8b0189d89783c41e93f5e071a381766dc5dff2d19dfb3bc82f977dc03601283466355df37779b7977bcbca3cf5deb035895206c8aa2090a35e2985ddf3c18bde3698f3d774dd426c35dc72d68c9d770cf0680ca5766de5d833c1a95974edf2673c86127d94943025894140cc0d240c5d2b0e38bb2a135bd72ee98556f1c4ca6588d8e3e25bbf0ff83fa2e88c466de513b31791391a0c0d28e443db1a083d96e6c42a9905adf1049b316b4cc62a0d589321ba2592d4c9fe2d48e6629553e3035989146ac38e97f47af2d587ad315cc56327506718480a685d81ba3fa906d400cdd6419494ba1d8205065ca1a67b400795c800616f90026ee819677485a67718d2225251a7193a7c5466c0e22b280e9400c19600185a616e8dfa4149e4e785a1961539e563488e8e7944ed70d3805a03a4d230a18a1a066494b3a59dd51bacbce8a0444f09d81990a9c07609da529065cd2600185a616ea57237e8d324149e1602282a6136854a15385326b59e56778806225d8d6a0b68612730814e0948196276a0a676242db25d8062380a8790a9cdfa95c8d32414800616ea82a3a29e55001ddf237ea57277082da25b82a677f8d26113894a783905277d808aa0a874a120847a7818cd23489d2a1db9dee3ad8ed646691aa45e909243ea19e7779002247800601886ea6b4878e9db500337e82a677f905277d85d277a89da2789d827804d2301b9bbd252cd5a120808a414444f0a99dfe0b6896e95c9dc237e84da77d85d277a854a14c9ad27778062028894a11397b61dc871677e494b95c9dc277d85d277a82a6152a3c60b642a795c9dc235782a66b4a8125768d210a9ddf295c9dc20268d5e122871686584da0b6896e2529e0e5ed877274a9df677b805a0d385d20a99dea14c9dde0289d39252e572770a1962529dde14c853a348dade77a494b348a572770a19613682da25b80a22529d2a016834e03a8fd64349df61749dea153a2067814d130a9a895252cd2295c9dc286584da0268d5e12282da25b876e77d9dee174879677a854e7818d6a4f8a3d90b6e57277091a66b49b9a6f184da15385327819dde77c8d1235a9bd677f8d5e026894a1228b221c582da78390021db9dee1e58ede9ec9bdb45e9199400c09a357848a0b6894a9c6a1c10b6c7160268d5e2528b22206877274a9dee016834e0a982daa2590016f5db9a95c9dc26f1854e78185327778d6a4699ad20289df2136806225d9bd61c59bda78397b61dc9dfb74a9dee0d382a674ec0eaa258fc56f6c71625d8d122488da274a917e1db914e9fb9ded6f5cdfa95c9dc26e69bc6153844e3cc5bc795c9dc237e9bc6781a82a4145bc74699ad295c9dc28659dfe25d9df214a95e96f0c0a235a85021285bbf8659dfe349808a66d847a783871677e5b9b77a85d277d5adf3a49e05469e572770a81278191a63a49de9469e572770807e37e854a41482764695a8f04a97f300a818d)) (q (ReplayFast.packedGroup 6 0x2c7a4e592bd8ae0d397dd344cd123f1641f29496d641b8fea06f5c0b1679c856fadbea7029c1e16e9c49702c5e616f9f656fadc5a7dc85b67f8534390793421689f89166c59a17185d61689ea9166dbea702859a70f5beb16985ca6fa5a6727b9a6590bcd4a8ec638b3348cd63935ee727a9a69781c03601081f9754dd522af8aba4e75d534e48ace5d5518b2af9e051d5c972a6d473b4629d521d59d461d49da51c9c73a1c99ee5309c02e00e81f91cec73a3095d5346287561d0874a754637f185a7d5469c53e46963137229efe178a095874c2b20bf5c531ab868a4d358c76319c51594d6528018e8a80256533998e72800532f59481aa9ad49f71a789f5080c14e0958a6e02e820101bc06e4cb5f0310481c97b6c062a1e40ef01880ed73ac95273a558b01595892d7cbbe2d75e7f2eca37d79acbc28c45e633c7a905349cd267c0411b3c18119249cd362495e33144a389783cdd678657ef2eca985586c9125fb49d75868139076c1da04e416b05a89d537dc16a37d591331c99115bad6ea04e5e0b1959ada339a769302cc7e3025ceb2eba5f9648c3aa64857ef9bd81395a6cc6a73a48932249699249c072249524f5fb9861492cf0604696a62f9a0324928e4604e925ea38524b493924a7705dff3c28d7e67c5def3348cea3c28daa77b8ef5227cc5a2275de713087c5731c8628745cbf01da5293c5cf5a3c55be30d380e9469c0b24695a37198a7715addeda1409e7d5accc729ae54f32bf96b22c152cb6bf8e666c052c3335a7754aec65e9e252ab0cf9a354a9de6278c9e0aa449de54a3c1d69975273391a929487ce460c981f6a4a84022e6a42d47fcbe6102a4dd1ebc8561b6889a0e5831e1f4a86246a8bee1eb51ef406a342215a1a65c651db0cb8bce7834b5f2a8a4ad2a3c1725ad49f705c823d0ece2821de8b4503ce18a449911a31989c631f891aa6380f20ec89f504ec13aa2e927104eca8e04ea1a64ba4a8f77fa8524b28cfa33b8f662d78c6e47b8a8e4768ca23928cde33e8e0638896ee82d51dba148b5e31b91fe4768afe90651ffa1491ee2d78c6e3d992ca33e8cee337842a3928e06388a6cd476e85247b91da477c42a98e51dba148b5e3378cfa31b8e063d98cee39291eea2e92ca009804200d81fe06491da388890a7319e7679a9be206b89ee47751db2f5890a009890e00d842632891d92a3cbd6242802624380362a2a41a10a84262a391db26aa6c626b4a8f2a3928e2a892a52a3ca9a2a391d947bddfe4a64b5f77f929aa148bd64b2a98aa2b8caa77e8a8a47b921e4f191fe0e383162d7a0f22fe92a92d7d21e2d792b947bd226a14a98a47a838e009a852a2b804a77e82fe2f58caa2a28036a2e8042a6281fe4b291ee4b0a60605d901aa5d920547bd2ca06b838e3d9a85233e8cee83c8e4a72f91f62fe8bae53c8312a6f91ed72fc1ae0b38e2272f413b04e9285977cbb23189036847a9c697751cf22d8efe473a0c9a2ee8ba77fc13a77fa1a64a168bba14929a5ef92ea4b28e223378cfa106a15631b8e0633b97be392a6cf5bb9e759b1cdbe04966ab2f789b5990c1b6a596363367a361965cc7255565070b3a5e55aee85233e8cde38296b9936c3160e3a595929c3a2a3b6393226831e0c35ebf10aa16578bc42a98c5b1710183268b8586f61892c158ecc065ed96cd56bc39692952d73d0833ea2e52b703592b62f792894adc90a24380ce035a8064a2420319882014acc392316a3ee05c885a9b14b433bc8b411cfde4a1cf9e2d471c41261b4f772428d02337877ea1c4c4f56ba6cd309dee63099ebe1c94c277b9874a1c9489f941a5350b7c2de4b7413b04ea8510b7cc5a489413b04e929a0b7889ea2b8c6e4b0489f0b7a8ae30797e2322954a4b28c7e271889e8e4a9ca489839203c903649ca4d249b489f5d092d10b7ddfa4b482de009804a010803661f92ca04e929a30992262f597bea72a86a2718c7e0e480f247192ea49b8e222278efe3dd4c2704e929a309880201080364b08c6e855841a07fa641309cbd610aa2a64b042df04e92ca0b7929a4818c262718c8a31383160e583ce2f58c8a3c192b677d8c1a6688caa3878a8a93691e9313c04201283ce20083ae0e58b16a72963a31391f247a4c2777e83ce10aa98a98e8c1a4ada9ca48192b230952b72f58c8a3c1a41277d4c2748a92d630992b54acc9c60e58c7e92c903640f80f244ba2724aa51f30c59b150b7c3960f3813a20092ca01080364ac821206b81fe4b0a64247c83162aba54240f912e3fea0f20b7664331b8bd63228cfa2c5804a0108cee337a0f20eb963a3c19df66688f3e9aa8dc21ac84aa16486654acd2c22f58c6e4aca9d247552b331ba15610a91e94a3d28e10a91dd0b7d28a25480d62988e82090413b04e92060b7a852322954a49b42df4b2813aa579272a1492064ac8bd648992c2213a7528ac91ea2a282dd4ace9d6a2c9ece2bd9dfe4898c1a4aca0da3e1903e387a641a75c31e489a52e47a69d32bc8ca9) (ReplayFast.packedGroup 6 0xcc840280ea01221f87a258d9f3219288da7f2433329a8f5650a82ca5aa928249e8f4e1c195960f388460cc83ee1f3a03a73ea012761887e1b782fa014808601e9c666d08142085809ea6455973d588463119b3256596aa1f39e35565cf9a56558a70c4832650887e640a55973d58f4e3119b321c188463069e2a1b6a1565b74a6b3d588463d3949629a8706624949129ad2224898f5621188c2306959651d8a6a6328bd68558caa646842e09a8ae662994b1646cf4e3d48c36324832e2f9a3827778c0e97da99929acf56525959651d884621c8f52311833e1009b323c799a229a98cb3e694bd29ac40e29a93e60c094ba0b49d8d629cf5652588723119cfe06d94620cf840161cc62e1859cfea289f8d565cf1e3d58f4e5658335607db2e1409fdd57ec65266855b30cf81d210055973d594962118c4612a946e1f884aa51b84c280e8876518833e100a7c60749fca1a89305211c84682c551f2c7951d531cad6272a47a8ef54032f9a2c5353cd4e6999a6d39bd40239b8e9e69d54036a08e8669b45ff56588b6531449b17f8499171d40217154df56c95fa22d94dd51fd8b26a28b2669a540351f94015f3ce6e692547f168945396d80013b7c45e2c68b163b7544764a8506684540317393df1759a414f6c45e2c68b163788d523424edf378a33d34ac4f634a45c717185ce64a4d4f2799ee5344c5369f347932e18b8a1ef449b35b8499123cc367e0406f2e18b6e3cf4003000991a30e8c36665848e01b876e20f879101bd8a6000991a344848e2c48b8a2db8d4e1dc99ca01b93de6698b2634b93da9bc8ede0df944d3b7c4da344848e1c5892266080026468456901a81214d987266c995634a9bda3b753db66589224f699814f7c0026468d1224899822c49a2a10f8a1a66e8e9e66a406f6638b122e18b6e0d397ce01b99a69cd8f3901bd9ca6658922660806e4f6c5d266e406f2489982000991a1158d120d397ce901987263282722c48b264f1822a66a834a1238716289a46225b806d353cc3630e883e6658793662998e2e18b8a66787be1e488065aa4d13248998266585ce607448f30d8c3a20e848d32fcb122c78b8a2dba8d9123cb1a2c7870e1238cbe663981e6629996000991a2e18b8a1c687c24f697ce01f853611e4cbf6629996000991a2e18b8a02293de66387c21c68cbe14ea889123cb1a2c7870e66299963448b1a2c7870e662848e607998e4f797ce000991a0228922660851e500a88a35354034f780026468cbe14e99561e5967532fd7ce000991a66c8cbe5a08b122e08b6e26d89ba2869a294f7c9226608002646a67a66ea88e3a499b1123cb1a2c7870e6629996000991a4f797ce01f847a14d995666387961c6999612398a60ed947d4f7cb1a2c7870e662999634493db0339996000991a2e28b6e66393de629837e0ed834e4f653df2c48b1e9534d4f66c80ce000991a2e08b6e3ef99a626d89765674d131c6998d248cd4e5f380026468c3a30d8b8a2db89225ed98a634499b69b5999660787720ed998a20f998e0df834e7b693dd344cd4e5f3800264689225ed98a601684da14c854e655998e66c80a235a8d1266989766f88fc645e84a21e3879626f9989344c0a2000991a5ed98a60168b12860a3f625b87161dc9be23449989248c0026468b862db99ca24894021538f39500c00264680922e18b6e1208d463ce49236638d4e5f398a601680026468b122e28b6e0d3837e50084da14c854e65599b20288d6a3458922669a18225ba651500cd4e5f3834e000991a30d8c322c48b822e1a1966698b2650084fa14a995666c94ce88c864e63399c22a1945238894457b6c8066674d4f000991a2e18b6e576a8123568f3934acd6aa1b46e335c86e132fcb1232f4ccb25d9ed9000d98e665800217099811b8cb1a2c58d3a95640031b88002655845a2c68b1634a99c236291a65f3a3463758d0a34e8d4a35399b26728cca66963479ad9995424cdd63944d2b38780026558c322e08d2a2a1a2328d14d2b34aa3da42480026558b862dba42e9f38d7e3cf642f3878c362e18f7e42497ce14495fa38a95958f6c00265585428d1ce7266c5093000995619399c266585da9ad981e39fa90a66a4d2b3dc999d32fc96e25d897a669a34666a47132e18b6e3ce46e31c5874e1d498a667287121b8981d1c4c086a2046e390b85e266e448f01ea881003cb122c7807a9b140030008d3634a8d1e66999ba66c8e127838a166708e7e66a400300090624138b862e2848e1f186e2a2f8052017806a5f398a69b398c9000cb862e2848e1f186e2667879e1388b12003909241280028f684a266c8cbea2f807201799a69cd97cd000c4e22c48002028a8bea3097ce34d99b29cd99a51b9c0a618984951b8c7161c7a75e662400f665999e1e78b862e2848e1f184e230e8c362c68b1e1d0883a1c4998a20186e21b9800ea4b640701d8b162c7814e90166cf2c48b1e9b1c36e0bf66bb9ad994616e99199adc5de16a99b997ecb12))) (q (q (ReplayFast.packedGroup 6 0x49e81d6478936a47a8ac277c93a149ed23648e952e2b09df255651b32b08bde5bf46fb069a3ee53e915e4dea16a075a3c255043fb0698ace8fb91723ff89f503cd4820cc967e03c95160fea0324d68f7a31191b21008b7e49792621bea31546cd7be5a48c465f89416497926206988f219d873e77796811cfe6124a043fb0cc967e31180f25458f5659e8f4e3d4a6461049ade58283fa59d8706a2888961cf40f30cc967e5208f5659e91b25a0927a62394160c58bbe03c967622696864d096915a1c42a23d40f33d18c1a6688e1e62496927af842a6e6a63232d968e5a296862a280f1624cac23168f5659e918e8b09609623d27a0cc967e61cc41e23d527b46c96820cc967e5208f5659e8c1a4d6927aa2b96924a08ac6457a16a934a56259d960a3c7a58293396895e6c01e04b527b505935a46c96825208f5659e927a5a48ac64ac55fb3c1a58147cc8a246251b33d5967a52083920cc967e3d18c1a46ca0f22f4a40ea2b968632a935a5058c6647c8ade5a25597107832e8b851b33d5967a497926246c889a77c967546ccf5659e94820cc967e5a491b24d69482316839221681720f19c76406819a85aa7de958968a986960946ccc5a3d5967a0e4885a792841e505a81a6b491b240d968e0af901e2f1a2565a154672b3a58d4d0cac2227528331691750ccc3323e6969249ed25e498888d491cc1a2f58caa8558f063d48c36324a03273f83ee29b979a2e952433c18bd65f1902b34f8f3d3ddddc23cf4a6b361896903dcf563d38f1e29a832e6288c363248be6552888e0cd9b120df843a36480f6045a7cd29ac32e236da021ef48473d38f5645b9a026c448337eaa0251d9c04a009890a0be95550fdc32610383f50dee40e10b43331d983323d588460de88c2792a03a10d87e61f2d206480888d0dec7660cc8f5621188c20de88764a1927e50a888e1f9843678d476723683322308f5603d87660de88762209b125aa40f72f98f063d38f5630f8c3632484621c19a02552832e223916e0df843a0a3825a91980f51d9cf562119e4a3d58a6a0cc87662f98f0623688463cf8be63c18f4e30687ca1158d4620ca48e3bda35920ccf4e3d48f566238c0e4a1989249b47cb2f9834a3c18f4e3d48c1a32487ca62395960e388320db83666358c0e116926a156867641048331c99a5e3dd87ce49a8c0d1f2c72634f8be630d8c9249192428a4991a97d95b60d987ce69747673d5884620c46a33ef8d5aa1c437b0cc8f5655088463d3837a1c1989254b437b3c188da0cc8f4e3d5837aa0394e10dec3320de93fe1f98a6a2368f063d588462308f4e30686a61d9a1562f5842e32aa40e0a5828e1a895591d9d3fe0b2954210d957a74d902a68083121d987c90dec332236923a48d8f5621188c23d38c362f9988e0cb94666c4888e5389a021f886a60dea4f69ee9fc91d9de2a785863e1d948db23683323d58846230927a540963621d928280e9e4a23987ce57e9fd14a0d5023d5963621da03a1f399a2585527b3d583324d088c2211927a23987ce2368f4e3d49fd24a09e4a57ecf7a3d38f523d595fa1508db636a8336394926a49b8e3957ecf3e67c8bd610d559748d923a4ff8c0e67c5343222887255052837f4a06a61c9f4214c9eea1d3871e7639a02808527b49e888a80e527b3d5954221ca039236c33229a8f5621188da5509502538887220c48db0e388da21d927a20c959149ec68a2368876410927a1f887e6491924256d991a501527b21da039236cf5658d95c222288331f8a0391a8c0de6cb43333d588c23d38f5231195960cc8f1e0cf84021a88c9a236a8a249e8442075824e099813a985883211e801e1c387ca68d99a120ccf1e3d38f523d598a21f187be12e9a0234288329bf9bea234934149ecf563d48332311833e10088daa288f1e62888463d3927a1f187be12ea0ee680804a342883288d8d1214f981949ecf1e30d8c921f180ba1338be636448db3d583320cf8c463d384023c788da0cd48333548d4a1ce46a33118f562118a6a56583321a888320cf84023c788da1f14b579328e1120cc33e3d38f56598840e50487e60b288326bd46a31a883320cf8f1e5658a6a3d588463d388725c6840e50a87e60b287be20cda0276146a30cc8c460cf84023c798a25658a6a3d588463d38f5230686a220c8b5683b9a020129d8e0b282d6515944e1058bc28568b468a1a8a6258a6652d5e49a0cc48330cf840e4b78f1e62899191a8c332311833e1008f1e5658a6a3d588463d195b22d5840e623971a4f295fe1f886a223a9fd2435864a42f88321f24b57311833256c833e1008a6a3d588463d38b566809d8e0b292fa1ab95fa7f44b573c787ca236c66266848cb1f9a0391e8d8562d5a24d0cccf563d387065658a6a21183321e88f56211989250887e649b926a311a03a21c9616232888e5b748cb2308c9a62988c91e8cf563d38706624840e1b7cf9a5b743333d595960cc840e3e697190cccf565aa87ce3d387062118c46) (ReplayFast.packedGroup 6 0x3ccbca0d78eea3cb40331eb8f1e00c87664f99222489833252680f23d38f5680ca56e77c888e0cd830252e94a252f8d8a0b4a53e210a8ea83b802e007892e3b48f3236d946e04c87eaa25492f31482d23d59496311a4fa847916224b94626b791764c1492f0b4a4fa44da16a8bd997a1fa947685b946d211d02a8b148432df902a8c547af00c87664f98f5652580f23d3870652487d21b687ae80c8f06488922632488411ebc30253594b91d9c0324899222198cf4e80c96a60468b710d7cd4234fa28103dcbb62b09e7100ce0321d9803203c8f5603d835e51587ae99594223d38706480920650a8f7a32488420c0944e19882d64ff889a75f48433118c1a2f290963cf8d7246f46631d9803203c8f5603d835e51587ae99594223d38706480920650a8f7a311830251382d675d9d7e225879e5049d56a38866291547af3d5942a0e488564809206311a56e77c944e50e82d61eb93fe6b792fa8d0a10e4a047af2ea8c5a604901e4588ac2327476703d835e03c8f4e3d58c463068c925f893725a9811a35c8ef623d840646f927e4b692361158766a0c92691d9c8561e387061b6889a0c7a0160f586fb1d39ec5101c90a23783fb0d995550d6cace32740f70d7803203c8332311974650b80f655483268f38402101938a4a692963de8f4e3d48c363068c922f98ba6361918229c8d0a36989325cc8f2e5cf8aaa3b4884103dc0f20cc8f565bc885600c942e3d383ce0d680f6211435f00c80f20cc8f4e3d58c1a0d796f250b88568b7a2ea55480f60d6d6f21c196be1b683590d7c032306a8ae1f2435b226a02100cc0323d5835a5c6927e4a1888d00cc35a00c92da4b7835e03c8f4e3d583fa59886fa5e8a56e1c196de1f486da225a0151bed2da4b783922158f7a3d38f563118bb28d091ee2e5902285a8ed2403997a615957a5b7833e1008f320cd8b7236d9a350fed2da4b783922158f7a3878f4e3d1a58289a97960fe978664497a22eca3422e590223b490e240398565b79df28b197722df8f3285b8d9a8d995fd0fec3923198c0a406a2fd00cc3fa8fe80f2215834a3d38c1a1d997c63ba86fa5ef892e00c87ad24bcade38e8ad6280403329380311ebc2ca55a92c61eba56e5b440330fea1660d280f221586fa10a97be30697c63ba87660b28f4e24b8a6289a803200fa5c248d91e207f81ae72d4a630b29252540a56e1eb961524bcf5217a8e5233c888d1becc1a2f097c63ba87668598f7a0cc8f4e3118c924a5a95646f8e3a58f8d865cca8360c486fa4e2842e06c92460cf88965af46fb90384165ca95ae55443fb0cc83fa24b842a1be492f306a1550fecc1a8558c1a03c835e91083320fe86fb4a5929a22343fb32983922158f7a0fe92d24b3888d0fed7be0d28c922eca3422e590223b490e2403a21e8f5985677d926a3668da65b199728af435f03c835a0cc8c1a2a283fa1bea442293813a0b297464b68a9e2ab97720d7957a1eb9df25b746fb2a2835a0cc8c1a32d88f65d143fb0d680f20cc8f4e0fe97464b792da5e58e3a391966224b8b624f28dba29886f936ec35e29895792d8cc1a2b289325dc4a634b692de0b287ae95b96dd24bd2da4b783325d1839203c88560d283025e88bb224ba34247b902285a900e65e985655e96de0d79df2297caca5dc492f03c82ca74d46fb55e81d66ef43fb2a28c1a910435f5ef84124f2435b03c83320d783fa2ee82ca3de8f4e3d48f5624b86fa5c28aa68fb91664039bd60d696aa1fa83365708d8a12a8e5124bcf5631183120c5840255086fb4d094f90fecf5631183fa0c4831a0c58402550927a53e43fb3918c5a3118c3e0fea2fe42994fa4068a8a85a8a7a2e78956100927a65e8ac259143fb0fe8e462ee82ca3de8f4e3d58c4630f928649f96f258d8e3a1be840255081aa4de98765bf8ac28fb916640388f20d586be03795c10fecbba3168f7a3d38f563118c3e0fe928649f8e3a1be8402550838e0f4903a85a900e4579bd632796aa2b08a5d1becbba0b28b7e2e78a7a2a2a3ee459900e0d687ea84495c10fecc4630f90a653e91b22a2a446100435f3d581a60fe86fa0d7927e4298b611bec3123d5928642994fa46c833e49b435f0698a6229b8e460c48b7e2ee8c5a0b28f4e3d48f5638e892e8fb94fa1be916645c96360d7900e3ff970e57083565bf8dba033a1e924bc3122df81a63d5892e5d990a646c833e5a357672b393795a3cace4da492f0698f5630681d62b08aba24b90a646c492f5bf970224ba94946ccc5a8bf8392406a16a0f49279298ce1e4d08a612d8e93649a4a6304e8f568fb94fa457916649f970a448900e2989bd625496aa297ddf25bf43fb0698e1e3d58c460fe91b24d0a3ee53e915e45996f25c2937a85a91224038a622979bd62d88c025aa83d26b795414d0c13a3d58aa62b0970a5d992c64299df25b451b30fe8f7a3d58a72a0d86fa46c90a64d083165a381d649e568f2b08bde4e85343316a2fe406a16a42983923d586fa06983d2)) (q (ReplayFast.packedGroup 6 0x3809c9d411c8965e08fae4f1904666d8fae4f180d622597822ad896e05d93c62259782384819a6558e027279a9e1aca3b5411d1b255c4faf2da842a3eba63a5db4faf2da842a20888965e08c6646e95ae9068a8a2b9978e3958c7e27195763889906862912644c904655c838e8e18f6e3eb557755d965e5e4a48266955af10a978292188fe2de8cba384828605fa01946ecb6a10aa1e1208cb6a56b97165ef882210688965e0a15630791ba66ed3c666dc17666c51bb1069b325b697be5e9986a98ea6465e3976e46e965956bcb6a513971655c8316225978231995ae4f1a52e47c978e59695fa5e9a4b240d901e19e55af55c831610aa63a906976e2b9978e56ba1e259659b3384819a80659ab3c18c2f9148c2d667c38e0e49539660d57247c96592dacb6a65ed9825e84b036498b01655ce120668e021a79c595e4d65e9369791639cc3e31088352dad4ba5c5944e5e888965e08b6a40791622aea3ed54dc0329044b6b0e4a5a1225c9da2258b6a97597a12dad53692e8b6a54da0f25db575f3cc8f023bd4b6b2da915654d4b6b54d841a55c953631ba4422a28bd610a8b6a4f1568f21991092dad78e51383162ef8c862548b6954dc9da22597a1261caca254a99644a91324388ffe2618ea609052b33bb9dc146cd8e6596510b0eea32a0914bb71c8a039225d4ba042c10a9f64573325a83255290ad046c12246c410b15c99565e0997a31693725a9a296046889e55c889640da16a407915e042867a4f1410b316885a60482be8cc968e042976e370a50e2ed8ce66cf8c9e3828c1a442975d227cbe6a0c953666748975b6a4d255c467b0e4a6ed15ce7da15c9956326978219e997a3c799a26dea58238d8e3e3068c3e00c813aa4d9df21a8a26687f8f321998d421938a3629188fe0a08b0519ed97a5138f066de8c4619ea6464f18ace4ac467b80c8e4651396da5e395722a9889a22745739f6857219e9955208cf4a5e9467b65e965a5138f1e6de8c463d199a2208833e6b784021f193c60699a365178679208d44e208957115cd9565b6965a65e889621685723c188026dea8667e359a706da409667cbe695e9281665e9221ef598f2a18139662c6ba9d15983869997919ed65a5db867a1cf597b3e497a5062c316222a535061c186062528f104928d65cc1720ee59573e497a686997150f1c17221983c547bd1723ff91ed068c0de068591b06ba41679058e72b281aa988a1728f058d738095f1629d8a66359ef61799c05635c5de1789c81629dca67c585da823589313a9b090ffe1fa0ff588f2ef80de8d85877590979e38a9669590ce2659057e305a8c495dac0d61f9a326091576749f922221392955d5cc06286a3f959ed67a59f5727022a88959ed48221396795c3dbae76785be758483f307883d5a3c41e940419f005802a067564709c8901182dfa21829ce129dc90e2448a7604e56076069606591859e1749ea9591deba16e9e8d581d81a98785de63955df2dda3ad571c072561cd36181404700880460bf991555ac38e0c59e22a5d540f6fa940e55a85a2702556b5039f9e1739c3d503c5d217585a670a524b17e9f1d44dd24a50349fb2ac891a27e459b1669135557e55e53aa57d54ae4fe8a046673c3a3161f144ab12a855a199827201da15144dd13654a85e2a45552b6fb85b27074667156866609c9cbd542ced28b154eb00e801e06354d701e82f9524cd5a95746fb52486fa75f54931c78722752548f3c1a94d508e5fe67e489f0c58bba227541303594d94ffcf2626452a38faa0ae1bb8d8a4a85343395a38a71752ab33aa1cd4a8c4ca1338f1ea0e44870249a0233684851d4e03a7ba92a21d4874e81b877676352a380e9eea1c7a0210ffe65a0cf83fe4aaa2066b652833c180326de527b2b39e7117fd5c617f95853c4ccd23398f11042c41e0428375040c32a040525331c8bca8a0524f493a0c9491c40a0c9a8928f352032518b4d47bc1728db510b272910946ce2360dd832610e516b3fb8ffa85a916a77183d1455cbd65fa51371669eba7dc85ae71650e786187c140ad0e673143ab1638df616283aa3124f7b3038f31302c40e54a4a3b4e9976a06b955d26ecd525768a1626e41c72e981c630249231c58309071c1c62e98b1209b825e24889bb860a19615389b9248c26662e85ae17889229d898fd071c26609b8ba663c8ba6302825209b8c323048a3a09789ae0998cae07197ba63a897227997263e69755071cba6302825209b8c323048a3a09789ae0998cae1af97ba63a897227992a257797565d481c629d97da68d800663098fe14086e263e4dbb1e7948d302c25209998052d8c05669e4a73094a67528aca2a9ac4a632f28ba5280cd46a3e497b2f789ad24cd66224bcf9a58f47af04e8e5299b8e49016c0a2455897a016905d1d9db526c888126ce46a33d38f5289a8f1112ed4ea12e95091a0e52a005a67512ec89a22896050d7c01692243370b287ea1a04333a4e86a10b4c4ba1f14133006a469) (ReplayFast.packedGroup 6 0x98e8f96250420b3bf8c82832831e08249432c8978a5e7977673a891a0afa50258087d62509e3d56fcf965b9553f56fa8b63e5978a516953e5dd55bf3e5945a83a958156dcbb2941553f0c687da8f855272bd9e6d53bc18a9ed549f3c3832e6654bff05da96e837481f36798511e6cbae254a69666f879a2ff881d4b1e0da40d901e73152bf2eba3953dacf6a89da3414abcc6e2b5a3bd49ac88a6b45243110a9a146ccc628aba1ba79f513ba31858d41dcf1e527502b73ca28e7d94f8b2a691b13d1ca0e2888c490c8c02e0c8a53138fd1624079525296ce967f6452f264a185062c18a14b8e3d162c58a606452f4a08be63c18c924908f3e14ba8325529dc1238ca8a2aba2b25df452f54e97c63b9a1a654f88e22968f062f98f3e80c8d721ab924253b9b7a3d4852e39496565fa918a4af4a5b54e8f062f98f3e490923648e9dc1238d7c63b98f06490953a318957240a8a5a3e2452f2f98c1a32a8a8a3d48c363c18f3e36697c63b98ed24908c9214b926e8a48c0e777a5f656d96c60c480da2eba4a244e96d25fa96c914bc38e3218be6836831e40d903a85a901e43090d614b813a4a197ea213986d14bd076306a1563d48f4630d8f062f98f3e36697c63b99242324a2923039dde97d83220d9926a21388e262195c25bf8466036852d49acb0e61888ea1f595f257095ea5fa881e2eb95f61e6a68d296c38e3878e4656c927e49a92c621d831e2ab8a5a98a92be83c92ad40ad5721ab8f062f98f3e4909236550952e48e95b20e4884e21b8f863d48c0e53887d640a55b3391813a89a553f54f8f062f98f3e49091ea4789dc154fc422a11553b2f98f063248326a3ca69a8b78c122e989928f954d38a48f8550ec2be0ed94d288d53fb00c8f414ccc6ae1a9933138fcf9a38f5377230885e59e52a37d28e8a7d34e3f38f928149cd4023b4897d38fc18a2f98f063cd8f3e3bb92da4b79dc125fc38e31883c28799b651f2c84e5c6418b062897e1f288c238f842ea114e3f3c58e3e869a37a49c884e23896aaa71a37149cd2725aa8392a7352730b38bb20c687da9799e4e4039636437a3193c5cbd63c1833ea1a98a22234e3f8698f0655c92723e28e3e38d813a23092a23c5976622352a349a888d3c5cbd63c19b7a3068caa30f813a3e282ce2ec831a1f6a5e68dd9e4e4028ed249f901e8f587ae0ee8d423698d3a05b8a462bf497f25f8f1545ae3428daa82125fc18a3e6916a25f95b23ea957aa67a3c6222963145acf9a869897e0b38f063188f8a45a8e464dda99e4a8516b21391694ddd53e4dd97060e383166a6a54125fc8c21108f06921a9a23e693f9062cc62062953a8698bd6105986aa2d88c632ea1562a28c1a3e18e1e56f944a50e944286289522eb891a44a91c24388e8a25f55bf8558c1a3e18e1e0b395be5c296fea63970154ec18a3e694563e68f0654e95b20cf99a23d08c463d484021f181d69ea55b33c1a4864fe553b3c1a4866de93fa31195b14fed71a79996dd472ca9e623418b472818a2f588c64fe95622f588c6510a99e83aa1a65a753fb2f588c655c8faa54e962e4fe553b2f588c6510a99e8f1888a589418b06292a33e69579062c18a3c5cf9a515418b3e68189231caf28ac418b2308436231818a83a96dd231cb220c088c62179691231c2ce74d418b231a52206248c7a67971a3c1a0ae883a3eaa4d8b7e36288c649592a23c58dee8974f178998f169cb8d09231e3ea3d58f0663388c5472d1ca3e687ca51551cb4728f9a55e953a58bd54256fc392213a9cd55ccf063e28e4604ea936223553b4728f9a55e8faa0b38c6254b831a1f6a9c686f51cb8698f9a472418b062a99e9779719472c38e3188bb20b3a99e45a83c22e590223b4900e44fa33a54c87ee5f195bea5c96f945ac8c25d99286223971942ce2de30783f5411c0d62a88241405e6de8ca98613fcc1b2a654f4b21397150dec37a9274b6b2a5a649225da72920a4d9208d88e0379016444470352e8702326997a2da472f22d8efe9a4903a1cb874642c47032088b6a5cd88965e0a1a61c08f4a55c97a297896da0e3831e66ea41a2a2a1a65e988225cd957298e8ae6662976e590978e8ea96593ebc1aa6dc470320887022da4f4b10999792dac8222da92d24b392452dac8965e08b6a3d293c63e4817620897a210999b13d2d71655c8b6a3d2882210788965e088aa3eba63a906a8e62b9978e5db96da388a2723bf91c93ebcf925e84b6b2da999e225978231988223eb93c605d904654e962e2af918a06a995222b8ff245a96a24079712a589749411d9825e04faf61c88212dac8224b492ce76097a5208d4ba22588223eb8b6a10693c666d9781208c8222da8fae22583a299197be61a8e56411841a8358b7e929978232e8256384817e3809cad56bc8ba46251b305d8c66271a60663b504798f8e22389964d3ebd44e22597823eb93c62af904605d8b6a55c976e0c5a52e5e38ade46c55772b78cb946ec8ae46251b32259782384819a))))) (q (q (ReplayFast.packedGroup 6 0x3b396811bcc6de3e595811b7cc6a2d292810bdc84e05781121b782f631a928256f88c2836903a4038f960de969651682ca516a42a5dd46df0bd8112166cf964a095810bdc15e21381123bc9ee20bd96ce2f588c2859a3fa10b88c6a5a415f213815e4b392d222387a50bccbe63bc82f2916a5aa0dd98be42b411b3bc81190f6d68a59d960a56981b61f583d90bbc2ee5ac424320ba43a20e418b31ca4fd046e3160624113046815e044840e859953a1e9411305788e204686de1bc83f604487a23e583f6090972259a945a21ca4022329695044c3f677e8bd61f287ce3be81123e593765c8945a58096960e480d21fb83360b2835231990125e2a3fa44397ea83c8a8a16647cf0fd87a31f28f96090972251696e60e486ae1f6831a21b88ea43590da43790aa407900e1e898628b596965e28b425dd47cb0fd8b2d044cf0e0cf98a23bc81120bd9ee11bcc15e238811a1b793c651386f25b68f161e9cf965e946f31ab97160e48f4a2f58f961f6831a21b97a623a8f0643690de6de901e4038c1a618a2d632a97822ba976d1b7cf9686986de103a1665e946df869945a1b786f277ea3fa2a2a1a61ab87a65e28c6605d87ca5a5885e0b28bfe0ee976a069901a40890265dda3028429122403911e5b9979e97989c62d447cb8fe8ef27b8a9825b347a71aba1a64b9a3fa2a28c6a2c483a2325991283c8bda5dd80d6426969621782ca05c91091bce1a64f446df86997a50b9cbca3bc82e5062cef23fd411b2e586f29ed8f9a238811a0628f060c9901600c8f421b74493331a129062c8c249096dd046d0321f28f062f28b122388c96230907a0c98ba64058c56062971a598969221b86da1f3a82243590da42a90be40787a68b48816124a322185861257f82be046a04a4609cf9315cf060c9901631587ca487971a4b6979621b8aae42350172f28ef20bc901696a50af7ce8f39423cf0600ca05e3dfa95688b507b23888c211087ca5c6886e792503323893c9405e45a7df46f305786f13fde45a0bca5aa88d9f3a3cc4cb72c4991231c8c1f84ea8d52f6cf0a8a7a13a9124b97869a7b5238cf962384ab72f28b123c38ba6952a35225a48e3213841685988e125fcb1293a9079238c15e21397a6105a845213e7b605783f61bc479b3e697851bcc8c29f697a118eca7a04e45738fd9b250fdd09e4a041130cf8f0e044439f21796950e2cfb638242eb2ad9145045c11693742432139721078c5e26f441df2838199062dc520ba958d044c7be1f186f212f8111057c39e53b81e2062815e0778f960e2884e8de8bd631893d20fd824256043f759aa56247c83f340f978a44b8639077c18a0fd8f9621383922f5945a4f485722e5950a5b9415f0e794ee078818a2f68b2e32d8f9621383921ab8bd64b992ea07796e60cb815e56088765008ed225f82be0df80ce0fc8abe40543f35e297ea5e788e264641df4ba92e621383921ab8bd621b916a5a581de560a0da0c7a0d240d903e85a978a430912e43597ea83c88ea5e788e21e69775077cbd60c9840e302a2de937a91e01e8c1e07783f132dc18a0e783892f6c18a2cb83f63e5884e5168572a6796e65608efa58087ee40c43f7062838b3e59721090c40e0c9a8560fd81a6307838a32d8a8a839a25203382be090a32a0f0439f0e794ee078818a3e58bd93dacf0e6224d9331b94c52f6cb222f6969643295824df949e5b94bdb2cb90ca21f95820e38c624b196e52cbcf964f449432b5a42121fc32e88348632e98d92a34481f5418ff50e7c18a0e78f96516439f06281e253b839e3e582ce2f593d23da86ae8c0a21a069969621787e62ff978a83c97ea5dd979e035a326411439f078818a3e5945a5b993d20b395b6402901e0e7463b59a89da5faa0f25e79876238a5925dd459b5e7988e5dd457356d900a407831a0b38bd60ee81765e297ea83c979e23893e25dd439f2189971078c18a2c8894207894ee9d484220e7832e2f6916e8f285728b882be0339626166884e49c459b5c095c220796fd0e7c4220e78f9621e8c6256097225b9884e6ab82be94096021f59e390e7cf9616683260ba986a0f384229d4978a5e7960218e96962a581d20fc8c1e8579776367839d15cc4223228571166c4229d481da166a85515cd86a0c98be63c3857245ba62e6c58b1e0ac90e5078cf9653b8bd6250818a3189722516a99e89f8bb256090222cb986a105900e5e7a2a656d978a5b9891a2a581e25dd8e5661d95251a2cf3687c8f3d18ed6e6560978a59a986aa1582ea1a2887e5e798760699602551849244c908e18e459b0ba8be642b9b169378ce2115845e33f825e6268e06166494306294ee2f5894249a832e9d484222f6838245ba2e203382be3e5978a580881e5dd562755894e2207955949ac18a53b8942a698f963dacc6251695820b38bb23da9696589966a2189269589c38e74b886258096260f04f6b0e38bb22178f69589d0221fba59954fcd3a3e7494353b8bd606288c656f953e108a572) (ReplayFast.packedGroup 4 0xcc8f961e8859a31a8bd60e7a8b24f4439f59a888a0e3918a0fc96ad0cccf96213815e0bd837a0f687a23b88ed29ca8112166838e31a839e5a584225c8887612f83321d444bf044884e05782f6166837a0f687a20e38ed23b884220cb8f0e2f5a6e61dda39e9b88fde1bc9e69108e72a5a5839e3c3832e8568c8a552a83231a8bd662287c61ef960213084be1b587e21b7978a319876a0af8c068bc837e108a136263812d1b7cbd632286dd0f6c2f6500837b044884e05782f60f68f960de859a230a1668fe842e2bc8ae61e9966a516978a225979d1e9cef24a0437b3e595723bc859a0e38c6a23096960e7945a0b287e6859a3fa0de842e2bc97765e28bbe319a2790f6c15e21381120f682f512dc34212d87c11e8cc8a552a83222346f32f58c8a5fa8ab51b7ccb60bba1d9166e40216643db3c38bd62309ee25b38096859a3fa3cb842e2bc99ed0bdc84e05781120bd86f20f686de56f43db0f688820e38c6a2d287a21e9885e4108f961ab93d11e9cf965a547a331aa8b10f6e0da40f912e0e38c6a2d28f0600ca15610197c63df80f2a2c87a20f6a1a64dd43db22090420f647a31aba37a478a9550f6ce1e3b88f06497935a38ea9564cb83da5a2a996)) (ReplayFast.packedGroup 0 0x15f9c69201044c84e044815e0bd837a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,44646509),(2,14317174956040),(3,28362222217),(4,7154040715702963204),(12,66975412),(17,28501690008),(22,969914851384154660873),(27,118995),(59,1894190602793263113),(60,33077704917),(61,3417908008730141),(62,114357),(63,267901344633604298373859193488),(64,27017947271),(66,14581570246685),(67,27418237575),(68,33309),(69,7611459479351953),(70,55929497),(71,27835847313),(76,24199113355),(77,13766483845257),(78,105667),(87,4403550145197713540),(90,27702433451),(97,3699788614818142854),(98,8635043210946725),(101,16039741299332),(102,53551245),(103,53549703),(104,3753302249181565465),(113,2272956330990003364495),(114,6836922257056388),(115,14321487258247),(118,34150385297),(119,28104794253),(120,11013935364133),(121,3735818307338051204),(122,2032968233056112547972),(124,8390194910039181),(128,16452050296461),(129,14179607584911),(130,2290930479854796317),(131,58550961),(144,8812748282095786),(152,16041623494281),(169,23794096777),(180,16936043631254),(182,3842321375841801),(183,58820189),(185,3970675299255391366),(186,1533938092928676369),(187,14872049169029),(188,28635906201),(192,28501422229),(195,1750392832935080982),(200,1163827537165161588667027),(205,849632958894326690321),(206,6836922257054852),(212,19248976242696),(214,24202299093009),(215,24199113351),(216,31855302282),(221,21515020424),(225,2310084218940545655962),(226,8354394079863962),(234,4511848055746157739),(236,7755433906367141),(238,19524392069132),(241,9998690986243089),(242,14592727393421),(244,19657937923086),(245,1749582213826227220),(247,1750498317336067606),(248,10066995192540174),(253,130773),(254,7755225457046167),(255,6451132996075679),(256,21381065870),(257,8987161807110809),(271,31865277069),(275,27426888329),(282,10280715587439108),(285,14315832778760),(286,24203315844),(287,30648914085),(288,30645766788),(289,6556686783433365),(290,30648912516),(291,66968787),(292,2208627126535142860979),(293,10347922430381574),(294,10351840516657191),(295,10351220965264902),(296,10351222039006726),(297,10351222040579590),(298,3302839425357136525),(299,4295778346932706445),(301,16929599869575),(302,3284965694113609268),(305,12530342776454),(306,15829952975015),(307,15828877659782),(308,15829951401606),(309,15829952974470),(331,1163855207281272557227670),(348,8599858832296581),(349,10492234943714826),(353,25010198154),(354,4259643996797225020),(355,31452649098),(356,31455794826),(357,16105367754378),(369,55337485),(383,4582072756907572776),(384,62740111),(385,1025597568283200200196),(386,4293417954743442986),(396,15352405205029),(398,14320815146638),(408,17557206156441),(409,64056998),(414,19528694905361),(416,14179603914381),(418,16935918080168),(421,23794096772),(424,8989294123900578),(440,16455825729186),(441,10348541979414031),(442,16797136160921),(445,33077702821),(446,6274108106502709),(447,4223477350927264418),(448,55673428),(449,16655125670067),(450,16654588274322),(451,16655125145234),(452,64082131),(457,32795871285),(458,16791486146613),(459,694523872302585524885138449),(461,13766481745545),(462,32792193077),(463,1749968417015996942),(469,3681984076846471689),(472,16180409634984),(473,6274518812227080),(484,55406258),(486,30118287425),(490,15348111329321),(491,8425176216738978),(493,48063654),(494,8811239547181722),(518,32935873173),(519,4921596025857937928),(520,813100675713422602774),(523,49112234),(524,8175029235775547),(527,17209580414122),(528,64604823),(529,33077702839),(536,2272956331814239162006),(538,201515),(542,8949636802314815),(543,25146780313),(545,6768202503454263),(547,34284602530),(548,6768205724679711),(551,66940569),(559,595997009419594941093386),(561,30255717009),(566,4440069457809845397),(567,34276717206),(583,11406618723912196),(584,14588565850165),(585,22276404709925),(587,25815466542),(588,30115191854),(589,16798347274957),(591,16864779538629),(592,16385488820934),(593,15695473642116),(594,2198916658883004014218),(595,16172475043465),(598,4439684908055106198),(599,8177644760814215),(602,15833181032070),(606,14320680929416),(607,4277238524682803354),(609,1984685499427855368),(612,4439755275993715350),(613,16042291978889),(620,15970888681608),(622,2189837756013632381605),(623,32931145381),(628,14321486209675),(629,34142510222),(631,3848347209169083053069),(637,18702442701326),(638,11688644665709068),(640,16042560676517),(650,15213483073165),(654,2346454511205521854479),(655,16245767637132),(658,33078472358),(661,11759150178276422),(662,14317302085680),(663,15420031541777),(664,8670639901215894),(666,16451656322694),(668,7260167389125254),(669,62496963),(670,14321487285390),(671,16383207117966),(672,16383207115918),(673,16383071587470),(675,14044983474701),(676,28642215576),(692,31998188233),(704,4295322534408691854),(714,2093475991198667276),(715,34129084944),(716,11970670340647444),(721,15147331848340),(722,29583829657),(723,16796599290004),(725,8354806125139084),(727,2784586084132881),(728,969752721797568010761),(729,25010984591),(730,22967089928718),(732,4530145099213014178),(749,4268674541077),(753,28642218644),(758,598288106006883776978568346),(764,31856873637),(765,11759150581194310),(766,1172812185147399482385),(769,30254925972),(770,30240748180),(771,8530729726726818),(775,300138674135202012910626620570),(777,11978433962127),(779,17556546367692),(787,31720032396),(798,1750498381620848652),(807,24202299093072),(811,15491466895520),(812,30256771232),(814,30255718560),(815,14524008960132),(816,10773365787747858),(817,16174088808091),(818,3699591022661129),(819,7335878509758284834),(836,15828877396617),(840,28103238285),(841,11407237869474308),(842,20217631886863),(844,31720032416),(851,8318039591262733),(868,4259435575464794824),(873,8989294796833954),(878,3681346082805403164),(882,1995876162727504056454),(893,53304491),(899,31871047845),(900,121548),(902,32122949261),(910,4602202692574348450),(911,12426413471971860),(917,34154060974),(918,16448965138058),(919,125151),(923,16386966265905),(945,17548478867635),(949,4758338403678032390),(950,13103239399000116),(951,16317849118379),(958,24607806111),(964,17555471041698),(972,125160),(977,4511425017169654925),(986,24607806105),(989,8988950532293794),(990,8601648360936098),(991,34291182830),(992,34274623647),(993,66974958),(994,3805351367162385),(995,34290130107),(999,16042292241063),(1000,23801450149),(1001,7081983121665035268),(1002,66942647),(1003,738988347739813192204),(1004,151309),(1005,8354875116201114),(1006,7298155903778819076),(1007,26488164517),(1008,221977),(1011,203529),(1012,207625),(1014,201485),(1018,207631),(1020,11759150042471953),(1022,217873),(1023,221969),(1024,64347885),(1027,215833),(1031,213789),(1034,4293630996130062383),(1035,4087232486191633),(1041,4902700982944932366),(1043,201509),(1044,31720030348),(1046,4511425704482642564),(1047,5316783586016496644),(1049,941559976954068737546),(1053,34273578143),(1055,17486885510315),(1056,2198916836179791387780),(1057,3419213677212177),(1058,217903),(1060,16455824940206),(1061,64612565),(1062,64596661),(1063,66955957),(1065,3416945937627673),(1068,59063961),(1069,160549),(1070,204601),(1073,62248101),(1075,8950868644215309),(1076,208745),(1080,215881),(1082,16861283575442),(1083,201541),(1084,203589),(1086,207685),(1087,208709),(1094,213837),(1095,217933),(1096,211791),(1101,8984407756004376),(1102,8248834508279973),(1103,215893),(1106,7444104811786046486),(1107,201589),(1108,14661582138504),(1109,59088589),(1110,32125834919),(1115,24603865748),(1117,24202299085329),(1118,199463),(1123,1750639123141246489),(1125,1588262417285523468),(1126,4758653892645096452),(1127,3500504125684649092),(1128,32932193957),(1129,32124522121),(1130,1587452352362983956),(1131,2069536933025273955472),(1132,2995352075776534),(1133,8530729333014690),(1134,2712982538435089),(1135,1159188325357606077547674),(1136,1016519721563463126084),(1137,13287466811025),(1138,22550610727449),(1139,4476813809827357),(1142,7507558720156305),(1143,30251778705),(1147,12425590714153489),(1151,25945780872),(1163,6838643336762021),(1164,31455794829),(1169,13357525057177),(1170,3068292482136298511),(1171,1172757472211851555857),(1172,32805067460),(1182,1750496666051164689),(1184,130740),(1187,14250884808337),(1191,3826243522003241536),(1192,16248978569254),(1193,1116197322051418265829484),(1194,34155126446),(1195,16248049867404),(1196,8988882478131874),(1197,3519574730978107913),(1198,32126883471),(1199,1533938090377750545),(1200,32945055924),(1202,8390120401029128),(1205,34273574542),(1211,14039212109837),(1212,3680295223752399369),(1213,3826100923738925065),(1226,16379169266741),(1227,14179603856911),(1228,7892863572542001),(1232,2347050116869593862830),(1241,32795611813),(1244,66971801),(1253,14183645126737),(1254,16034633436815),(1261,1876317633397928465),(1262,15420849431117),(1270,16317441463973),(1271,16246132204045),(1276,595841864647957296680346758),(1278,34273585311),(1279,4421740877484233366),(1280,64056985),(1283,31721608332),(1284,1847706388204150333961),(1288,1206513591393204647317671),(1294,1285897564240906806372881),(1297,14521837052457),(1300,31864998442),(1303,64590505),(1305,47270111761),(1311,4403831274281687125),(1315,66965705),(1316,32930613901),(1331,16035440316069),(1332,8988401048061090),(1333,12389946041481),(1335,2346453878575885483560),(1337,1071499418283345197590),(1338,38609037),(1340,7614214443188368),(1341,4087236386372121),(1342,3418389583510041),(1351,28368791731),(1354,7755433906366629),(1356,23376050819604),(1357,66940596),(1359,16317841236647),(1362,29847547545),(1363,16036109831814),(1365,29583837332),(1367,6556686782636173),(1369,31319214733),(1370,2994524086612492),(1371,4403726887391158946),(1373,15490927661728),(1377,1025039121929406258692),(1378,9291426235685385),(1381,13838566896273),(1387,4473712971364881),(1388,8988677133917858),(1390,14316511238224),(1393,2002029535018371599),(1395,8176613566001800),(1398,30648126089),(1399,64082119),(1401,60935896),(1406,66952879),(1409,31721608356),(1412,26218941065),(1414,14319869312144),(1415,4295746327951757392),(1418,34140111418),(1422,30254925989),(1425,13286519413385),(1428,16386971754544),(1433,2346778138157082770975),(1438,13219151247924),(1441,59081361),(1443,738826216914798516232),(1446,7931148401453197),(1449,66965657),(1452,14872049166469),(1453,4185192337487710217),(1454,53839505),(1459,32808217284),(1461,20218434833935),(1464,2051487103507484191878),(1466,31734471363),(1467,53577325),(1469,8317829131065424),(1475,8315214024964116),(1479,2273371085609177016470),(1481,16035841395341),(1485,25953123993),(1488,30254924441),(1492,14183645102673),(1493,15490524457101),(1495,17004909144244),(1510,7048439057683078),(1517,64309909),(1522,24205675145),(1523,16383584008241),(1524,27425327757),(1525,16448426692230),(1526,32124524170),(1528,2309849960703451027098),(1530,30255718093),(1531,23380213643801),(1532,19364384388),(1533,31733926028),(1535,16448427479207),(1538,12185801661065),(1540,9999035523676692),(1542,16241463478332),(1543,4185542257601958439),(1545,10774465837557287),(1548,5922058382938758),(1550,7258844643729935),(1551,15420595675727),(1554,16039740007049),(1557,9857678894709273),(1562,30253334161),(1564,50672273),(1565,34145393775),(1566,30241013390),(1567,5569182390880286),(1569,6556824489765010),(1572,2995182450250107400),(1575,4402421487757457456),(1577,16248978085992),(1585,2254039801739206746124),(1586,58753564),(1589,27424512552),(1590,16241731885115),(1592,8315216172996622),(1593,53311154),(1597,4511354510035203152),(1600,15973171958408),(1603,11978433175173),(1605,47531668),(1607,13288005790356),(1608,17553049613963),(1609,4295322396969738382),(1613,7048441742037636),(1616,29979668149),(1618,4187236143350227080),(1622,2143431396337335214212),(1624,16448428265639),(1625,34150112302),(1627,56979110),(1631,16860475116164),(1633,14041762306692),(1634,25949975185),(1635,16382399448718),(1636,31858449579),(1638,8177645701632135),(1640,66968759),(1642,34287759564),(1643,8314526829172761),(1649,56979122),(1652,7436158243466800),(1653,34150121536),(1656,17205008345747),(1660,64606361),(1665,4402949244878872597),(1669,6132957785692806),(1670,8601641915345572),(1671,31320526473),(1673,16861415166117),(1674,28507736741),(1677,32122162831),(1685,16860071664265),(1687,12254117392437),(1688,3752846776486359593),(1697,30256766665),(1699,7047339142615684),(1702,10104245042033684),(1716,2994940296313369),(1726,8174203805159465),(1746,8986266843048610),(1754,4511425704497862283),(1758,66974966),(1759,130810),(1769,22827234530321),(1775,34267545230),(1776,20217633197577),(1777,17547939893415),(1788,12254926936114),(1800,2208609392785905769614),(1809,137993),(1811,6202078548474389),(1813,3753196970533992977),(1816,32123737741),(1839,19364911753),(1866,2994939759442457),(1867,12875151531689),(1870,3176526907431739439),(1872,5851883828957705),(1876,7895345002488392),(1888,17549550765209),(1890,22279223282185),(1892,13491067975685),(1904,17554799166626),(1908,2996169743513440806),(1911,17557208007842),(1913,16936043634326),(1914,1984368424414622225),(1915,32943990953),(1916,17550495280802),(1918,30254925464),(1919,60640921),(1921,13423693340815),(1922,22995357327),(1923,62773993),(1924,1984404021099373068),(1926,62248169),(1931,30252827281),(1932,20081805642249),(1944,34273582251),(1946,7931148401453193),(1948,1750498385116020253),(1951,11969020128410137),(1953,31863166629),(1956,42803341),(1958,16386971770940),(1967,30254924433),(1970,15489718126728),(1971,30253593233),(1976,32808217236),(1984,6839052829270660),(1986,8317831813843536),(2001,5638853451076135),(2025,8601228253128764),(2026,15965762909747),(2037,3753900662279150140),(2042,14527771484197),(2054,16239308085772),(2055,33737496202),(2060,130798),(2061,5912387944550011462),(2067,31721605260),(2076,7893269436191271),(2089,11442150190387240),(2095,16654588274325),(2096,24203315853),(2097,8811378329066123),(2098,19670830431773),(2099,16248989605436),(2104,41756302),(2108,59087561),(2109,66968763),(2110,15489718391438),(2111,16383207117454),(2112,27836912270),(2113,8706511870202564),(2114,30253355662),(2117,2092666194026312209),(2118,4439367835568378503),(2119,213845),(2120,13835339641494),(2121,13833189533832),(2122,8425243860378778),(2123,12674428250394664),(2124,16449771217039),(2125,15147331818117),(2126,8847113526539938),(2127,2125489689979423114394),(2128,2347050046295766572186),(2129,33734350474),(2130,16454879108267),(2131,32132126375),(2132,22989052548),(2134,16935246204054),(2136,15490927663776),(2137,59091616),(2138,211743),(2141,10351220562611727),(2142,64084709),(2143,16455287541928),(2144,28506688165),(2147,22280833894933),(2148,53310635),(2149,51728549),(2150,3970782161124006538),(2151,7049264363806857),(2152,201523),(2153,130747),(2154,6133578140294794),(2155,10351841726713381),(2156,31869474987),(2157,124653),(2160,27432946341),(2161,62245035),(2162,5912387943879447108),(2164,14592593963652),(2165,204595),(2166,6838640511356036),(2167,62773988),(2171,16862759955090),(2173,8318657934729868),(2174,25146769567),(2176,64612553),(2178,12389946041485),(2180,16035036089990),(2181,31453435535),(2182,25146780319),(2183,64078519),(2184,19364385929),(2185,33081627305),(2186,32801910441),(2188,31319215759),(2189,20574709896),(2190,1102436881185352412123286),(2191,121575),(2192,11980184308365),(2193,32810053815),(2194,435270455049298007042056),(2198,1154493683242808131282609),(2199,25146780330),(2200,16040145817797),(2201,8636282440346274),(2203,16317849112744),(2204,22969371630153),(2208,16797136956100),(2209,16797136956052),(2210,16796599294612),(2214,5066204208534424598),(2215,17005177570466),(2216,19323213068825),(2218,14252499099281),(2220,30255718605),(2221,31320002725),(2222,9856644067895313),(2224,50683537),(2225,64073911),(2226,16042292236455),(2227,566865534806481813436712090),(2230,8989225404423842),(2231,30256742041),(2233,8423450695245967),(2235,58029746),(2238,1443936741721647121),(2240,25146769038),(2241,8950591323906569),(2242,9998210889430041),(2243,5216919218305548),(2244,8390120402115644),(2245,125079),(2247,4185333223974271023),(2251,10033596720490504),(2253,16798201504936),(2256,9998210895723034),(2258,66971864),(2259,2310120247737570400922),(2260,8671259586045078),(2261,32796664995),(2262,64612505),(2263,4087236379032089),(2271,10351839037902345),(2272,60911257),(2274,34154072750),(2275,16248049867460),(2276,1750392832538721818),(2278,64598133),(2279,14868009003144),(2280,16042560671909),(2281,2273154701721233337481),(2282,520199608588817691063318),(2284,32943220404),(2285,7367300252774537),(2286,5921439235773062),(2288,19657938711054),(2292,24202299088921),(2295,24608595625),(2297,118983),(2298,25146780326),(2299,24202295917081),(2300,24467488279),(2301,51734693),(2302,59091664),(2303,30254918292),(2304,55930549),(2305,14521590422153),(2307,30256763537),(2309,14536653850295825),(2310,59089056),(2311,524930602805904386298886),(2313,3970782161138690180),(2316,6836922120737924),(2317,174925),(2319,15147331820165),(2320,59095248),(2323,1607748053057548363804757),(2324,33079806680),(2327,14321487286926),(2331,25140472974),(2332,2309344394049804110980),(2333,20036262538),(2335,31191304328),(2336,171807),(2337,66972859),(2340,7047339143139972),(2341,8847524772546700),(2346,1996002546301737705101),(2347,7434091262669337),(2349,5987717959399545356),(2350,59087520),(2351,10104240880494604),(2352,62245027),(2353,32140282060),(2357,53551117),(2359,14864923570824),(2360,33193800328),(2361,14588969297037),(2362,16317309628629),(2363,16383072373902),(2364,984165112195654569763460),(2365,26749511816),(2370,95907),(2372,16864778488461),(2373,3970782161138690185),(2374,3681346702626024476),(2375,16454879106703),(2377,32002907849),(2378,19364911748),(2382,66974871),(2383,8987851014893218),(2384,10068163423644689),(2385,17211459460762),(2386,52784809),(2388,14592735267477),(2389,50683561),(2391,30648912525),(2392,19661701529105),(2393,29174361781),(2394,10281334062729737),(2395,17552105893538),(2396,30253331089),(2397,30249672849),(2398,8986884375931554),(2401,64080553),(2402,16384415342282),(2403,47270111824),(2405,28642216084),(2407,31452649101),(2409,30255718603),(2411,14678213414107668),(2412,32798240437),(2413,62215845),(2414,4511425704498371204),(2415,8424486196027535),(2417,50680465),(2418,3500820990655270020),(2419,22183746186),(2420,7047339142091398),(2421,30252827289),(2422,12874478597258),(2426,31856872068),(2427,548792224456107522533388),(2428,4440072760777593506),(2429,8213862748890262),(2430,28359862925),(2432,10105486972067342),(2433,7442766773364734481),(2434,1173351524601920502289),(2435,17486880018094),(2437,23666968716),(2441,14538715573272081),(2443,7471686748287634),(2444,30252810385),(2445,19662099986969),(2446,30251761809),(2448,10071468406488602),(2451,14038137640073),(2455,25140739726),(2456,33603544223),(2458,8847524773337796),(2460,1750392832129249814),(2462,31856872077),(2463,58029738),(2464,8600477307580562),(2465,4403268670215775896),(2466,7894171539812496),(2470,30253596313),(2471,27427658292),(2472,8989219225161359),(2473,16454885153966),(2474,15969948371080),(2475,15147331832453),(2478,16246161098813),(2479,32126885035),(2480,32126886571),(2482,4511425704483954829),(2484,5992634760854028),(2486,16383207119502),(2487,4902736442195976712),(2490,14041767813261),(2492,31853726349),(2494,13288005790383),(2495,31720020030),(2496,6133165420781190),(2497,28494080651),(2498,7297072978272909),(2499,8317816217294349),(2500,11565311006345),(2501,7659361836674353164),(2502,32805067412),(2503,3736205401867753608),(2504,34145354318),(2505,28102189713),(2508,166695),(2509,31328406153),(2510,4258727687518986293),(2511,14252499100335),(2512,16860746704530),(2514,14250078461599),(2515,34131198488),(2517,34138538548),(2518,9330740770671108),(2520,31856088719),(2521,14321487269511),(2523,30645766805),(2526,16247378249356),(2527,16929599073415),(2528,5921427532294665),(2529,33078227145),(2531,3176491726038966925),(2532,32939009701),(2533,7258857692535430),(2534,30648912533),(2535,10386271933336068),(2536,10351839440555526),(2537,16868808157349),(2539,12530342776457),(2540,8354737677247642),(2541,66699329),(2543,4088064381053465),(2544,27699233358),(2545,15829280312975),(2546,30645766793),(2547,15828877659785),(2548,2346201817042747686455),(2549,10351839440555529),(2550,28504539732),(2552,8211176638467728),(2553,17480554693136),(2554,16866929109171),(2555,31729999983),(2556,34141684288),(2557,896327513966534466572),(2558,1533409089457764889),(2559,4204719950711295108),(2560,114368),(2561,7613663612588680),(2562,16037454356617),(2564,61164169),(2565,1922070432198116286472),(2567,16036111405223),(2569,30645766797),(2570,31316855437),(2571,25010198157),(2573,17281662946454),(2575,31049995914),(2576,5922471102452356),(2578,31855302285),(2579,63553731),(2580,114883),(2581,30240748174),(2582,15489718112921),(2583,12390349482628),(2584,1659510224232135193),(2585,33737497771),(2589,2198916836731160961162),(2591,9293627406424585),(2593,25010198159),(2598,4187445390393037476),(2599,17551971936409),(2602,29180139664),(2604,30256738961),(2605,30251761297),(2607,5263726725977360900),(2608,10281059184822788),(2609,30645766795),(2610,20081801185813),(2611,28360124552),(2615,1021878866519700667436164),(2618,48063638),(2621,17552509595286),(2623,31320007333),(2624,16655125669509),(2626,62235277),(2627,595922200399177536163624086),(2630,4439367835569164935),(2633,17549418651303),(2636,30108876328),(2637,93859),(2638,32927468181),(2639,17486880005263),(2640,14388849352333),(2641,15970888682632),(2644,12874072276625),(2645,4602308243673931426),(2646,48063647),(2650,16795657407108),(2653,9998206727893516),(2654,7930736219359372),(2655,28642208404),(2656,4403021897371314837),(2662,15832371253401),(2666,8599858829150868),(2667,22860087309),(2668,28639849108),(2670,11406962991569417),(2672,850137609374258180628)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30123,get4 s30123 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30123 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x272a7654f8d3f64f8a0421389ef558cdefe16c9fa158bccd213356276d59a960879aa929ce0967d3862a81940bb02e8a7157ae0967be90da6d750e7439a079551e08e7e685be720460f1839545574c62654255bf52da08d56de0827bc851a6d5461b09f8ecd183c61a736860e738461b189861a7c7558f6bc9b5e16c9b2155dd5727b0872275155731c7874e75e554773f9f421849f8d4f8d3e24fd4e3738da08554ed53a7bd9af214a9ed154ed53a14485166d6553b810851a6d046238249f9a1889d09549df8e7ba85b281953e313f84ea7b444c713284c6334801612049eb27aa0864f89c85178dd0e6e385e2733550b7baa066541c5e271d53b713184ca00aa83d4b4d2d24ed85e2825862e74354ef3df8f8ea1954c783da8663e153774dd9f4d3c4d9a23c484d1239c8e67d354b77bd85b27e6549f4cb950151edd0e504dcce16c9ce1502db226d886226aa4a632c48a61187d40a1879f521839fa1502df8e81a86167d053f77d29e821459f31187c62a1879f1d4fbe01e3e153e3279a0794eddefe18b9ccd4dddc121789e814b4dc8a18b9b8d4b3e0867bc85e271f49eb7f589ea2789c79439deee16c9f9138ddf9616c9ef1239de8216c9f1d162c8e67f893921628e365ba90e64b98d4677088e6439913a1628e3635c8c6e2f597ea23199da6778e4a37b8de6503905b0229059439c58a2399fe24b9913a6068e365ba939237b8d722f597ea2238e4938dc8e63f79fe138ccdee35c8d464b38e51264cf9650b458b2399fe24e4913a4e692e61628e4604e92d238d458b38c858a44e8d723518dc22f7939a3c188e66769fe267792e63a59fda26490e650397268d28ee646d8de694e50e735190e538cc8e6162853a36d8dbe51d939a7f892e644e8e967f68e325039d3a4dda5bd38ccd728528e323409dc1162d13a4e6a1a6162539b23c87d538cce3246d479b1e6972d15ac56a952855d4e4ce8a7f7487321c9c494dfdfde13f9fc94dddc620959d394ccc22673c53234fa80d652943730dc836a2e952e7115845e60652d3351833138dce36869981a48ca04d4b3ce4604e845e77052c73a6a045162d81a37b8589425cd7241f492f3b89095239c8f23a6a04623994991abcd723608f3d11ee82a11e84823bb8f311a1c6ae24b8f9a1a1868e4c8524b3a6915b3aba08531cce9a3a9a08d17ce432100456b15aa38215745ef798915908dc23673885ee736423717c924908ac2366d5822a6aa455f1578d8aa26460b1829cc115acc7215a52a701fa8413ecc1423ec49432508b765fa5273022809a291465701580e508bc16219542231719835086c2226a5821a6aa4223088822e6e3526b04b81362f9a919490cbd63cf452714984f27d2521f13b9b41480c51e7cc51f303595e9462da5268b8b2662b460b0889ad517dc60a17d85f274445cb172a08d460c4ee7b4450f1439af21499ef5143c50e1429b5945acd6635b9f49195c65686a423708d8222741513b44e9fe2451ce667f9513b3a68e82825512f19186c5420c646420a93e360a485443c99e28f510b19190e737b9139437c6467184fb301582163ec50db34d807213980a225ca79e9e8426f190826e1b150d78858cfa33d8ce63358642a218252117815628886ca30788f606380169c050cb1558d7e18fa7cd3ecd6d63ec8181430c5464e6508f269908d42fc056050a87e711818142ac9a642a427b01d827a9ff4abb2b38ab942bcd52576508f35c85528e84abb2ae908d42ac2922c2508f2b09391420ca6e94746af42086ae1aa95d1420d3324e14bd32f4957541ed83e5d88ab25de50672ac93ad410d0424fd80da4fb5043034941140cd47a38a94b5405d4ae24694a53fdcbde8b14cc73318c493fcd30a05e94ad30bcf06a2a8c2d3f7ce0252a4f4b38097853d0c0064a94f2f05c817e4ec4df337c8f613c8c112319972d3c5ce0272142fb0bea85e6784ecf0019e5938bd8e68644d277199ed216b9f85078de5a0789dcd32ddc667b485e28114cab01d9a8d31cc0766564c5705f9c852ffe4ea0e24bfb04ca4751eac7aa2184b9777fa9992dac41287e47bb2b689ca93c87b92d4ce025104b437be871e80a4ab70ac83c92a6ce025cb498f7bf9c8a16b9fa123ae04e985a4ea86c48e36a6a3c11b5cb121b548cb35f8689225ce222da488b0b38701220c2be0b3a71a1c048773c89de50b4cf220b443f32728ada07383f121cdb2e0859cf121be28a870485f92d8c05213e19e79a484703580da50248432f08c6a90f819204c9699205ca9a8be47e729d90811f8c24e94a47db3c388451f5e7b667547cf2a6a605121c76e12147cb0929cbd1efcba221047a73189e7d1e8c06234942ef2f382ed065c08e0654117194826e8b940ff04580fd1dde25a1c1476b2ab8bf91d4e50a91c46f305290651b7caa24ed46d7831a1991a8e3f658e459b38aa09512fc0d62a88245108c82631243f3061829d0f6c02a0eb439f38b8ff10dec90e244998d0ccc6a28b642f78129f861889cf9) (ReplayFast.packedGroup 6 0x11584da68e9a3e7e6a042373964e5e18dfe3488a2284aa076312a062018879e125906221a90ee15d891e2009faa25ba0262c1955e3b28e4211c91b529cce8a6d64a5b07788e73a295bd077c26e07788e67d3854e4dd90de3999f51239c54e23941df09b854e29681de29c86b641550d70999e59415cc4e41597da35c907e852a6c22fe8f562748b9a6de50575908bfb0a59e5929cc26e1538a5a31381de721a0461559b5e2fe86421808b6683d905605c8a7251d505729c934e3e493552fec54e31385e20858bfa1ac93524b495d24254bfb1538c4e1b286468c4950a235879e3dc9362668938d296c26e15581de6d7854e7be805e8119a4269184da2fe82521a5819a0238086276a07a7678d361d3a8be412905645e90fa247897282190d62969f9e8dfa0952fec1de2fe908f09f9e592fec1de743826e1559b5e1539efa017a04613691467e7908e18488c22fe51474378156854a09691d808e5b59d9e81e90621d38d36413a8bd423c1de09b85566d7854e81184da423510f4d181124bf4d7b6f482167304c7331c9c7e0859d0531cc2320899b8d077c26e15381de3138e668c4864635c907e869a6c1077c26e1538e9639981de094819a31c90de590977e69290d531cce362969631077c26e15385563998c7237f8e02136910e11790de05596420de9efe812828606581de017a47681f9da20d3874e95a905643e891e863896e8278b0634f8a8635ea4f6534978d443c26e15385563998c723a584da5a08e360a1908e230860e2fecbfa549508f1b285ea54988d62fe4c7356390de6d84a5b0a1865229b86811e6c0ae84646574928a5908dc23674e44ef31c93927f8426f13b826e23c97fd13bc26e13b9f263a69f4d13bc26e195937e13d84ee810465719584ee4b1465709b879a1959fe2296908e4514a5b2969fe11e8cf263ca87a1137c4de7ac47a38e992691e6c26e1e687a13d4d81e13d84f26d647a37c992026c3479b09b879a13c921d1e6db2e13e9fc9195c26e13791827ac44df13884de7f2449f028865509bc26e127879a443910a313479b09b879a3d494ee1ae87a2564860e09988f553bd4ee09b86c61159b7e3d3a0325ef8d5a56c4f5353b845609b988a5c48e6635198ca5ef8d723c192826de8ee63d491b553bc49e313826e443e1a69b0a0311e8cf0686986ba9b094ed09bd88e12787a209b910b576a812222cd5a3cc426f222849e62396621e8829231393e244389a66268be62c189ca5da97da09b8a851e8d65657a988a39998ca5c48d4644285be1e85663623888a59898be42a8f3235695d962fd88e62f9889632df5281284fa6d858bf3d28e023e49789622df4e6d796db13ea045598d65642a93e1597dde27d19e3557adc1271984fa6a549eb2a18b05222c79a12795ea8658a3e27a94aa5939642351a812a3fa17e120910a25e80925c38b9a93d909a222978d57acc4e590864641450e77739de21389e35414cdf6395907e180965d1e6d0521f5879a35784562428f063dd8c572f28bde860479b1e687d61279b7e306a4951e6c49e439879a0448a9a315547b7958e8a796505341486ce5ff988a5b650e76329499414c7d61278c4e191a0311e8df1e7e184fa6c8461b10e9051127c49e055861a4fb87a209f82761aea59e335a826598988d1e8c49e05593ee623849e8548076055a5ce595461b12790de1b48286590449f186849e11ec08a11e449f1b185ea23987a234890e601d82a6063947a9c4989a02995be35a93e21278d323a290620db9efa811904e5a69d921d3a8c1439d58e23986c617a86d2230965654996822fec0a21e7849641a90ba1fc87fa1c5834a0d38bfa5a647a31b187a201d818e9c480427a496da760988d1e8ce36239819a27686c617a958e02898be089947a94a86525499682595808e1e790e612595ea9cc87a162fd6564cd58af030a239628cf0a35c945e67c812a158589b2698735623e932580588b0a5829259857ff5758f9a57f55d353186025744e5b36297fe39684cd61bc6ce618c7d6614c64e80c583f3cf8bde04d4e5b00a8faa39657c70d38b515efe34a3cc8bde5e9cd4685f57a36c89b5e16f9a95574d5d2178510f4f8965604d89a6443574b5d292a14fbd0de4fb57931b486ca150864e5e1578f9d394555e1d7065d8577f6918e66693576f92b9a115dacb9a35e86895d9e73e85057638238e6682453ef83d93ed5d2e31e3a29f9e1849d0d5c4d2a25c484fe5c5c4fa6d657138118e8a810570739c8e8a8255423668942137acdea5becd8a68d99621338f1e0319b7a30f8de670856eb09d807664d56db5ab8e967be9f4e138a0455abda6280f56a33798e4d37acd723958e4e8e28dea917a17d5a7c34e80f569b7589d4616c9d9d5a0df8681185b27b456637789ad61399dcd597cd8629e52db4a58f9a4b6565b2b29d51595d6567749f31595d6561399d427b456576bc84e26d0564f593a0863a2a081593ce963a8a08d590d6428228e66821564339f8e9682553f7)) (q (ReplayFast.packedGroup 6 0x153988e09898ca12080920068016083a1961b18d7a287a7b237f965e10c83ea19c4dff47f81fe19c4deb4f48dcf3e493c935ec97a93d8e7e5e384765a79d95149cf521499f2535dc24a01887d63548cbf324848e3e18c1a3118389088c2226764c737f98e727f74a733a08ea682445273d485266c34a5b6eb9c7a2c99c8d156e0425c59f49098d96a5f784fa684424b098824a29ca61631ca78e240424b31c8a729858262296824a1564c7380c861e29ca616098806219a814e156a64e2898c2f30b8e7e3ab9fe530bdfda3a0a08929cc06229c8f860dc8dda3824a7329c861f187996529ce03229c4ae33a88e7e8244a7309886b21f54a6f2898c2d0dccd4a85e42630988371239def672085ae7e644df7ba9f8e16b9c750dce032623426309888e63a084dd098c3720984657a6b9bd10dcd6560a290e5098d3e2018965629b88e6439826239f96ad098cd3a2658656269826213ba26e35d837129bd96a64a84e26844a5b08d866a24c44df1379f25195cd3a2658655239df527bf84e281247ab0078345195d0aa2698a0a27a44ef269a3b5080cd46056c8e6a074063018820205687aa44e84ee195853a351a17e2b8a82a853940d268d64614347ab018820244e89a2813415b0808062056940e81387aa44e84ee14e865a39647ab080815a50380621a19139056c202018815a1ea8a5a0808062268ce1a60647ab14e84ed1a1cd8a196907d17dc5f640a415b1ea80622969a36080815a65887d64b5843a1a19e15056ca5a0808062196981a11684ee1958d465c997a605689a21f58f363b995b1299e7ae143c50e7ac9b2e1469fdd296c20244e47ab08088f1186c7aa51199d908ac22a1869b2d1e8cd4614e848200580928e7954d080c062080863e1e88d8a17b907d1fecd7a6b547a301887a21fe491f31c9625239cd7e88480c662b47fb018820218f87fa36288bf396907d21cce666d847fb018820218f86c21b188f60a5964110dc436796460b8848f0e03088610d0c52a8114203018820231385320d0864e36284ce00584821b186c28e2a7265be4343018820231383425e1845a35fa232351837a53494ce1ae87d50d0d7860808c4e351806235f85328ada8121208016024954e1b48a0223d8bde900a39e09be2c69e4a95a10c420309b908e09b806218283421fe820274347fb09b8062182864e1b2834282386c614c821a36284d65a084da230878e4699b5e06689da53a809e5938d2281e9d8a25d90f643f90ba3f587f21fe8ed61c5834a8829699182c06218287a31509785182c47a18297851bcc516811460b09b9efa7e780621b1864a743814a116821a0de8f12825a0663dc85ea5e488c23749a42691954e1e388be63687b25a0988e1449b5e60280761e8940109bc0621bc860a362864e09b86be0a184ce239819d09bc062182864e09b853221c48e736284ce5be93f6395426f09b8e8a52d4873973a82600a962d1bcc26e21c86f1080c20259348730a1964d1bcc062182864e1b2460b09b9785162e38277f84d509bc06209b8343559854288c8d7e116864e658a2120d0801600d80c637a8286043858a3c7a53e6dea8f634f803226899c61e2a4022e5a1d1162e38a395a10285f426f5598e6658c421b00597f1077c21a21c4063077806223c4257055a5cd077c1de018940e4b9826e44e84ee37b8d7236d8255077c0624b9826e077913a13b855236a8db66068dee095d1b63409dc21f541df01881de44e84ee1958282095860a1628ada1f58e323b3458b09b806213b8dbe44e86562be97d208d87d63918931077c062162811209b913a13b865636f8b063238a6629b855a022938a077844210e8be60c9837e056a35a2e9877a32f461b4cc9fd9182c26e0188559077c60a785406307780624a8460388d8ba267c415b3c187d5018c1de018964e0a5947904fdf969c39c7d018c1de09b806205686b2186978618097da9b0802a00686f2152813e3a29c867439b5e08582c64d4413f7429c826d6821604f93511bcd78609ba1a6628907d186c156854a5ce01d8561056c062077964e5e1815a42092b9056d78619189320569d0e0b1c626819415b3a29d0a04fc62681840630778062593978629b86522c1948e395406309b8062313854a077813e1ac95465d28e8a7219d0e6d782164d4413f09b8062313854a07784da04fa08e7e79c867439b5e35a82161bc83ce186413f3a29545018c1de09b806204f86b21a0964e29b978504fc062077a1325e14063077826e13680628239f9e7438d6a85d906243b819a276815a152813e6d7415b06689da53a9f9e8238d6a743a17641890ee4138612029814a1129efa5938d2281e890633280722499b5ea308fa62c880761c582c60c2969904fdd8a81e8d2259340633a281de09b813e239854a29c80a206689da1ac88c2136a31e810964e37f8d2281d80624d4a0621e78496418906a43b90ba24780d61fe413f077826e2968e8a1528a72028819a27686ca17a808a0638152056813e) (ReplayFast.packedGroup 6 0x232c8ca41d48632c48bca21848cb6689a364b548bf3bc8bca89148935d1811252f488705593ed21ee93695e47fb9af94c51ecc38e23847af4508c029c547a32bd9ecd19bc99a3cc462324fa2623cc461b2cb938917dc36e94545ef0e3924d16bc1124e2452f0cb852e1f0439f0e7a48299045970449551162cf0e0cb8f6a15acb961f1456752c81125cc455f554811251840b74409106448a11e02d8a55151c1ae151855d08ac87a08a455f3fb9045151e6263dca415143cf0e3cf87b68f788c9133d79e5a296d222d82ca1f491a9132c38e06ba54240f8ffa27d44c71a38e2a77a44b331f831a3bf985640191222fd914912bc99250c448f5268f96530445b10698790fccd9e6b140b72fa8b3102bcbc284d812a02b80b685643eb2ec82ce0d542f72eca30a0b3a32d09bdb760d39db1098c6f6957422b08aa7d25b042372c48bfd08ac8922219521077c17e2a5a0b60a19cad030cce633a8f6102ec84657b406307782360308e5a0188e129d8864a88c8f328f990023ab81f202e41df08d80c2396806214ca7c633990c5031cba288d40c30778236031822a14f80c108ac23607780c608a80c303080b39f38d8e02ca212162983d08ac06208d80c203181de08a854602c858a23c87d624c8f063e1948e17d8f8e376825a165422b14d85463758d8a1578e4e3ea855e8e0a54a15a825a165a615077c1de08a80c603086c508aca7280c8a7208d81de14c854203180626598e12154862208a8a2635e41df23c8261031c0c608d986207740c708d81de03180621ac826e0bd980a5ba8be23848a2e289a10667c42f708d81de193826e01890ae18f80c63ab426f07780c609b80623848a261aca6f208d864e614988e2b895b509bc1de0188e121ac823618f864e03180c26148dea3ab891e8658a0a8f9a47e27a422b39c898d077c23603080c609b81de4e6a03202c865a5f5a3828ee92a698541df07780c60fa41df018826e03181de9bc850e0308062623933629b8229077c236196806237580c2077a61635487ae37a426f08d806212c845a23c826e0de8e421f5426f0dc83f1098c0c201887d637f822a29b81dd031c0c608d80c2098986e01880c608d8d7e098864e34e8dc22f780c2384a1b609b80b242b89a62659a1e8b188f660c8bc63bd820e1df87b288e9a4a39f9a3109bc0620989e1a3768e12031823635f98520308dea623864e34e8dc22f7826e2478a2e28c897a2e78b822e3a0c691d837e5e380d26d88e7e6d5426f018826238480c608d8d7e61480c237a988e18f8d3a3708bde2668a2628787fa0bd8bf212087a20ec801609b954d0bdcd2616b85126fe82167334263018823635f8d3a11688f2123837a53487d5031c2f612b837a08d8546150806234e8d7e030845a36f94d209880c607744af0bd8236018848f34e83f33758f110bdc23615088f1031c22a2898b09030c06208d85ee0bd80c20a182760fc80c69bc86c22b4848e54e988d031cd7e34ea21237080c625e8a2e38443f30bd80c208d864e0a1827e7948e7e79740c301885ee0bda6f208d84aea1284c60fc85f656499a20308a650fcc4ae01885ee08d845a3758d8a394a7ce133802e00d83f215944c70bd806212ba84a17ba6f208d89d638c85f624c959226880c335f8d3a884a81e37080c23c38bde18644af01882f613184ca83d84ad132c2360188dd60dc87ad131c06217b82f69bc82361f5988e3848a2628484c62689e1a378866d131cdd63628e4a3828e0e29e42f722fa0320bd448f1238c921ae99a250884ca3068c4633483890bdc7d639186ba22f85ee08d80620dc855213199666238e0a0bd8ce625384ce502801603180c2144852a120992a64ba23a7bd44c739186ba22f85ee08da81e1318ead391ce4622fc23601885ee22f8ad33628dd61938e4e42496fa2b68e1122fc23617b88be0188dd69858d5223c8ad23b38f131eb87d53b3cd8a394a7ce9c74ad322f8ad298548bf362865a22f4d7b2b88e7282245ef39685ee0a1827e08d854235e45ef3968236150853201885ee1548eaf2638e7223945ef39686b608d854214c80623758d8a3948e4e17b88e63ab8ada3a895b916bc5ae6a54eaf3848061396ca72391e0324e64e430dc94d129cca7201847af362845a1eb4e331168dd6362a38a4aa8d09383cb762e6a4511ebce461eb4dff4e28f9a4f24d7b7948ea27954d771848cc932fcdd64314c7353a83ad30bd9168994ad33758e0d08dc06208d8a7378390023cc463b5d4907916bdb2216b9af1187dc127209a963329c79159c372931455b243891218e423708d8062154cde2149c37238242639f993863e593cd096c02a974424b9d5969108dc0620928d5232f824a018826242b83ea092806209890ae01f8d76154890208d80aa096812e2698c2d0faca7231c426380c82620fa8526159988d0facd760fa86b218743eb098988e6328e72156423708d866a659426335d88f235d806209282621ae861d098ce123548e0a3398a022b4a8fe))) (q (q (ReplayFast.packedGroup 6 0x15ad5960cb8f0e15a4b6b19086c52aec16237da1463124a97813a15258142f71dc82f5277e3f654a4657a6ba6d2195437b19186420de40bb02e93391e9e11e407a97627787a5290c38e92fa6351d1cc6e29047432a58aba419939d1c6da5e1d087461c69d3d2d8e5ee8454b4f48a80464b8493f546941a40b94850fdc3f624f46eb2f38fbe9ab997e1ba4ac74c280464f34aab0d284da034a815140df3681485026d14a7b3a39fdd295cdaa57949d73c08f35256d75e3cf4733243890a26a410704199990fdc7324c388b20fd493f4db931a22b935523bc60a55e48bf24fa21d21fcbde074486f3c28bde9e1486322b88b659a47bf1ef88b222d94fd1efd66655f479352f8f92530475f3d5a1da20e473322d83f51a4d57a01194611a3ca7a29f896241f44cf47c93350fdd33e22e93110f7cbba46a430f78189d5091c78a09187850bdc76e21b8b4d091c76ea6a41a31bb87b6650a50a2c48ef222f84c20808781047c0460fd8861040c02e5e640471c08baa04082d6011811e0e381722b38c79047c70204082d60118032316860a2b3a1a69638e3e55041030bd81a2869811e06883de21f804608487022ea8c5a32687be0e38062268a55623c88f60c7988e19d81720918f925dd8ace295a58e0c384ca31e81a645891729c882be840a11e3ff81025e2819a384943a3809c6e913879e5539c150f7c0461c08baa0f78032326860a659927a26843df047887e068c1a20bdc0325459262497811e0d280461c08baa9d59d8222791362b39e7259d41a3068811e326886227a928649f9d81068c3de06880461c08baa0bd963649e96a90bdc3de068838e01187020bd96162b3a3910f7c11e22788610bde56285a915e51941a30478032182803248d923a4dc92b25a9411f0118c9a00c821210c88f5011c046869811e3268de9047c04686987021a382d60688baa00c8c9a18282f6047998a6598f925b9831e22b94e60f587321d2875e0f7411f00c860a2eaa74e8fc8f925b9811e1f4956a99c91b22798aa62b0978a133a2aa5dd42f71c0868e06886929d38f92219803218283160e38c9a0b58baa316a3420bda9c28d7902240787ea3b4913e458988e1e9a3ee88a89725dd468f0688046107e1a69d543df1079e26772a55274c41a3011a1a63268dea61c80468b087021a381a23e4879286981a2047c31e3e48baa9d3966a22b9e7274a83de2b084025e7811e5dd479386996e5130e1a68fa9d2e89784c21a1a5b2782857e0dea2651a3c04686987bd182cf9256041a31bba5668fa8f0e650a6fa1e4a5c61828f3d011c0464a08861011c8621c08baa1a3804600c9542227937a49f96aa66288ee79c9635011c68e21887022ea8032011954250a937a06896aa23b9e728b0963523bd2862a98ac25c29b4a5bf41a34a19df221ea5c623d88f25bf99c6570828a0a58ac206848631a396291efcf921ef47c72b097751efc0325604693107832e98b916e0aca8e900cc032869869100cc68e00c81125bc473f33b8cfa3938a751a4c0321ef468f32689e90ffc4628d542473168ac647b917500cc03210288f5075ce627ff41d33c2895900cc2464a0803102ccace8f4403307581d200c8c9a37a80b23e48bba5b98ace8a8985502cc0323268dea07481d60b283fe2ee8246325833e8c08f0e06987c61a4996602ca54a3e4868e1cf97751a4e3020698c9a316a74a3bea7226238aaa05c86929fd40b337a988e21880b21fa80d20c09ab50ffc1d200c81d63268dea3e497222b394f9075c2469d541d39d382464a040330ffa1a623b82460ff80321048b626de9bbe3e08f863b18f1a07481d69a892ba3948dd63d04b6309193fa0ff48ef0918c9a23b4b33219806123bc112018967a21596f10ffc1129fc841209183fe2da928ea54a74e39584129d58f9261d96e61f49e450ffc3fe9d382469d58f925b990a65c843ff091841247188ee1af83fd2cbc1125cf48fb04497291efc1129fc42471ef8246044a1a69fc47bf0918c9a018867b044885a5bc44035b987de580424723e82462b38c5a3c1a1a64279b7a23c80461c08c4619d8baa9638a5645881a6407840219e8b7e1ef92863dd48fb0918c9a018885a86989964de4247326978e2ee824631688fa3e48dea95596022b3908632796e6458a21a407867a5c845f72f385f5080c53a08041530548c712b8c21642f4ad32eba0352a5c21259647431d0957124bcf0224b4a732e18bd9208cbbe20843232c783210e1cf5e0e14a6f3c2a351124d51e1244a671408b6126ec9ba68a405b1408059284cf5e95148fb1ae841223e49f70af82ce1e28ef21c04247091867e659424726589f6284a74e2ee8dea3e481722b38a568fb81a645ca46e3ff8ba2091945e8c14a5731681722b3a7f5284c996282c6c623c49f7018885a58a49eb2168061268cf925b9499710488f5073c9ca2b6a1f60738185264d74e04494c1253cdf2312493f3b48ef253d8701247ceee96148e375c9ff22c9a00d1ffc46a42d87fd) (ReplayFast.packedGroup 6 0x1bfc0261bf4b7300991ad2d6c0267c04b4f009922d2cac0263694b17009a2cd2a4c0262dc4a8f0098c0d223c0262234a77009a1d9072c026072433b009833927cc02638e49c3009a265262c02646f4913009a139243c026467490b009a13d23fc026342404f009804d237ce726d641df10a81de98c8e11077c1de477a5761ae88fe39586be10aa41a92e829261d9e76380975a57c80de6b841df95d86ba23f8e56237842a61c944a61da4ba3848b52077944123fc42a23f48df10a88de23fcae690648df95d86ba3959e2e23f91de237842a61c8fde384a41a0a494763899b864f980de52848ff95d86be51b48df4779ebe1c098724fa8bb295d86be51c86ba19d842a52980de3679e2e52b90163178ab2380898a44190e2446919227c8eb22708e1e40c8ae69628cb9233cce293048cb6ba9e7a13e9e9521ec5e67b79e8a13e9afd214c5de2149b4e1389b19214c5121399f3d1fbc6f69db475f1d785de6a7851271b475f6a49be613e9bf50e0cb6e2e283811cfc73e7c585aa7ee473f17785ba7a9435b0d692cd1cce0821799c991c8c0261d7435b0d685de1799c01172c7227bd85ca7f747231c885c2177a0011c8df161749eb51c6c5de1799bf51a6cc4e5f6a04d197e0e28c0a741156d9e668198a9118d51e331443b14ca825101c02688f8e0a33f8dd653443f37ab85da710435b7c385da72741e30d681e10f5c976299437b38096c90d5c542056435338097010c3d93a64f8c490bcce0255842df4ee82de2a98aae4eb42df4ee93aa2b3977904ec13a099d2960449221064c19231341fb1c69575076c45e115a61504ec13a33f845e115802200f8ce223d842a0638e0a313413b497845e118882e018885249f412b334a6a5031c02697c40b3306a669012c026117a5c9010c5da7a94037686a336a408481009c0265aea852009813a33e8cde2b981da1568a763818f06906a48609382664ae940d009c0c6481804200d802648982be24281120b382ca4a4a9b249640374748112475402701080c604e890a009804a33b8cde00d812a04981fa485920a1fb80d20d4900e45980b277e9eca0bf921a37083f102cd2de0b780b107ec03600980c604a81260108cfa3408d0633b8cde044923e03481f904ac042031813a32380262c5890e00d82f2033812a2f78dbe1cc8a8a2b792de0b78bba327916640383560c4831a2e98f0e483811249942f30108cfa3408d0633b8cde48981124ad81fb46d8042031813a24280260129dfa7b282fe4a29abe2b2929e2b59ac1010c0c6242802633e8042337818e0de82f2163873e0c39dfa2a48e062c2940e1b18dbe652961207e430f33780260f58482031804a0bf87020de82f21cf8a8a0c38cfa010858e063813a382940e15395da10191561068bd23cc96ee3b499ae47e91f64bb8b29101c3d63378cfa01082f21638026063940e5768482153837a1cf92562428b4e652a77a99f8406229a6fd101d21201192750f5ccfa33783d50bcccfa33782f20f5ce0a07e42f30098cde0bc41fb009804206381f90dec042869813a57e8586009818e33e8cde382940e07e8f061b1854e3cf8bd6a1442f39558481031c8fe031837a0bc8be604e8cfa33b8cde85889023858bd207e910a280a4e267c42f30de80c623f813a323954a0098d02012804200d92264b791ea49b804600c887a05c82f261f92ea6f3870a498831e22d9bca21987220f5437b4a6811248940c723280c6109a851031c0c610e41fb33e8042313a04e0de858d031c8fe04e8c8e552891233e890e0108cee33780362d680c607e961a2a1a0fa3288e4e2378f06101836667ca89e381865e280858e503465f012a48662140c723f8b5a33e8cde381813a23f865e2b78cee1a6837a3138a0223380263378f3267c848a1de80c5233c02600d854a04b469b23f8b5a5bb869a7169fee7f88a8e2339215197cb5a33e8cde1568a761978652381940d2d6c13a2428912a5e48ff009804206348cb340840ea13469b1a7869a475489f289a2b121ee1a604747c78fea3fe3bca98112ac67612a85691ecdf5a1399b81075c1d67fda00239aa005075c1d63a38e7680241d70759ff915ad61e3a18e9e82e44ab39e8eaa82d441f3a08e9a82e43d316e9cc90f1c3c66e285e673443c717785da6e4435b0d685de1769bdd0d6dbba1799dd90b4dba22c99c31098c2d20478faa31680320118c9a18281a22f287da8b1838e10788660988dea0f1901a407a16a45884aa9d3856a0f48b5a0d6456b0cb8c9a3ea8f0e06a81ae659a7225c7858912ac38e3168bba0c582ca8f0a3ee089a249098c2d20478c9a3ea8046068841e2198032182838e2f28f0e316856a9d38bba0c5a8620b2a24aa7098121ec80ce1fa901e069988e45886be952a3ee23f8a8a0a7826212a996622e87c515ad1da15a42d30b49462326922648887923c7a48695b9df254d889e525870252893e621e8c522b0918e51d42d3326922648887920cf88ca0b49282247a53d21ec87aa49996d)) (q (ReplayFast.packedGroup 6 0x19a960d113c2220ed8d5a57699da67d8c1e179844260842231718676001844e11082227a185d2613444f19d86790edc6e20ed80062e08b6e559844e26d46e30ed844219ec006156ce12307444300197d10edc1220018e110c1d84e69083b662c41230488306462947e11085e661643072c494b9048cb1204884421c08305110d18a51f85e66008b2661043072c48b2d003cb862db867a003412362d985a0ed9a51003cb6e2e089b636fa2b5001c4562c48b1e2e08b6e26a8aee2ba800e1b8808a99e9492830a55e35189b625797ca048804e0c18156000855a1c08442001455b51f85a615646e30038c322e08c122db8a4697a8bf201fa805003c9aa2ba8aee30c8b823048b6e0038c7e29186e226d90ae35d46e31158c362c48b862e2a8121b88d7615386d296d80621c08f7e00085b6600879288d82ce5e34d77168945131fc9aa2bb8a2601ba82a1538c7d32dda425f399d931fc256307400f26a8aee2e08b6e31f8cb62898c1e55989b6003800532dcc7e000876e5ed8c322e08c122db8a461688d5242b83fe26d4c7f2c780922c482fe26a8aee30c8b823048b6e0958a4631f93da0488dae26d45a316898361679821168c5b616899d926acb822db89aea0489a9170c54e3cf40072c4819a27685c20228256001a52a000843e354985e63a98de16798d255990ae10e98fa5ee8d7663045c362e8da632d98de00085c238398d132dccb66374da73698007095800663f4e0f0668a262c4843e2768c3a30d8c32304a84a055864617a863e88897ba63d98ea62e990a43698c1176ce167a785da3834e1713785b638348bf21688bd383c4de70b85aa6ff498f191907d0fcc98e0fc85b616a9c0d37fe0725b74da763f98ba17798dd2b3dd1273585aa73b4a5f3698ace2974da74e88ac24f24d9f29d8c49363df0672485da8194bff2ff932e4c54d7b1c698a6145852a6a4953a1799afd34ee04616f9c65349db1a6c385ba6c14d0b00199ad341c2160fd42df2a282de83f8741340de0279485aa775479b239a08d049c79a0494cfb1648cd633d803533be01e3124bf72e28b822c78bf52fae03e81585de7b543d3638941217783d1232cbea595885233788ca13e85ba7a24b0738d8b0616e85de7a84b077ed85aa7c340b32c180b1337daea16e9afd0f4c3d26384cc772785b67ed4cb716a98b931fcd529db48e72399c3a1799fb9239c5ba16d9ca51c6c71a32d4043239804216d8c7d32ec19a3848c9a3f78e023cb95f270684e27034c9f7f0a09616a9f19326dcae82585da7c64c8f2bf8c8d325da4261385da6514c8f4e58359320cc8a2c48c6a1614c7f16a9c051fed4c61fe9b7a12a8b86648473f1cf95bd31eda9e13e9c1531cc19a60d976e4bb4c5f71b9c7239a9c691c6c71a71b85da7b74be316e9c6d161cdf6a199b6a161487b4339c85178c75e59540430109c390f1c3c617841b306a81b254444bb58284ba54388ae59b475f1d7885221e49fb54ca43627e4aab55e96de8869691043c10e8ee40af31a80ad140c0ce140415f2f2815d1efc2122aa46931a4855d1e3c78e1ef4aa33b28be1079c45e07945472a88545143d9c61434a732e48a71208ca9e20843ff0ff956d20fcc1a20f4c2f1a88a95243c21a2434c1f0008c1e16785ba67d4c1f67685a66904c0f044886659f48fb23e94a12ffc2122ff949d300daaa16e9aa52ffd32e60e4bf7032804d2fbc73a1c983020aca6812fad6822fa9e961779f892fac5aa16e9edd2f8c82a37c45b39ae800269085b264a4a8337d84aaa1d410383f81021f94a5b2a08a7e2dda5a5287c162976a885097c55609786cd27ad7ae5ec8c49079cd72079410b044810a5ce484b287a34d1bddf2e3a59f2919ec07e1bd848915ac67a21244ab37b858d075c1d612a8e9215a484b2129499265c85a5c6484b21294950bdc36629b42472f28ef209187861e28dbe0bd43ef2ea8f35074e0f22f58c8a2b79a862f4a526842895630481f60fba4aa8e29342074a4c636f907e1b3940d238cc823bf831a8a6a2b91d4e77e1d44883086818e29d815620e478309da2210ecc3b2277468f1bb8781175c68e175a0011a3c59e1749fb918dc7020f0c3c218d85ce1749c9672c8b266ec463723885e6631450314084fa14a9f55175c5ba7db43c36278a5a1759d9e81e8b2682641e737b88fd068c1e627a899607788ba2f88e260f08bee31891ce1c096de0688b325a443c361c81de515a63640f908a19f85ea0f088665a4888229085b6179863606981b65e58ada272a6da1a3a38a8779fad220c2be0b38be90f0e63640d901e0e39ad20f0a8621c088823bc96912fae97e1c049eb07789ea2f8c1de1e44997077899655e49eb27a9719079c1de5ea402700981e5073c0260734bdb0098c2d1eec0261ee45f300985f12f3c0265344bbb0098c1d0b9c0260b94a730098a71061c0260614bab009a29d2e9c0263de4b9f0099245198c026198433300983312e5c02677740ff00980fd2e3c026a5547530098751) (ReplayFast.packedGroup 6 0x363844217985de6ff44435419ee910fe192253443b6538f7264c442b13f852a6b9441f35a8da225d917e46190ee3f49d8a05e849d0ffe08e332a0790d4c3520de889a0bc420b11582090ede5d606643837479d0a16e9ce507ec1fa697430b3bb83310c1d6523a9841d088c8de6d8420b3568331008c02222341db0c6831654b403f4109aca3999acd008cbd6115845e00fa0f266a8c4e581802209fa63900fc45e1158bd600f81da581889e66a4193035876500fcbd60828265008c45e115802200f99aa064420b04e8cfe117845600f8cf23388f068d284061a28bda31386be91d41af4c994da06b95e107dc55e5cf949a5cc88fa50b82ce2d7404f02a804d071c1223d98619048c12204192f9048cdce048841a23d412337381222f593064d69316071a3fa9008ef22a2936a5b38f3283289161f1892a366903a5fa93a243893be2efa1c9071d3062f593c62c38bb207197ea83c93be4e88952082936a3c388be1f68f3e4de88f23e7a3e9071d3064f182ce31891e29358a4222e88b622a93524da84c24de41233d98dea07d81221c581064c5841a07141f70488dce92e841a4c5412304881f692e8dcd07dc1220418f6637a8716071e1664f183020669306935a30d048c3ce04184322f581224c197ea2198f2e384819a07141230f3810610c93064ef886604893a283c8e12066a4d6071cf164ec412338893060e383162a781224cda5564d488ba8ea41231fa8821041c1065d08dcd041c1064f284269758e12066a4d680693b1041c0464c1402710a8061000cb1204187020098002152800709d86d1000c0265598002a3397b61c4400300981c609f9566022a5fa07d800616ea1520004007009a5fa55981220418b12001a18269a9a2269f97fa62c89760d3943507dc1062c480068609a2e5f7976e68e897650d41c700981222c480068608c322e08c122db81f628d8cae08881c69c2863a63c422300997b610e41f70e080262c48b1e0a1a4e6071c026022812204183822c4944e8548d09009c02601b407f19186c9009cb12001a18204181222db8c120718c32291978208880262bf829632c402730d81c62c4800686081060488d46153a17e3e18a0230c8c122919782088845630e8b1e2e08b8a2b98a861b3864207d802620e887601f809208aa8ce4bd97e5071cb12001a182041812230c8c1229197820888c222e08b862e28b6e2c28afa0718a86110806d088cd4e610984e2789845041c106048cb862db85c20018b862dba23e1a241072c48b1e04182220418b12001a1820c287720488b12001a182041830a1dc918a0c1845602285ba0008fa205583b657683fd0edc1563e8808a1158cd688587822fd430b0c181062c480068608c362c68b1e2e18b8a547870a0c2808a5248752957918a33585ba96780010c2cb12001a182048a79204143070418b12001a1820c1a79251f43072c48b1e088c0921db8309041c43e6839a222c480068609a6a30c8c120ed8a462e18b8a69082220008fa21f099761e581060c1a51a52241073e8997614d9a221e584522c480068609a6a24197b60418d2e3ad844e2009826428a1d641a8cce1298dc6885989514dcb1a35b8d6a6a09a7e35181e5129d9760298b862db84a213687ed113c7969b08b666a0989635b862e02984a6418a1a26098806696443f0ed843e3e88222000444315397a510fcb862e287c230c8c122c4800686083b6291843e110844e1e585361799a2e27b96c914dcb12001a18261096ca24696c5113d82e1799a11110da0a179982910fd96a17998150ffc6962fd43b70ed95662e18b6e0ff97b63ce443b2e18b6e5598f390ffc43a00095662c48006860843ea33844269a9a2262c9a0e69f97fa25d834e0ff880e509444316e83fd10fda561e197c910ec08a1158fa205592322d98cd65768bf50ffd5662c480068608b862e29a124629a2e6829a3a3569a5610ea8ce5f7976e1f0996a25d879650743b730e8c3620d42231719a4216f9835041d85a1799a89001c06e0018d5e2c6a1960ff854e0ed81e632d810608899f5041c5d204143ff2e08b122db800626ea1960ed8dae4f643b72c48002307843e1684107001a19619d809a2c49a2a35784562c68b1e2db8c1e0ed984e286815601381060798e6d088c0068658dfa0268b1268a8d5e1158b1a2c78b6e30783b66088a1a05599ea01381060798e6a67f400f35183fd001cb862db800e001877a0888f390edc3b64f799d90edc5ce17999f5088c00e001877a0248b86351a22612040070018b822db83b626d8222110956615642231138222001853660885a217980027a199f514dcb6e2e083b626b844e2e2a1260018e1214da4d630e8c3630c8c1260b980261397c627a45c716e85b66134537384829663f85e6601444f2e283b68498b6e2e089ae08880066768c720a598dd0edc00e0ed8772088844e42b99ce6768d5a001845630e8b822e18b8a9f2a81214d995e1f099d293199fe36593da2428002168880e185a406)))) (q (q (q (ReplayFast.packedGroup 6 0x62c11203380d25758dbe577a946062a6a903fcbd2074842d02bc992044802e5cf81a60848bd6099822a02b840e8b78c0a9a6a8569378c6e01e94f203f81ee04b40af044822a5ca802e5cf821202b972e18881762468e1214a819a72540af02b859508ac1120848bd683c825a5cb8c162af90b216585ce56b856658fa85a83e8ade255a526575a4aa194855a71541a7044967e08a972a83c972e05d8abe0b58c62084802e2f5974e08f840e0c9a856074a1220698566575889615691323ff823a033a4dd08fc25a30581125d3a0f25cb81762af8212165838e17383be1599026a16a0fa3fe95d6069855a08f425b044974e83c972e2afa2de6a18596173856508ac2d6044822a5cb8c6e8b7859602b974d08acaca05d8c664af953224687ad088c1762ec8b61064c1721a7968d05ac1760ba8e9a27e40970fc8e72010402f31a8bd600ba2828fea166025a40e23182960a0a1c223a40972f58c6a00ba2868a080968fe816a5faa96905ac112859802e05a859610384ae4e28c6a2f5a2828a182be8fe818b2458a8a2f58566062866e23e418b0448bbe03589522608f364448f0e3f096be0c6a2b905acc6a2f5a28685981120f3842e5008b4a59f82e224b870a277872500be3fa2a28c6a0448ef259f802e8b7a8b24e2899215780ae5cb84fe56b856658f9a8616285c65af40af0e38bd6044a0f25fa972a159876a0e7831e58f858a5af402f2648ef230381123bc967e12b82ca31a80ae159802e83ca40e3c8972e4e2817627183ba409911e6e9402f02b856638881123bc967e12b82ca00b96f28fe8a8a8598bd65ca8bbe25484b25af816a231938a10b80d68c081a6261416b15981122bf8f225cb841689c855e96b912502bc11212b8ef28fe8c6a2f59a862b997ea5ca816a4e2402f0448ef259f8c6a2f58802176938a215802e6a197ea5ca80ae12b816b210884e0359a9605d972d02bcbd65fa8c6a6a188023bc967e3b8a1668b785f602b816a3c388da0df416b200967e08a870680886da5af40af31a832e0d9822a1c18c06909a03a02686f900bc1123bc967e2158802176813a3b88eea8fe8c6a8598b122f58c8a02ba2de05a82220628a8e23f86ea21ba5f62bf832e0d982ee00b418b20081123bc967e21580ae31aa2de05a82223c9a3fa8598b122f58c8a339818a124819214b836608a9d8e2eda021088e38208aa0623a2a065064cef204e8c6a322898a2c48bd63c993fe29883220f68a69062c16a31a80ae8b781123bc967e21588023b88eea8fe8b122f58c8a0648f2606293fe2988dc20c8896a1c384b608aa06a399a065062c8020448ef259f885631aa2de0648ee28fea1660cb836608a870630181fa763a06a26681962808e82713416b31a80ae8b781123bc967e2158802176938a3b8a3fa8598b12322825a05a8dd637784620628afe064899a0fe93fd064e38208aa06a39ca061062cde23bc8bd6227818a05c9bf26fe871e719416b3bc813a3b88eea8fe8c6a8598b122f58c8a38188fe28582f655540af0448ef259f885620085da3b88eea8fea1662c48c8a10b816a09680ae375a4c63928d86360884a0f9a15902bcee2200825a12b938a3bc813a3baa3fa8598b122f58c8a0648baa38188fe83c884a5ca80ae0f980d697d8221064cee2200825a3bc8c6a8598b123228dde3ed846237883e6064883239ca02e7e8881281a419312b938a8fe8b123228f264ff80ae0649729096cdda3d8416b04484ae3bc967e2158802176938a0e48ee205a8f62379825a83c8f220cd97065d88dbe575425b05a8ee22008f623798c460448ef259f84ae176a16610b88564e2813a31a8bd65ca80d60e6825a84da49217c439b21c9b5d05ac11212b8ef259f885620085da4e2813a3b88eea8fe839a05a972a2bf80d62738baa23f80ae6d78e663a29b6235c9b5905acef231a8bd6322a0f21b5816a2778c4d0e6c802176a16610b81123bc967e215813a3b88eea8fe8c6a2c48c8a312839a0f9870e17b887e23f93fe19e8ea63a28e727f898da263a09519ed7628098dee7ea45ef20085da3bca3fa2bf85ee19ae20a5d545ef0448802176938a5ca84ae035a3fa2bf8ef259f82ca2158c6a291881a24e85ee7679aba3a281361559d9917bcef22008c2e176cee23bca3fa31aa1662c48bd6322a8b290388c62b982960a088ea870a6ae555a85e25f940e37c97e112fcbbe035881e12f45cf05d8e223e28e9a78445c717ba0ca0c7872d168e0f28e38ad68fea511137c5da137455b1a986aa4e245372e88b7a888a4760df452b2a681123f744ff319817620587ce0af911621740bb02e80de4e980d250f42b732782b616e85de7ab44eb56384c333785de16a9b29037c0ba21180de4be44a73c39241127cd4622242db7429cda30082da7404467119849e7e285e6709449f16d8be1119cd3a7e14453177845218f87b214684ea6c6445317785aa119873e1469b29113c64231342b758c8c9d00bc73a07ea7ea9d08bc600b82b6a374443) (ReplayFast.packedGroup 6 0xd781325358a4607f8e2e37d83c63b0a0be1ac863e12985e236681ae50181da4cd80d6064946d076c31607684be56841b30ad86a231a82ae313a3fa08d8b120088c8a3018a060498aa210890e9049c2b62f096b231a86a20ab92ae83c8c4e00881de0aa844208d8b12109841a32281fa0c5941606c9dee3c286c60498f3e18f850e36685e253794ca1b7959d06cc02207782b631a8bc21a882aa106803e0c298a63e78dc21ed86b206c42af0ad842600881de53a866a06642ab2a5a43e813423700f82b600881de109a68253a9ee20aa82ae04c8bc231aa6861a88b1204e8c8a08d8c4e0b78e2e0e18a6e2c542b70ad831b0c6803e11fa7a63ae8bd617088f10c6c03e11f83034d988f10bbcc6e03c42b710983021c0841a00f802207788f20ad8bee0bb821a066a0f232a831652094160b383220c6a1de36484ea39580d6034831d0c6e0f231b802207789429e583260c6a90a91043277539d6a16a9da10c8e0f2437a1c6250a7960c69d4e76885de76e431b3999daa6b29cba3dc80d628e42ef0bba1de3828de20fc84de3dc96950bbc316520941605c82ce6ec9b9e1779bad0adc8f20ad8022077819a83c8c6e53a841a00f813a32292c23bda7ea8ec8baa33a8ebe2f5a4423d1868a83183ae1ac83aa20b42b73b488f210983021c0841a00f802207782b683c8e121108c4e1c6886e0c2898e6298dbe1b1863e9fa8cba07e8f7224f83150adc8f200881de0ad8e123138c8e2f5803e0088c8a4b08ef69faa3b2256a21633a8ebe38b820a26386b229f8ca20ea42b731b88f21098302106803e00881de3228bd6455895a3e782b636a86b20bb81fa1ed81b20c684de20b84b90c6cede0d881669ec41b3582820611083c606c83f50bbc03e9fa42b700f8bd6256820a3bd41db4c7817251a403f12783723368cd6334802207782b63508d3e5b3870223d841a10983020bb816e53a819a31ba0f28e38caa392a21e36da4421c28a8a1ca948250582ce0c581da00f4317071935d076c1da318956a0b384ca29094de1f796710bbc2b634f88f6109a04e2fb8442313841a00881de8878db636c86c604d863e178959a53288b656a42b7335802207783160668cd20c685a239282ee109a0f232a94ea8828d560ad873e172a59e1ac863e0ba9afa9d081fa56942b73a98e723a2970659482b682a9dba7c69b869678976114875a0c7c6b2567431733483150c6ccd2358831600881de023819a8548a1a2c18ea21cf42ef33482ee0c5d8a60c2cc4e813802226382f739c8e8a32642ef00881de92e81990bacbd61f6413f04f8cc617985ba70d42e31408475082ccda33a8dc1062ce8a399818906dc1a265941070418ac503cc9ce49c40c71f580b30318f9a02c820a80c9b7e3d3802202c92da0b882ee86980c63e696f23118c363068e1e3c18c920e582ea03c8bca2e389f224ca7c2a4388a22a981b60c4a6020f842ef34f8a910bac0b2031a7da00892da3e69b7e0ba8b965ca42eb0b880c602c80224b68f062b099f23148ed28698f9a5bc942e463a7be58f830a59f42e33cc80b200892da0b89b7e80c82ee0ba420b554803252640b386980c604782e26df8f4e30d8c1a80c8de60088f0632482ea11582ee3cc91a20828d5a16189f202c949652a8e0263640c70b89b7e80c82f60ba84560bb8f321159b7e3d38c36306a03237980223c1a1a632491a20828d5a16189f202c8f4a636971902cc45630f8c1a49c8482031945e9718c5602c42f70088891099c27e0a085d60998ea25bd42ef3d38de62ca8a8e5e942eb00880626dfa032379a1a60ba8c4e581928215a909e23d827e7a494ea198a4e662184321e2907636289c10bad2329b0a04d0b8c37210142df8648ced096c5d216e9d5d08fc25a08f42d71679b290b2dd661679d71099c26617585d216e8e8e7da42670998e9e29e42678208e927f6423f7e9823e803425b7e985d21679fc508fc5ba7de423b96592523bca20908ae52a0ce42232a28a3e0b741f76ca9c3e7ee9fb27c880ff34680fd07bdafa1458429074dc9e7268e6272841a70009059062dcaa16f9fbd05dc6120f5416b028905e6f040ff25d841d02dcbe6295402f00b87d502be236a04878900bc1122f5802e5cf80ae4e288c65cb80b61e88af6a2d84ae1658c860e3831605aa63605d900a03f83e905dc1121e98f6e5d3416b40d901e05fa97503fc0ce05f838e2ec82cea5d9196408891644f897a5fb8b9a8e640b70448bd602b938a231972e00b973e5ca8bae24680b695c986a12b85960b3838e05f919502dc11200b973e2f580ae4e288c65cb8c62264891a2ac856689c8952388912a47090e23a28ad102bc11200b973e2c38bd602b84ae0b38bb226480fe5ca8aca05a972e5fa81f615984c62548e2258f88e25af8f0e3be8f365758ed202d91c903fc11200b973e02b84ae0b3821283c972e2af80fe05d8ed214a822105dc56627182ce318811206281760fa831a88796bd05dc1762af900a404911a3fe89fe3a6a6dd)) (q (ReplayFast.packedGroup 6 0x9a9d0e6919a4203383567d380267be8116721814208484e6015a096024c05a0a74057009811631390960088061009da4269180560098d46080816a7d340270099d9e02480ce82380e605a9f4e14c8481039c26a74381226d782ba0459c860338d5e81e8976a1f8fca43ba9ba0a7405703b811672181226d7805609a9d0e027802676780920ae8142033821217a86b606f84828658fe6351a07a3f3a08e25d80e503bc0ce09a9d0e29380ee8258a520a740ef0099d9e03380ee04a816a7d385320a3a93a3cc416b0459c860489b5e015826a743809e0099d9e02482ba033821212097b6122854e82687161dba046823a02a03f8d6a34587963ada07a128816a418896e4538eda86040ef0489b5e0099d9e024811672180ce09a9d0e08486b6191864e86584827e79f4e81e8d4605da08d016c0a618ba41d009c0ce01685320a380260a491a67a64027033805a14c80ee79680261b040ef6d780ce01685320a3a08e0af82ba0459c8608486ba86582ea81ea046821834e0a580ee0dd817e4f5405b033829e7d381226d780ce09a81162a2829a00982ea74382121b0854e82382c601642eb2a282ba0459c86033826a74386b6865a07a28f89e625c95ca0448ae1048c12203342bb03382ba0b7c1226d742bb0d0a08e136828e5b69f4d0a3cd4611580ce6909a4605686ba0a3429f2fea085045d08e033c0ce82580e33a09fe1033da4269180ce7d380e2045820214e865aa0a940d0a3c33200b411703880ce7d39fe209aa08e79681160ba829e503a14e2b98061045cd8a09c8d12196940d038c0ce7d39606386a04d033de5a09a9d0e7f885fa02982ba0a39b5e13c80ce3f1917a125a0661e7a045033c0ce0ae82828138d46721828e6d780567f884f209a9d0e0298212038a0460d39d9e9e68116234a065045c71613c826a74385fa029876e80a8796125906a42e87f1033de5a82380ce6d79fe20a382dd033dfe209a9d0e34a906e3fa8fd213d85fa02982120339e5a0ba9c860a7a04e050a87e0f5958a06e896e81e834a0f3a1c22bc81150bac2820b7ceaa821426b09a90d60aed15a7f8426b09a9e5908bc51e81141df8fe806105ec96e25d894681e41230a29e59045c436037c06200881de04581224c280de0668879037c06200881de045812283ca5d64e9817a95581360379b5d05ec0624d59156395859a4f04117018803e1c58022077869e7f88116066a0f29758caa6d7810a13686b205ea08e15385427be9f4e017915639586828259d0e39f86068218d36348a07905ed7063a88e562b5a085045c69e7f89c8605e81164429b5d045c17201880221a79fe207782320859e5a8219d0e109841a045a0668258f723fca0f24c8417b721817a05c8062008869e7f8803e0778c4e0ae9b5e08c8216796a086743841a2d9864208b8206819a0468fa9f4e2b58db90aecc4e018869e7f882ba1ac8646825970639f976282189a679684268ed42bb018802207786c6155a08e2f58a560c242b72ab84c908ad92a68b988269295c665a41ef3778de2376830e7fa86323ed41e77808d02167854e787411f0478995042c19a03383b683c810a07b847a595821a54e81e60ba954d042c3b604241ef0ed81ee042c19a83c810907bc19a07b820b2f5889d07bcbd653a821a008a0f202e80ce8ac8a1a83c802200f8c8a11e823a939878a1df8eee0828f3e12981ee2e88b865b8420b85f8dc23398d7e23288520558aa2164843a2098f45079c0ce042953a8b2965506ccc9617785e6603416721994bd042c4ce5014037059810a8ad878635180363e7820a199877500dc10a8ad8d462f78ff62758035059c10a8ad8d46120801a5038cfa3c3a202351810a120801a5038762164410b351845636f854e50382b686083c20798b1a33d8592006848a1e18eca18d810a2f581b1042c54e5038592059a192a008c4a31d89da04294b9079c54e5038d460798dbe0ad8daa1158bce08a42b73518bca057824615c422b86083c21c0802d072c1ca08a41ef07b9afa0ad98926bb42b714696b5013c076053804d0abcf0e292402f00b848d08de08a1779f11071ca1a023998506ccd460fb419307193d1049cd4a871403f00881de00fa4ba049819a04cce12078412700fa1660c6403f0ad86a2109841a00f8022077a3fa0ab8126384a1de871a0f22508a160fca6169658e720d7813201081fe54f867261d41270ad8c6a1a882ae8fe8bc21098c4e06c8192007812630f8a0686482fa2d1412706c81920ad86a231a82ae31382362c480223228a462cf81262a882ba31241db00e8df6161a1460e98c4906cc2b61a880220778c6a2f082aa00f82ae1c68c4e110a3fa08d8b12109813a32281b21ac9dee37d85860c2898e24498a6312854220987b60768f72326932a9a741db5a596e61f4945906cc71a3138442008842607786c6191863e32e8e723dc98a613b85e258041930ad86a231a82ae31380220778bc20aa86768fe8a8a08d8426106a0f24ab81b20afa1ee) (ReplayFast.packedGroup 6 0x24c78e5b7408301182b65e5407b013a1a601c87721db8f328c5824602b807a01c876e01386ee3518482005954e623978e1c0879201182ce5b787de6ea9d5a05c8dfe8b08de901fc70262386c65e3879210480465b7957a218a7f901ec0721dc8301019c2620194073018804e86987922198249019c1665a44007019800675885a675b406b01a82d66cd406b16e85d26c7406709682c9017c05e54088aa59a405f22988a256040374d98f32003848600d404b01285ba1679fcd016c7e2104833e2434057a0b86ba095404f018804e0479495013c06221680b21e4404b7d885d27e2402773d85ba7374007018800600980de0088619001c0061a79fe1001c0de0014013194a93d001c012001a09600986d20129b5e152807e313404b0049c86001a096009821684c9d0d004c0261b48012153804d004c0260129b5e1b480127d3a04613e80a2001a0964379f9e1129a426919efa158805e35ca1328199d0e1e7814a08986e6821906241b8196413a07a78c890634da09a3eea8be34f82a21c5874e2d090ea04e9d9e99f89129b2404f066804a6d780127d38006825802627686ca84c85ea74383fe0898a1a821404b0049f4e00986d2155a06681188d61e782ae5af40130378006825864e015400703980e200180260049b5e15280e9004c0060128fa27d3802603786d2153a08e013a07a071809a3579c86004817a01686c9004c0060128026013a07a0719c860378fa27d3801227680561909d0e08585ae3ec405b17a86422998216743404f001804a00980de1b4854e8238fa27d3804e2768cca17a86c9013c006012802603786d2153a08e3e89f4e004a6ea03f9c85012c0120019f9e012854a15385328119b5e8239f4e45a80a2185a7d641b90723f490d2013805a81e8d1a25d8da1016c012001809a357a3f605e8ed6767877a84ba099013c0067e7804a1529b5e14c9f4e18580129f5906221a854e37489da0ffa3f62869c8605185761c59f9e18580129f5906a42ea046001a066636879e1db9d9e0d387f5004c04e7f880060169b5e8118522004405b08b9fe1013c4da012c02603a4013a04a08d001defa001801201384da0129b5e02a80668138c4e03786420164067136827a1bca08d012c51a14284e6012404f038804e037805700986c9013defa0139b5e0178012001802617a864a1909f4e313a7d60539062413a942015404f037800602a8012013a08e155827a113825d013ce1e5c140130019efa81180121418516138804b7f8a08e88c9f4d004c0060049b5e811804e02a9efa009804a767806a019a0ce01ca8ca11aa09a34da07a267a736020812e2ce8b3615582a901cc0126d7800643080727d340670049b5e38780ce7a6404b81180126d78026024a08e027904a02980126d7807a001804e02a90c20129f4e0a882b280a879603b9fe21269062019a1a233040ef0378642097409f024a08e0049b5e001a0467be917a03390c20279f4d033c026029d606037a809024ce7682140677be846a01987ca721404f02a9efa1c58b421d3813a767807a0ac804a0138c4d01cdefa0299049004c0127f8a086001a0ce024864201c9c8608c80cd03ac0de1b440cf88c9f4e009a066037862a443407382180127f8a0ce0249a4600186426908b6638780260588df625283a22aea2327d380a27be84e60178a2a81e8972811807203a8fc6029d17a027e1ae81940937be800688c9f4e139805e7e78c4e0538092185a7d641b8fd20289199015e07a8118d3611a874e015400700180e1024e04601cc0260d3805791d9d9d004ce86821400738780566d780de004800601c85567a640730159b5e0049d0e7be8026037819a3488006276a07a136853e811807234d9f4e5b5860641887161d38b4243b9d9e2ad8b2224940570049d0e7be802601780de1b494ea06684da27680920158d22823a07a3478d6625da0a6762405713685427d396d6418904e43b8196015a07a7678d36249808611a8b2224840937438e1e009a0869b6822629493820449301015c4da15081968119f4e81e874e56140137439efa721a04e313801201580926d780de0858026027a7e27d3862e443409f0278216050802617a863e7d384e65b5906e3f48fea56281ba0d283ce10b9e59024e04e01580de612405b00986cd015ce7282340133879e9a0159b5e0099d0e721a08608791e6294845e01981421118e1e15590ca7d380a618b81be3f98fe243c80123f6805a81e8a3e27993aa249818204082c201e9d9d016c1de9cd4057743a0862949c8608781423878e7682380567439c86821821e009a07a28f8756279a0fe4ea40578218d420249d0e6909a460169f4e150863e0564027009a08e0339e5a0a58ea282140270099efa0489b5e0158093144a045015c09201580ce09a811600981226d78d4281e8d0e7219efa0199d0e0a78972279a75aa1f40e739fa085024c0ce0b7826a74381160098c4e033863e7d386468259efa721814208484e6024405703382de))) (q (q (ReplayFast.packedGroup 6 0x1c68062623978e1d787ea04d824a21b8bde0288db21bf401f01388f6000a1a6005a68a00d8b6a0168836007843291b865e8c5401f066805a1b1804e00588f69a28a121498002869803615ea47618f864603e878a2f6886e018988e04d885237a978e00780d23d19b0239f87bd016c6c6013801623da68a000a1a600d857a91d882a07e877e09240371b18a1299f883a30d8c2a1498c4e6238dea5e380d213a82a66028136043867221b9765005c04e869800294280360058c4e01884de0dca1de382a1b61e480120fc8f5e0908f7204680465ea401700d804e23c86c69428be65cda1a6000821a066805e016a52a0a9814e19281fe02196b293d801607c88c9017c19a1b18be619386ae0178e4a9cf868a2ea85360dc8736232988d017cdd63d788826238076232405b00d804e23c86c6086a50a19c9dfe1348012018403701388f21b18be68698b6a15e864600d819a854a22291d96b20dfa4f60c4a4ee01397360418792020869100dc8f21b1863e191804e15fa1a623da50a2f9800215497f60bd806262981b262387921d788660db836a09280ae97d89c1007c13610e80ba5f0401b1179e92313401751b804657f40130138b72019400b31393b61d785fe110400323d88f2006801211e800201e8e2e865805a013a5b68bb8a46869910a3e884561b18b6a44b988e37a857e2c08222649800a0b880da0348d461bf800e5e3886e5ed8ef23ca840a0df87920c48082556400300488f211e805a442801a3e8820e23da196008963a109841a96d8702005803646897b61ed805e96d8fa200097da1648cd633d848200782ee93583ae10f8ca2317809a0299bb231ea781029cfde2d482f2635837a0d4a7f9026da9e6a88e6a11d40172f588f6106842600688f23e88012016820e00084568fa809a15f80a235186fe120a5f600587a9028cf323cf8f0a270409b0048a09017cd5aa31401b004847a026805e0048d52120801e006a23e4318e1223d8c8a1068bd631ba0f289b868a3cc8b863ed9a260eb405f004847a017809b013807a20b405f23d801211e940e02c805a44286c60838002119a19658e84261068bd61c0805e3b48d5a5eda7926898482005801e064809a31b80f228f8aea2f6850e0d18a6d026e4d60269a9e6ec98da0d39429026cfde2d4902e0bc405f004a19658e87022f588f6109847a503a6fe016910a083800211984568b18f328c58f3600d8d460038a6e2eaa67e120876e37080f20058dca0178d26935879e0de9a9d017c05e026834e7699bb61799dbd026d2ee2d49cb1017c05e0d38b264bb8b52725405f5c3a4d60b485ba6ec405b00f8071015c06211c8d5a092874a08f40139558012015805a01e807211c882e23d84560178c462448a1e02d843291b8b7e295405f0178012015805a01e809e01c88f2083854a153800220ba5b623d98e68bb8b4e11b847211583aa99888361608dee10c8a76026832a02f894a4548b0a68a95cd027e2ee20b8f561fe405f0048056016807201ea2ee23d88f220ba5b66398a46083854a153800211c84564d98ee631597b629586029a28bb9016c012027805e0168199027c08a11588823d790c5017d56623c405b095809e23c805a53a808a94a8456004a67e220882e015854a23d843201787e693b8a1a2dda4f60ec876e0f2405f3d580b65a8405b004808a11588823d7882e3b281ca016805d027c2560228012115882e2208f5639583064d987725244057004845600f846e2d38056095888220b8f5e3d6805f26f8ba5015c03e23c854a15388f6106846e015820664080a2384809e01781622a0409f00f88f6109841a0158c2611b847208188f2153854a64080a2251963a0bf8e1214c84da8b9978602780a639985e672a40a76e09ca681692f276d409f3a28e726e1a0aa72b80fe7d7405700f88f20048b4e015a5b6029405700f88f2152854e00088f610684260048b4e11b84720088c8a11580563298ca202780a720b89be4d9409f37d81da026a60e41f84aa37b8d8200a83aa0d1a835026c09a2a189622598912367409b0268e8a3998bfe748409b0268e7272b9d268288d066e1409b2ff9d1d015c022017905237d8a5a1d18055017c13e3a58ea21e640578fe9a2a26c8022395939693581d1004c4da0138c8a00f88f623c847211ba556000854e152853201580122d9a6c26648c821618c6e328a4d668a8a5a07489b24e54013015804e00888f610688f2017820664080a2384809e02688e60048ea204f40a331b97ea2b589ca2f081e9027c022037809a3a58e8a0048731017c0560138022017a6fe0268e5664092ae251809e037860e5e88e020b6934a085861d027c8e63a281f616d880a7059b926a79c961898976588409b06280de1e68e7272b85b67f0405f013802223d841a3848cbe250809a2ff805e61d94964de81726e5409b2ff9d1a39c9d15015c8f2000804e23d841a32280561f881520668c6e069804e31b8022322838a03096a22508bfe61d83823a29d25) (ReplayFast.packedGroup 5 0x18f86b219188f61108cba0bd8e6639f8f7262980de0d684ee1d79601006c03e1c58c8a00580029758c6e83c801a055801e718a82e37d858e851894233988f21b184da23d841a91d821a1a0818e1df991e135808e2098c4a08a8bfe62585de619401f23c815600f87160058002437863e1ac864204281360638052023839a4b285de2149b6e6c69b865619ab1006c02283ca5d6005800281392ae19d801a18f86b2190845a04d83c617881ae501933658095f615194e1006d2ae000a4ba10682062ff83c5005c0023848016004803e975801a0078de2049a1c6163878a24da705007ce1200880020078dd625098760fc401f88f9e1a3938095006c002005801238488f288f802283c86b289b855201080963a88dd63928ad656e4017004820a38440130068e12000804e0058372877a1c688f88ce24480120258a2e28c8f3201b8036149801e53a821a08e92c203e8b7283184d68888561004c01a005804e2338372871a1de007a1a60008dbe018805a0fc99661e4801238980325ea405b005806200d801a38485260138372871800228c8a2636f8a5e07ba68a07940370068e12005804e2338372871a1de007a1a6000973600d8dbe018805a289821a685a6da6598bfe0048acd016c04e5cda1a600083f26598013013a1a6004879238995825b997aa03d977500de23e2338372244a1c68778e12000806e67c8b920258a329b2a0c68888601007e556005401b23c8016013a1a600086b2018801a117801e0f38b9e65987925e3886600c824a5ea8aaa27d8e2622c844205590de91d9dad007c0161ac801e0068036018845e0048a8a19d804e8698dea65987922198172092805a0558a2208682e60118692024838e3eb405b013a1a600081e210c84420468046024401b013a1a6005800237a801e00d8c4e2838a221ac80620068792219824a03e891e0168c462448a7202d886e4268caa5e3804613080d65dc405b00085b2313804e8318c4a06383a2643805900dc01600080360178ea22978dbe1cf405f013a1a61ac90523a88a5e3a58e7e36fa0b900dc01613680020d68b0643781562fa88c2888a15291d80520239f0a00da73a7c3826e1ff40373998235007c0161ac800200d8ce6295886ea2a801e1d0a59e2c140370668035016c0020f48dea65981aa23b4037005804e8698002313898e00d8dbe0bd98a500dc7422c28359007cbdea2a87420d6401723c8016013a1a600086c694288f69a28a1200d863e0078526)) (q (ReplayFast.packedGroup 4 0x9bc401b005804e002808a11587220678f5620e8c3a000a67e1ee8016013800283d812a971a825002c016013800223c86be1ae800a3d5a48683d8faa6f1a50a2de8ba22e68f1a006888609d8286094883a0328c420e98a769c28186023909226b863a2c1401b00086ba005804e0068c4e20ea67e3848dd64248c422b68b55006c0021ae97da85289d20a58ada04c400b000801623c86ba013800a104a65e09481c21958362078400b005801200088f223d827e0a2800a384800200588f21ae86be61c87925e3996627d81a2098860a3e489a222b84020f7400b00588f201880fa00086ba1af804e00281b21a3a3ea6238eee0d58d79005d68600040130928b321e440030048016000801a31396060078426106819a086a0f232a84ea04286b268583d24558bfd007c0160008d32006c002006819a005801e10981e1007c002005801a06681e2005801a000819a813841a007867615b802200f8c8a00d8c9600c869a1a1898e9b090523618d8200a803a8fa8ca64fc40373f78e0239982f259293b2982978900cc002066a04e1b182f66298542110841a008803e3228c963268e7e3dc835a32885868fa83f6530978a59a958246e96e5007c002066871a8138022) (ReplayFast.packedGroup 3 0x1807a00088f21ae809e20b8fa2004807261ca3ea0038ef201f400f005800a001807a01c800e3cc40139718001001c0028b0800a00080068909c62a1286be2408282075800a00181561638cd6957808a89097d20008016013a1a62d384562d6816e36f80121e48016013a1a6000987231680463bc815e0af99665e3860a26888ae290401300581b60004007007801a002808a1158016013800261c847a1af890230782720a0824e018804a01a99665e38012015834e9fb826619f800614e8daa00997b61db86f62428912397883e18483a696e81ce3959f75007c002002a5c6))))) (ReplayFast.packedGroup 1 0x6008800200b4007031800323d8016013800a))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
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
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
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
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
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
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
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
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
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
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z751:=zu 14 1 [15,12,10] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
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
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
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
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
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
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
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
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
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
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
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
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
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
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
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
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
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
  have Z2734:=m.sepC 53 (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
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
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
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
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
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
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  intro h16 h22 h56 h62 h64 h78 h92 h94 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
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
  have good : Claims4 f s30123 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 9 0 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R Z776 u95 95),(zp true [11,19,41] [] 0 0 (by decide)),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1466,(zp false [5,9] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk45.1.2.1.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z176,(zb 35 0 (by decide)),Z176,Z176⟩,⟨Z999,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z999,Z999⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z349,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),Z349,Z349⟩,⟨Z1156,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1156,Z1156⟩,⟨Z1969,(zp false [23,54] [46] 0 1 (by decide)),Z1969,Z1969⟩,⟨(R u56 (R u22 Z2750 22) 56),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1293,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1293,Z1293⟩,⟨(R Z2099 u120 120),(zp false [3,17,54] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 14 4 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.2.1.2⟩,⟨(R Z829 u78 78),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1518 u95 95),(zp false [5,33] [40] 1 0 (by decide)),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk109.1.2.1.1.2,(zp false [5,20,54] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 41 3 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1022,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1022,Z1022⟩,⟨Z1779,(zp false [17,51] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1177,(zp true [22,31,62] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1993,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1993,Z1993⟩,⟨Z2832,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z2832,Z2832⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,22,28] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1318,(zp true [31,41,62] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2202,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2202,Z2202⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R (zp false [18,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 20 2 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨(R Z932 u86 86),(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1578,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z269,(zb 51 3 (by decide)),Z269,Z269⟩,⟨Z1088,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1088,Z1088⟩,⟨Z1859,(zp false [20,23] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z394,(R (R (zp true [28,61] [32] 0 0 (by decide)) u62 62) u126 126),Z394,Z394⟩,⟨Z1206,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1206,Z1206⟩,⟨Z2047,(zp false [53,54] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [7,31,38] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R Z3260 u95 95) u128 128),(zp false [20,24,53] [] 0 0 (by decide)),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 28 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z980,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z980,Z980⟩,⟨Z1625,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z1625,Z1625⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z328,(m.conC 6 (by decide)),Z328,Z328⟩,⟨(R u22 Z1106 22),(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1890,(zp false [20,54] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2677 u120 120),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z466,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z466,Z466⟩,⟨(R (R Z1249 u86 86) u120 120),(zp true [26,31,62] [] 0 0 (by decide)),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u56 Z2066 56),(zp false [3,9,39] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z694 u16 16),(zp true [7,38,62] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1410 u92 92),(zp false [3,17] [40] 1 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3339,(zp false [20,53,54] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 11 3 (by decide)),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u1 Z18 1)⟩,⟨Z811,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z811,Z811⟩,⟨Z1477,(zp false [5,17] [46] 0 1 (by decide)),Z1477,Z1477⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z181,(zb 35 5 (by decide)),Z181,Z181⟩,⟨Z1003,(zp true [14,25,38] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z353,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z353,Z353⟩,⟨Z1160,(zp true [22,26,31] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1979,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),Z1979,Z1979⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z512,(zp true [7,14,26] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1306,(zp true [28,41,47] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,18,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.1,(zp false [17,39,54] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z35,(zb 17 3 (by decide)),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z35⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,41,62] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u22 Z1524 22),(zp false [5,53] [46] 0 1 (by decide)),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,23,33] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 44 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1031,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1031,Z1031⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z382,(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),Z382,Z382⟩,⟨Z1184,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1184,Z1184⟩,⟨Z2006,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2006,Z2006⟩,⟨(R Z2836 u120 120),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1322,(zp true [35,37,38] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 24 0 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z941,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z941,Z941⟩,⟨Z1582,(zp false [6,51] [46] 0 1 (by decide)),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,30,53] [] 0 0 (by decide)) u95 95),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨(R Z295 u78 78),(zb 55 2 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1093 u86 86),(R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1869,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z1869,Z1869⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z398,(zp true [31,41] [32] 0 1 (by decide)),Z398,Z398⟩,⟨(R u22 Z1213 22),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2051,(zp false [3,5,17] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u56 Z2853 56),(zp false [17,20,24] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,35,37] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1361,(zp true [38,41,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.2.1.1.2.1.1,(zp false [5,6,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 (R u56 Z3272 56) 64),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨Z158,(m.conC 5 (by decide)),Z158,Z158⟩,⟨Z986,(zp true [14,19,28] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1630,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1630,Z1630⟩,⟨bk113.1.1.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z334,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z334,Z334⟩,⟨(R u22 Z1110 22),(zp true [19,31,47] [] 0 0 (by decide)),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z475,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z475,Z475⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2076,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2076,Z2076⟩,⟨Z2946,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1416,(zp false [3,20] [46] 0 1 (by decide)),Z1416,Z1416⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3357,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 13 2 (by decide)),(R (R (zp false [24,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk65.1.1.1.1.1⟩,⟨Z821,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z821,Z821⟩,⟨Z1490,(zp false [5,23] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk109.2.1.1.2.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩⟩,⟨⟨Z187,(zb 38 0 (by decide)),Z187,Z187⟩,⟨Z1007,(zp true [14,26,31] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1755,(zp false [17,23] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.2.2.1,(zp false [6,51,54] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z359,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z359,Z359⟩,⟨Z1164,(zp true [22,28,35] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1984,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z1984,Z1984⟩,⟨(R u56 Z2795 56),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,19,31] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1310,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1310,Z1310⟩,⟨Z2155,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,20,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 18 1 (by decide)),(R (R (zp false [29,30,51] [] 0 0 (by decide)) u94 94) u95 95),bk1.1.2.1.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u22 Z1533 22),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 47 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1039 u92 92),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨bk107.1.1.2.2.2.2,(zp false [18,23] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2574,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2574,Z2574⟩⟩,⟨⟨Z386,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),Z386,Z386⟩,⟨Z1193,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1193,Z1193⟩,⟨Z2021,(R (zp false [30,54] [46] 0 1 (by decide)) u95 95),Z2021,Z2021⟩,⟨(R u56 Z2841 56),(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u95 95),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [7,26,31] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1326,(zp true [35,38,47] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3153 u126 126),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 24 5 (by decide)),(R (zp false [30,53,54] [] 0 0 (by decide)) u95 95),bk1.2.1.2.1.1⟩,⟨Z960,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z960,Z960⟩,⟨Z1586,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z1586,Z1586⟩,⟨Z2476,(zp false [5,39,54] [] 0 0 (by decide)),Z2476,Z2476⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(zb 57 2 (by decide)),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u22 Z1098 22),(zp true [19,25,38] [] 0 0 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1880,(R (zp false [20,30] [46] 0 1 (by decide)) u95 95),Z1880,Z1880⟩,⟨(R Z2652 u60 60),(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z406,(zp true [35,37] [16] 1 0 (by decide)),Z406,Z406⟩,⟨Z1218,(zp true [26,28,41] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2056,(zp false [3,5,54] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u64 (R u56 Z2857 56) 64),(zp false [17,20,39] [] 0 0 (by decide)),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1371,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1371,Z1371⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,9,20] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3318,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z162,(zb 31 4 (by decide)),Z162,Z162⟩,⟨Z991,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z991,Z991⟩,⟨(R u64 Z1638 64),(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z341,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z341,Z341⟩,⟨(R u22 Z1114 22),(zp true [19,35,38] [] 0 0 (by decide)),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1955,(R (zp false [23,30] [46] 0 1 (by decide)) u95 95),Z1955,Z1955⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z489,(zp true [47,62] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1275,(zp true [26,47,62] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2082,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),Z2082,Z2082⟩,⟨(R u124 Z2975 124),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z750,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨Z1424,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1424,Z1424⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3384,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 14 0 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨(R Z825 u78 78),(zp true [11,31,62] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1514 u94 94) u95 95),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,20,33] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z191,(zb 38 5 (by decide)),Z191,Z191⟩,⟨Z1016,(zp true [14,26,62] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1771,(R (zp false [17,30] [40] 1 0 (by decide)) u95 95),Z1771,Z1771⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z366,(zp true [14,31] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1168,(zp true [22,28,47] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1989,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1989,Z1989⟩,⟨Z2827,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z2827,Z2827⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,19,47] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1314,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1314,Z1314⟩,⟨Z2178,(zp false [3,23,39] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 18 5 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z924,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z924,Z924⟩,⟨Z1574,(zp false [6,20] [40] 1 0 (by decide)),Z1574,Z1574⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨(R u22 Z261 22),(zb 47 5 (by decide)),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1044 22),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1850,(R (zp false [18,30] [46] 0 1 (by decide)) u95 95),Z1850,Z1850⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,23,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z390,(zp true [26,62] [32] 0 1 (by decide)),Z390,Z390⟩,⟨(R Z1200 u95 95),(zp true [25,26,38] [] 0 0 (by decide)),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2041,(zp false [39,53] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z609,(zp true [7,28,31] [] 0 0 (by decide)),Z609,Z609⟩,⟨Z1342,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1342,Z1342⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 Z3220 64),(zp false [20,23,53] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 26 2 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z969,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z969,Z969⟩,⟨Z1590,(zp false [9,53] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨(R Z2484 u128 128),(zp false [5,53,57] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z310,(m.conC 8 (by decide)),Z310,Z310⟩,⟨(R u22 Z1102 22),(zp true [19,26,38] [] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1886,(zp false [20,51] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R u124 Z2668 124),(zp false [9,39,53] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1232,(zp true [26,31,38] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨(R u56 Z2061 56),(zp false [3,6,53] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2863 56),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z676,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z676,Z676⟩,⟨Z1400,(zp false [3,5] [46] 0 1 (by decide)),Z1400,Z1400⟩,⟨bk43.2.1.2.1.1,(zp false [5,9,53] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3322,(zp false [20,33,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z167,(zb 33 2 (by decide)),Z167,Z167⟩,⟨Z995,(zp true [14,22,28] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128)⟩,⟨bk113.1.1.2.1.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z345,(zp true [11,31] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1151,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1151,Z1151⟩,⟨Z1964,(zp false [23,51] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z501,(zp true [7,11,37] [] 0 0 (by decide)),Z501,Z501⟩,⟨Z1283,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1283,Z1283⟩,⟨Z2090,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2090,Z2090⟩,⟨(R u124 Z2988 124),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z772,(zp true [11,14,31] [] 0 0 (by decide)),Z772,Z772⟩,⟨(R Z1435 u60 60),(zp false [3,39] [46] 0 1 (by decide)),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3393,(zp false [23,33,53] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 11 0 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z808,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z808,Z808⟩,⟨Z1467,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z1467,Z1467⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z177,(zb 35 1 (by decide)),Z177,Z177⟩,⟨Z1000,(zp true [14,22,62] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [15,54] [40] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.1.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z350,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z350,Z350⟩,⟨Z1157,(zp true [22,25,26] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1970,(zp false [23,57] [40] 1 0 (by decide)),Z1970,Z1970⟩,⟨(R (R Z2781 u120 120) u126 126),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z509,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z509,Z509⟩,⟨Z1302,(zp true [28,38,47] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨(R Z2100 u120 120),(zp false [3,18,20] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 14 5 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,38,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1520,(zp false [5,39] [40] 1 0 (by decide)),Z1520,Z1520⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 41 5 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1025,(zp true [14,28,62] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1780,(zp false [17,53] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1178,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1178,Z1178⟩,⟨Z1994,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z1994,Z1994⟩,⟨Z2833,(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u92 92),Z2833,Z2833⟩⟩,⟨⟨Z559,(zp true [7,22,31] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1319,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1319,Z1319⟩,⟨Z2203,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2203,Z2203⟩,⟨Z3105,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 20 3 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.1⟩,⟨Z933,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z933,Z933⟩,⟨Z1579,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z277,(zb 51 4 (by decide)),Z277,Z277⟩,⟨(R Z1089 u86 86),(zp true [19,22,26] [] 0 0 (by decide)),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1862,(zp false [20,23] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z395,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),Z395,Z395⟩,⟨(R u56 Z1208 56),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2048,(zp false [53,54] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u56 Z2850 56),(zp false [17,18,51] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z617 u92 92),(zp true [7,31,47] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,53,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 29 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z983,(zp true [14,19,22] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1626,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1626,Z1626⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z330,(zb 62 1 (by decide)),Z330,Z330⟩,⟨(R u22 Z1107 22),(zp true [19,28,62] [] 0 0 (by decide)),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨bk45.1.1.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2681,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨Z469,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),Z469,Z469⟩,⟨(R (R Z1250 u86 86) u120 120),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2067,(zp false [3,9,51] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,24,30] [] 0 0 (by decide)) u95 95),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1411 u92 92) u95 95),(zp false [3,17] [46] 0 1 (by decide)),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3351,(zp false [20,53,57] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 11 5 (by decide)),(R (R (zp false [24,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk65.1.1.1.1.2.1⟩,⟨Z812,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z812,Z812⟩,⟨Z1487,(zp false [5,18] [40] 1 0 (by decide)),Z1487,Z1487⟩,⟨bk109.1.2.2.2.1,(zp false [5,18,53] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z184,(zb 37 0 (by decide)),Z184,Z184⟩,⟨Z1004,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1004,Z1004⟩,⟨Z1731,(zp false [17,18] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,30,51] [] 0 0 (by decide)) u95 95),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z354,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z354,Z354⟩,⟨Z1161,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1161,Z1161⟩,⟨Z1981,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),Z1981,Z1981⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1307,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1307,Z1307⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,18,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 17 4 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1525,(zp false [5,54] [46] 0 1 (by decide)),Z1525,Z1525⟩,⟨bk45.2.2.1.1.1,(zp false [5,23,39] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 44 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1034,(zp true [14,31,62] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨bk107.1.1.2.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.1,(zp false [9,18,24] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z383,(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),Z383,Z383⟩,⟨Z1186,(zp true [22,38,62] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2017,(R (zp false [30,51] [46] 0 1 (by decide)) u95 95),Z2017,Z2017⟩,⟨(R Z2837 u120 120),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,22,62] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1323,(zp true [35,37,47] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk109.2.2.2.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 24 1 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨Z957,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z957,Z957⟩,⟨Z1583,(zp false [6,53] [40] 1 0 (by decide)),Z1583,Z1583⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,33,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨(R Z296 u86 86),(m.conC 9 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1094,(zp true [19,22,62] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1873,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1873,Z1873⟩,⟨Z2626,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z399,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),Z399,Z399⟩,⟨(R u22 Z1215 22),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u56 Z2052 56),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,35,38] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1362,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1362,Z1362⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,6,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 (R u56 Z3273 56) 64),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨Z159,(zb 31 0 (by decide)),Z159,Z159⟩,⟨Z988,(zp true [14,19,31] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R u64 Z1632 64),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,17,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z335,(zp true [7,31] [32] 0 1 (by decide)),Z335,Z335⟩,⟨(R u22 Z1111 22),(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1939,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z1939,Z1939⟩,⟨bk113.2.2.1.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z478,(zp true [41,62] [32] 0 1 (by decide)),Z478,Z478⟩,⟨Z1254,(zp true [26,38,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2077,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2077,Z2077⟩,⟨(R (R Z2968 u60 60) u62 62),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1418,(zp false [3,23] [46] 0 1 (by decide)),Z1418,Z1418⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨Z3359,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 13 3 (by decide)),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.2⟩,⟨Z822,(zp true [11,28,35] [] 0 0 (by decide)),Z822,Z822⟩,⟨Z1509,(zp false [5,23] [46] 0 1 (by decide)),Z1509,Z1509⟩,⟨bk109.2.1.1.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨Z188,(zb 38 1 (by decide)),Z188,Z188⟩,⟨Z1008,(zp true [14,26,38] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1756,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1756,Z1756⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,53,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z360,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z360,Z360⟩,⟨Z1165,(zp true [22,28,37] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1985,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z1985,Z1985⟩,⟨(R u56 Z2796 56),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,19,35] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1311,(zp true [31,35,37] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z2175,(zp false [3,20,39] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u124 Z3080 124),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 18 2 (by decide)),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u95 95),bk1.1.2.1.2.2.2⟩,⟨Z883,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨(R u22 Z1536 22),(zp false [6,17] [40] 1 0 (by decide)),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨bk45.2.1.2.1.1,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 47 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1040 u92 92),(zp true [14,38,47] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z387,(zp true [26,31] [32] 0 1 (by decide)),Z387,Z387⟩,⟨(R Z1195 u95 95),(zp true [22,47,62] [] 0 0 (by decide)),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2028,(zp false [33,39] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z592,(zp true [7,26,47] [] 0 0 (by decide)),Z592,Z592⟩,⟨Z1327,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1327,Z1327⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3211,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 25 4 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z962,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z962,Z962⟩,⟨Z1587,(zp false [9,20] [40] 1 0 (by decide)),Z1587,Z1587⟩,⟨Z2479,(zp false [5,51,53] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z300,(zb 57 3 (by decide)),Z300,Z300⟩,⟨(R u22 Z1099 22),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1882,(zp false [20,33] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R u124 Z2662 124),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [35,37] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u56 Z1219 56),(zp true [26,28,47] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2057 56),(zp false [3,6,20] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),(zp false [17,20,51] [] 0 0 (by decide)),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,35,62] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1381,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1381,Z1381⟩,⟨(R u107 Z2241 107),(zp false [5,9,23] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3319,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z164,(m.conC 11 (by decide)),Z164,Z164⟩,⟨Z992,(zp true [14,19,62] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u64 Z1643 64),(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u95 95),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,20,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z342,(R (R (zp true [7,61] [32] 0 0 (by decide)) u62 62) u126 126),Z342,Z342⟩,⟨(R u22 Z1115 22),(zp true [19,35,41] [] 0 0 (by decide)),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1956,(zp false [23,33] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z495,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),Z495,Z495⟩,⟨Z1276,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1276,Z1276⟩,⟨Z2084,(zp false [3,17,18] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨(R u124 Z2976 124),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z751,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z751,Z751⟩,⟨Z1425,(R (zp false [3,30] [40] 1 0 (by decide)) u95 95),Z1425,Z1425⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [5,17,18] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3385,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 14 1 (by decide)),(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),bk65.1.1.2.1.1⟩,⟨(R Z826 u78 78),(zp true [11,35,41] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨bk109.1.2.2.1.1,(zp false [5,20,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z192,(zb 41 0 (by decide)),Z192,Z192⟩,⟨Z1018,(zp true [14,28,31] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1774,(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),Z1774,Z1774⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z372,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z372,Z372⟩,⟨Z1172,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1172,Z1172⟩,⟨Z1990,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z1990,Z1990⟩,⟨Z2828,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),Z2828,Z2828⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1315,(zp true [31,38,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2195,(zp false [3,23,53] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 19 2 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.2⟩,⟨Z929,(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z929,Z929⟩,⟨Z1575,(zp false [6,20] [46] 0 1 (by decide)),Z1575,Z1575⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z262,(zb 48 0 (by decide)),Z262,Z262⟩,⟨Z1068,(zp true [14,41,62] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1853,(zp false [18,53] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.2.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z391,(zp true [28,47] [32] 0 1 (by decide)),Z391,Z391⟩,⟨Z1201,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1201,Z1201⟩,⟨Z2043,(zp false [39,54] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨(R u56 Z2846 56),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z612 u92 92),(zp true [7,28,47] [] 0 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1343,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1343,Z1343⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,39,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3237,(zp false [20,23,54] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 27 1 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z970,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨Z1591,(zp false [9,57] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨(R Z2485 u128 128),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z320,(m.conC 0 (by decide)),Z320,Z320⟩,⟨(R u22 Z1103 22),(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1887,(zp false [20,51] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R u124 Z2669 124),(zp false [9,51,53] [] 0 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [35,62] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1233,(zp true [26,31,41] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨Z2062,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),Z2062,Z2062⟩,⟨bk49.2.2.2.1.1,(zp false [17,23,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z688,(zp true [7,37,62] [] 0 0 (by decide)),Z688,Z688⟩,⟨(R (R Z1407 u92 92) u95 95),(zp false [3,6] [46] 0 1 (by decide)),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,9,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3324,(zp false [20,39,53] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z172,(zb 33 3 (by decide)),Z172,Z172⟩,⟨Z996,(zp true [14,22,31] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128)⟩,⟨bk113.1.2.1.1.1,(zp false [6,23,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z346,(zp true [11,35] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1152,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1152,Z1152⟩,⟨Z1965,(zp false [23,53] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z505,(zp true [7,11,41] [] 0 0 (by decide)),Z505,Z505⟩,⟨Z1284,(zp true [28,31,62] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2093,(zp false [3,17,39] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨(R Z2997 u126 126),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z773 u95 95),(zp true [11,14,35] [] 0 0 (by decide)),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R Z1437 u60 60),(zp false [3,51] [46] 0 1 (by decide)),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3394,(zp false [23,39,51] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 11 1 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z809,(zp true [11,19,62] [] 0 0 (by decide)),Z809,Z809⟩,⟨Z1468,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1468,Z1468⟩,⟨(R u45 Z2312 45),(zp false [5,17,53] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z178,(zb 35 2 (by decide)),Z178,Z178⟩,⟨Z1001,(zp true [14,25,26] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u113 Z2521 113),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z351,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z351,Z351⟩,⟨Z1158,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1158,Z1158⟩,⟨Z1972,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1972,Z1972⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1304,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1304,Z1304⟩,⟨(R Z2101 u120 120),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [17,33,39] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 17 0 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.2.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u22 Z1521 22),(zp false [5,39] [46] 0 1 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2328 109),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 42 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1027,(zp true [14,31,38] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1781,(zp false [17,53] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [9,17,30] [] 0 0 (by decide)) u95 95),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z380,(zp true [22,25] [16] 1 0 (by decide)),Z380,Z380⟩,⟨Z1180,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1180,Z1180⟩,⟨Z1995,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z1995,Z1995⟩,⟨(R Z2834 u120 120),(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94) u95 95),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z565,(zp true [7,22,37] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1320,(zp true [31,47,62] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2204,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2204,Z2204⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 22 3 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.2⟩,⟨(R Z934 u86 86),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1580,(R (zp false [6,30] [46] 0 1 (by decide)) u95 95),Z1580,Z1580⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z286,(zb 51 5 (by decide)),Z286,Z286⟩,⟨(R Z1090 u86 86),(zp true [19,22,28] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1863,(zp false [20,24] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z396,(zp true [31,35] [32] 0 1 (by decide)),Z396,Z396⟩,⟨(R u56 Z1210 56),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2049,(zp false [53,57] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2851 56) 64),(zp false [17,18,53] [] 0 0 (by decide)),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z618,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z618,Z618⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk107.1.2.2.1.1,(zp false [5,6,17] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R Z3262 u95 95) u128 128),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨Z139,(zb 30 2 (by decide)),Z139,Z139⟩,⟨Z984,(zp true [14,19,25] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1627,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1627,Z1627⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z331,(zb 62 3 (by decide)),Z331,Z331⟩,⟨(R u22 Z1108 22),(zp true [19,31,37] [] 0 0 (by decide)),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨bk109.1.1.2.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z471,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z471,Z471⟩,⟨(R (R Z1251 u86 86) u120 120),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u56 Z2068 56),(zp false [3,9,53] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,24,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1412 u95 95),(zp false [3,18] [46] 0 1 (by decide)),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3352,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 13 0 (by decide)),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨Z813,(zp true [11,25,62] [] 0 0 (by decide)),Z813,Z813⟩,⟨Z1488,(zp false [5,18] [46] 0 1 (by decide)),Z1488,Z1488⟩,⟨bk109.2.1.1.1.1,(zp false [5,18,54] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z185,(zb 37 1 (by decide)),Z185,Z185⟩,⟨Z1005,(zp true [14,25,62] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1742,(zp false [17,20] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [6,30,54] [] 0 0 (by decide)) u95 95),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z356,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z356,Z356⟩,⟨Z1162,(zp true [22,26,62] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1982,(R (R (zp false [27,30] [46] 0 1 (by decide)) u92 92) u95 95),Z1982,Z1982⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u95 95),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,14,62] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1308,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1308,Z1308⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,18,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,53,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 17 5 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u22 Z1527 22),(zp false [5,57] [40] 1 0 (by decide)),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨bk45.2.1.2.2.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1036 u92 92),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨bk107.1.1.2.2.1.2,(zp false [18,20] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z384,(zp true [25,31] [32] 0 1 (by decide)),Z384,Z384⟩,⟨Z1187,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1187,Z1187⟩,⟨Z2018,(R (zp false [30,53] [40] 1 0 (by decide)) u95 95),Z2018,Z2018⟩,⟨(R Z2838 u120 120),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1324,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1324,Z1324⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [18,51,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 24 2 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨Z958,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z958,Z958⟩,⟨Z1584,(zp false [6,53] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨Z2435,(zp false [5,39,51] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(zb 57 0 (by decide)),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u22 Z1096 22),(zp true [19,25,26] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1875,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1875,Z1875⟩,⟨Z2628,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z401,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),Z401,Z401⟩,⟨(R u56 (R u22 Z1216 22) 56),(zp true [26,28,31] [] 0 0 (by decide)),(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨Z2053,(zp false [3,5,39] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,35,41] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1364,(zp true [38,47,62] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨Z160,(zb 31 1 (by decide)),Z160,Z160⟩,⟨Z989,(zp true [14,19,35] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u64 Z1634 64),(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z336,(zp true [7,35] [32] 0 1 (by decide)),Z336,Z336⟩,⟨(R u22 Z1112 22),(zp true [19,31,62] [] 0 0 (by decide)),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1943,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1943,Z1943⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z483,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z483,Z483⟩,⟨Z1255,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1255,Z1255⟩,⟨Z2079,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2079,Z2079⟩,⟨(R Z2970 u60 60),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1419,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1419,Z1419⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3373,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 13 4 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨Z823,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z823,Z823⟩,⟨Z1510,(zp false [5,24] [40] 1 0 (by decide)),Z1510,Z1510⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z189,(zb 38 2 (by decide)),Z189,Z189⟩,⟨Z1009,(zp true [14,26,47] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1768,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1768,Z1768⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z363,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z363,Z363⟩,⟨Z1166,(zp true [22,28,38] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1987,(R (R (zp false [29,30] [46] 0 1 (by decide)) u94 94) u95 95),Z1987,Z1987⟩,⟨(R u56 Z2797 56),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,19,38] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1312,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1312,Z1312⟩,⟨Z2176,(zp false [3,20,53] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R u124 Z3092 124),(zp false [18,23,39] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 18 3 (by decide)),(R (R (zp false [29,30,54] [] 0 0 (by decide)) u94 94) u95 95),bk1.1.2.2.1.2.2⟩,⟨Z907,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨(R Z1542 u62 62),(zp false [6,17] [46] 0 1 (by decide)),(R Z1542 u62 62),(R Z1542 u62 62)⟩,⟨bk109.2.2.1.1.1,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 47 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1041 u92 92),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1833,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1833,Z1833⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,20,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z388,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),Z388,Z388⟩,⟨Z1197,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1197,Z1197⟩,⟨Z2029,(zp false [33,53] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨(R u56 Z2843 56),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z596,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z596,Z596⟩,⟨Z1330,(zp true [35,38,62] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨(R u43 Z2225 43),(zp false [3,33,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3213 64),(zp false [20,23,39] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 26 0 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z967,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z967,Z967⟩,⟨Z1588,(zp false [9,23] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨(R Z2482 u128 128),(zp false [5,51,54] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z308,(zb 57 4 (by decide)),Z308,Z308⟩,⟨(R u22 Z1100 22),(zp true [19,25,62] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1884,(zp false [20,39] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R u124 Z2663 124),(R (zp false [9,30,53] [] 0 0 (by decide)) u95 95),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [35,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u56 Z1220 56),(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2058,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2058,Z2058⟩,⟨(R u56 Z2859 56),(zp false [17,20,53] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,37,38] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1382,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1382,Z1382⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3320,(R (zp false [20,30,51] [] 0 0 (by decide)) u95 95),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z165,(zb 33 0 (by decide)),Z165,Z165⟩,⟨Z993,(zp true [14,22,25] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R Z1646 u16 16),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.1.2.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z343,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z343,Z343⟩,⟨Z1148,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1148,Z1148⟩,⟨Z1959,(zp false [23,39] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z499,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z499,Z499⟩,⟨Z1278,(zp true [28,31,38] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2086,(zp false [3,17,20] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨(R u124 Z2986 124),(R (R (zp false [17,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z752,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z752,Z752⟩,⟨Z1427,(R (zp false [3,30] [46] 0 1 (by decide)) u95 95),Z1427,Z1427⟩,⟨bk45.1.2.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3388,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 14 2 (by decide)),(R (R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94) u95 95),bk65.1.1.2.2.2.1⟩,⟨(R Z827 u78 78),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1516 u94 94) u95 95),(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z193,(zb 41 1 (by decide)),Z193,Z193⟩,⟨Z1019,(zp true [14,28,41] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1775,(zp false [17,39] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.2.1.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z376,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z376,Z376⟩,⟨Z1173,(zp true [22,28,62] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1991,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1991,Z1991⟩,⟨Z2830,(R (R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92) u95 95),Z2830,Z2830⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,19,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1316,(zp true [31,41,47] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2198,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2198,Z2198⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 20 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨(R Z930 u86 86),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1576,(zp false [6,23] [46] 0 1 (by decide)),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨(R u22 Z263 22),(zb 48 5 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1082,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1082,Z1082⟩,⟨Z1856,(zp false [18,53] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z392,(R (R (zp true [28,61] [16] 0 0 (by decide)) u62 62) u126 126),Z392,Z392⟩,⟨(R u22 Z1204 22),(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2044,(zp false [39,54] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨(R u56 Z2847 56),(zp false [17,18,20] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1353,(zp true [37,38,47] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk107.2.1.1.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3248,(zp false [20,23,57] [] 0 0 (by decide)),Z3248,Z3248⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 27 3 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z971,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z971,Z971⟩,⟨Z1592,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1592,Z1592⟩,⟨(R Z2486 u128 128),(zp false [6,9,53] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z321,(m.conC 1 (by decide)),Z321,Z321⟩,⟨(R u22 Z1104 22),(zp true [19,26,62] [] 0 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1888,(zp false [20,53] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2670,(zp false [9,53,54] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [37,41] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1235,(zp true [26,31,47] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨(R u56 Z2063 56),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z692 u16 16),(zp true [7,38,47] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1408 u92 92) u95 95),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3325,(zp false [20,51,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z173,(zb 33 4 (by decide)),Z173,Z173⟩,⟨Z997,(zp true [14,22,38] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R (R (R Z1675 u94 94) u95 95) u128 128),(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),(R (R (R Z1675 u94 94) u95 95) u128 128),(R (R (R Z1675 u94 94) u95 95) u128 128)⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z347,(zp true [11,37] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1154,(zp true [19,38,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1966,(zp false [23,53] [46] 0 1 (by decide)),Z1966,Z1966⟩,⟨Z2734,(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u95 95),Z2734,Z2734⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1286,(zp true [28,35,47] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨(R Z2096 u120 120),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2999,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R Z774 u95 95),(zp true [11,14,37] [] 0 0 (by decide)),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R Z1438 u60 60),(zp false [3,53] [40] 1 0 (by decide)),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3395,(zp false [23,39,53] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 11 2 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z810,(zp true [11,22,25] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1471,(zp false [5,17] [40] 1 0 (by decide)),Z1471,Z1471⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨Z179,(zb 35 3 (by decide)),Z179,Z179⟩,⟨Z1002,(zp true [14,25,28] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2522,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩⟩,⟨⟨Z352,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z352,Z352⟩,⟨Z1159,(zp true [22,26,28] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1973,(zp false [24,53] [40] 1 0 (by decide)),Z1973,Z1973⟩,⟨(R (R Z2783 u86 86) u120 120),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R Z511 u78 78),(zp true [7,14,22] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1305,(zp true [28,38,62] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [17,39,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 17 1 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),(R u65 Z34 65)⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1522,(zp false [5,53] [40] 1 0 (by decide)),Z1522,Z1522⟩,⟨Z2329,(R (zp false [5,23,30] [] 0 0 (by decide)) u95 95),Z2329,Z2329⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 42 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1028,(zp true [14,31,41] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1782,(zp false [17,54] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.2.1,(zp false [9,17,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z381,(zp true [22,25] [32] 0 1 (by decide)),Z381,Z381⟩,⟨Z1181,(zp true [22,38,41] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1996,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z1996,Z1996⟩,⟨(R Z2835 u120 120),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z579,(zp true [7,22,47] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1321,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1321,Z1321⟩,⟨Z2205,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z2205,Z2205⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 22 5 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.1⟩,⟨Z936,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨Z1581,(zp false [6,39] [46] 0 1 (by decide)),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(m.conC 3 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1091 u86 86),(zp true [19,22,47] [] 0 0 (by decide)),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1867,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1867,Z1867⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z397,(zp true [31,37] [32] 0 1 (by decide)),Z397,Z397⟩,⟨(R u56 Z1211 56),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2050,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z2050,Z2050⟩,⟨(R u56 Z2852 56),(zp false [17,20,23] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,31,62] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1360,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3263 u95 95),(R (R (zp false [20,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨Z141,(zb 30 3 (by decide)),Z141,Z141⟩,⟨Z985,(zp true [14,19,26] [] 0 0 (by decide)),Z985,Z985⟩,⟨(R u64 Z1629 64),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2505 49),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z333,(zb 62 4 (by decide)),Z333,Z333⟩,⟨(R u22 Z1109 22),(zp true [19,31,38] [] 0 0 (by decide)),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨bk109.1.1.2.2.1,(zp false [23,24] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z472,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z472,Z472⟩,⟨(R Z1252 u120 120),(zp true [26,38,47] [] 0 0 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u56 Z2069 56),(zp false [3,9,54] [] 0 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2942,(zp false [17,24,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z724,(zp true [7,47,62] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1414,(zp false [3,20] [40] 1 0 (by decide)),Z1414,Z1414⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3353,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 13 1 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.1⟩,⟨Z820,(zp true [11,26,35] [] 0 0 (by decide)),Z820,Z820⟩,⟨Z1489,(zp false [5,20] [40] 1 0 (by decide)),Z1489,Z1489⟩,⟨bk109.1.2.2.1.2,(zp false [5,20,23] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z186,(zb 37 3 (by decide)),Z186,Z186⟩,⟨Z1006,(zp true [14,26,28] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1754,(zp false [17,20] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.1.2.1,(zp false [6,51,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z357,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z357,Z357⟩,⟨Z1163,(zp true [22,28,31] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1983,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z1983,Z1983⟩,⟨Z2787,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,19,25] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1309,(zp true [28,47,62] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,20,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 18 0 (by decide)),(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u95 95),bk1.1.2.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1531,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Z1531,Z1531⟩,⟨bk45.2.1.2.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 47 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1037 u92 92),(zp true [14,35,62] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨bk107.1.1.2.2.1.1,(zp false [18,23] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z385,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),Z385,Z385⟩,⟨Z1190,(zp true [22,41,62] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2020,(R (zp false [30,53] [46] 0 1 (by decide)) u95 95),Z2020,Z2020⟩,⟨Z2839,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z2839,Z2839⟩⟩,⟨⟨(R Z590 u16 16),(zp true [7,25,62] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1325,(zp true [35,38,41] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [18,53,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 24 3 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨Z959,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1585,(zp false [6,54] [46] 0 1 (by decide)),Z1585,Z1585⟩,⟨(R Z2457 u16 16),(zp false [5,39,53] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zb 57 1 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u22 Z1097 22),(zp true [19,25,35] [] 0 0 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1879,(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),Z1879,Z1879⟩,⟨(R u56 Z2647 56),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z402,(zp true [31,62] [32] 0 1 (by decide)),Z402,Z402⟩,⟨(R u56 (R u22 Z1217 22) 56),(zp true [26,28,37] [] 0 0 (by decide)),(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨(R u56 Z2055 56),(zp false [3,5,53] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2856 56),(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,35,47] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1365,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1365,Z1365⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3317,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z161,(zb 31 2 (by decide)),Z161,Z161⟩,⟨Z990,(zp true [14,19,38] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1636,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z1636,Z1636⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,20,23] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z340,(zp true [7,37] [32] 0 1 (by decide)),Z340,Z340⟩,⟨(R u22 Z1113 22),(zp true [19,35,37] [] 0 0 (by decide)),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1950,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1950,Z1950⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z488,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),Z488,Z488⟩,⟨Z1257,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1257,Z1257⟩,⟨Z2080,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2080,Z2080⟩,⟨(R (R Z2972 u60 60) u62 62),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1421,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1421,Z1421⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3375,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 13 5 (by decide)),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.2⟩,⟨(R Z824 u78 78),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,20,30] [] 0 0 (by decide)) u95 95),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z190,(zb 38 3 (by decide)),Z190,Z190⟩,⟨Z1015,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1015,Z1015⟩,⟨Z1769,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1769,Z1769⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z365,(zp true [14,31] [16] 1 0 (by decide)),Z365,Z365⟩,⟨Z1167,(zp true [22,28,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1988,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1988,Z1988⟩,⟨Z2807,(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u95 95),Z2807,Z2807⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,19,41] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1313,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1313,Z1313⟩,⟨Z2177,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2177,Z2177⟩,⟨(R (R u124 Z3099 124) u128 128),(zp false [18,23,53] [] 0 0 (by decide)),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 18 4 (by decide)),(R (R (zp false [29,30,57] [] 0 0 (by decide)) u94 94) u95 95),bk1.1.2.2.2.1.1⟩,⟨Z923,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z923,Z923⟩,⟨Z1573,(zp false [6,18] [46] 0 1 (by decide)),Z1573,Z1573⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z247,(m.conC 10 (by decide)),Z247,Z247⟩,⟨Z1042,(zp true [14,38,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1837,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1837,Z1837⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z389,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z389,Z389⟩,⟨(R Z1198 u95 95),(zp true [25,26,28] [] 0 0 (by decide)),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2032,(zp false [39,53] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R u56 Z2844 56),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z602,(zp true [7,26,62] [] 0 0 (by decide)),Z602,Z602⟩,⟨Z1341,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1341,Z1341⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u64 Z3215 64),(zp false [20,23,51] [] 0 0 (by decide)),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 26 1 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z968,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z968,Z968⟩,⟨Z1589,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1589,Z1589⟩,⟨Z2483,(zp false [5,53,54] [] 0 0 (by decide)),Z2483,Z2483⟩⟩,⟨⟨Z309,(m.conC 2 (by decide)),Z309,Z309⟩,⟨(R u22 Z1101 22),(zp true [19,26,28] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1885,(zp false [20,39] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨Z2664,(R (zp false [9,30,54] [] 0 0 (by decide)) u95 95),Z2664,Z2664⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u56 Z1221 56),(zp true [26,28,62] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2059 56),(zp false [3,6,39] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),(zp false [17,20,54] [] 0 0 (by decide)),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [7,37,47] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1383,(zp false [3,5] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3321,(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z166,(zb 33 1 (by decide)),Z166,Z166⟩,⟨Z994,(zp true [14,22,26] [] 0 0 (by decide)),Z994,Z994⟩,⟨(R (R (R Z1672 u92 92) u94 94) u95 95),(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),(R (R (R Z1672 u92 92) u94 94) u95 95),(R (R (R Z1672 u92 92) u94 94) u95 95)⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,20,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z344,(zp true [11,26] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1149,(zp true [19,35,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1962,(zp false [23,39] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z500,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z500,Z500⟩,⟨Z1281,(zp true [28,31,47] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z2088,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z2088,Z2088⟩,⟨(R u124 Z2987 124),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z755,(zp true [11,14,19] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1430,(zp false [3,39] [40] 1 0 (by decide)),Z1430,Z1430⟩,⟨bk45.2.1.1.1.1,(zp false [5,17,23] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3392,(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 14 3 (by decide)),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z828,(zp true [11,35,62] [] 0 0 (by decide)),Z828,Z828⟩,⟨(R Z1517 u94 94),(R (zp false [5,30] [46] 0 1 (by decide)) u95 95),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.1.2.1.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z194,(zb 41 2 (by decide)),Z194,Z194⟩,⟨Z1021,(zp true [14,28,47] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1778,(zp false [17,39] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z377 u16 16),(zp true [19,31] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1175,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1175,Z1175⟩,⟨Z1992,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z1992,Z1992⟩,⟨Z2831,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),Z2831,Z2831⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,22,26] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1317,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1317,Z1317⟩,⟨Z2201,(zp false [3,24,39] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 20 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨(R Z931 u86 86),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1577,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨(R u22 Z267 22),(zb 51 1 (by decide)),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1083,(zp true [14,47,62] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1858,(zp false [18,54] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.2.1.1,(R (zp false [9,24,30] [] 0 0 (by decide)) u95 95),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z393,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),Z393,Z393⟩,⟨(R u56 (R u22 Z1205 22) 56),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z2046,(zp false [51,53] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [7,28,62] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3258 u128 128),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 28 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z979,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z979,Z979⟩,⟨Z1594,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1594,Z1594⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,9,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z323,(m.conC 7 (by decide)),Z323,Z323⟩,⟨(R u22 Z1105 22),(zp true [19,28,47] [] 0 0 (by decide)),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1889,(zp false [20,53] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨(R u124 Z2674 124),(zp false [9,53,57] [] 0 0 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z459,(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),Z459,Z459⟩,⟨Z1244,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1244,Z1244⟩,⟨(R u56 Z2065 56),(zp false [3,9,33] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1409 u92 92) u95 95),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3328,(zp false [20,51,54] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z175,(zb 33 5 (by decide)),Z175,Z175⟩,⟨Z998,(zp true [14,22,47] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z348,(zp true [11,41] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1155,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1155,Z1155⟩,⟨Z1967,(zp false [23,54] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨(R u56 (R u22 Z2747 22) 56),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u56 (R u22 Z2747 22) 56),(R u56 (R u22 Z2747 22) 56)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1287,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1287,Z1287⟩,⟨(R Z2098 u120 120),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z775 u95 95),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R Z1439 u60 60),(zp false [5,6] [46] 0 1 (by decide)),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u95 95),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3399,(zp false [23,39,54] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
