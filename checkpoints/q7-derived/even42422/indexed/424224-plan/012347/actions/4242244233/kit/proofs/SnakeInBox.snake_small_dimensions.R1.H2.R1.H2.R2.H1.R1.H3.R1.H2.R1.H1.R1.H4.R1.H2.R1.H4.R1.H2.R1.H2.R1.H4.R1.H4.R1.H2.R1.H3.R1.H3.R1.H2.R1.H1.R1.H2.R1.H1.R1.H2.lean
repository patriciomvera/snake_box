import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s25531 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 203057) (lf 3589) (lf 3589)) (node (lf 5263725831013024772) (lf 17062862805016) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 5660817894048293914) (lf 8740318608402496) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128667) (lf 13078997004326) (lf 128667) (lf 128667))) (node (node (lf 22722974341) (lf 209251) (lf 22722974341) (lf 22722974341)) (node (lf 5372023466279846922) (lf 6767927609027614) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 17062196783) (lf 25254721592) (lf 17062196783) (lf 17062196783)) (node (lf 61198023) (lf 16243326221368) (lf 61198023) (lf 61198023))) (node (node (lf 74257) (lf 12529536101416) (lf 74257) (lf 74257)) (node (lf 90673) (lf 24447577132) (lf 90673) (lf 90673)) (node (lf 60661447) (lf 6696319497816076) (lf 60661447) (lf 60661447)) (lf 16271074901)) (node (node (lf 41759383) (lf 10464707751952) (lf 41759383) (lf 41759383)) (node (lf 5552520258781471780) (lf 25817022516) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 54894281) (lf 12939141607444) (lf 54894281) (lf 54894281)) (lf 66448061))) (node (node (node (lf 99987) (lf 215355) (lf 99987) (lf 99987)) (node (lf 5299825683971458054) (lf 8738526533284888) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8809175004832938) (lf 34143796296) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 112848) (lf 8174891796815914) (lf 112848) (lf 112848))) (node (node (lf 11279883) (lf 215971) (lf 11279883) (lf 11279883)) (node (lf 8199099917) (lf 8880226900676638) (lf 8199099917) (lf 8199099917)) (node (lf 25684700847) (lf 6203737748031496) (lf 25684700847) (lf 25684700847)) (node (lf 33481411241) (lf 8598481338927166) (lf 33481411241) (lf 33481411241))) (node (node (lf 21258769) (lf 14591925725230) (lf 21258769) (lf 21258769)) (node (lf 25950510737) (lf 65073196) (lf 25950510737) (lf 25950510737)) (node (lf 28104298121) (lf 8315625259687948) (lf 28104298121) (lf 28104298121)) (lf 8883537143515348)) (node (node (lf 40184980) (lf 22586347536) (lf 40184980) (lf 40184980)) (node (lf 16791892478100) (lf 8883528388374580) (lf 16791892478100) (lf 16791892478100)) (node (lf 6128983214411523092) (lf 6626091413294116) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 130809))) (node (node (node (lf 51714693) (lf 214345) (lf 51714693) (lf 51714693)) (node (lf 7663276583) (lf 34131213336) (lf 7663276583) (lf 7663276583)) (node (lf 17070645) (lf 33878505556) (lf 17070645) (lf 17070645)) (node (lf 120483) (lf 12942899703856) (lf 120483) (lf 120483))) (node (node (lf 10346570253) (lf 217471) (lf 10346570253) (lf 10346570253)) (node (lf 14911036971) (lf 6345166727175208) (lf 14911036971) (lf 14911036971)) (node (lf 17071677) (lf 8174474916549640) (lf 17071677) (lf 17071677)) (lf 65920747)) (node (node (lf 13380115) (lf 13219146793018) (lf 13380115) (lf 13380115)) (node (lf 5516420955041973266) (lf 25010140206) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 14651005509) (lf 5851894829828110) (lf 14651005509) (lf 14651005509)) (lf 8953906156129462)) (node (node (lf 31245) (lf 25807585296) (lf 31245) (lf 31245)) (node (lf 16930540709030) (lf 27696602166) (lf 16930540709030) (lf 16930540709030)) (node (lf 60951) (lf 6626916047021092) (lf 60951) (lf 60951)) (lf 208137))) (node (node (node (lf 52252295) (lf 218453) (lf 52252295) (lf 52252295)) (node (lf 23800925861) (lf 14177439078430) (lf 23800925861) (lf 23800925861)) (node (lf 33872508084) (lf 14522670142502) (lf 33872508084) (lf 33872508084)) (node (lf 64344805) (lf 8601228238968880) (lf 64344805) (lf 64344805))) (node (node (lf 23526186635) (lf 17343518406672) (lf 23526186635) (lf 23526186635)) (node (lf 25682075279) (lf 8739490753450024) (lf 25682075279) (lf 25682075279)) (node (lf 104131) (lf 8316449356544008) (lf 104131) (lf 104131)) (lf 17074804303)) (node (node (lf 24333593221) (lf 17345813477460) (lf 24333593221) (lf 24333593221)) (node (lf 8201201189) (lf 8953896327770158) (lf 8201201189) (lf 8201201189)) (node (lf 28105873039) (lf 6625951826855956) (lf 28105873039) (lf 28105873039)) (lf 66451131)) (node (node (lf 33311) (lf 6414433812757528) (lf 33311) (lf 33311)) (node (lf 8739121689) (lf 28502960186) (lf 8739121689) (lf 8739121689)) (node (lf 63069) (lf 8175853064191012) (lf 63069) (lf 63069)) (lf 199973)))) (node (node (node (node (lf 69253) (lf 214325) (lf 69253) (lf 69253)) (node (lf 30783392389) (lf 8878439388961816) (lf 30783392389) (lf 30783392389)) (node (lf 25685227187) (lf 33873262656) (lf 25685227187) (lf 25685227187)) (node (lf 32815701) (lf 16377544470566) (lf 32815701) (lf 32815701))) (node (node (lf 27017945737) (lf 209257) (lf 27017945737) (lf 27017945737)) (node (lf 31590274699) (lf 8949358694788126) (lf 31590274699) (lf 31590274699)) (node (lf 17062194719) (lf 9638995040264) (lf 17062194719) (lf 17062194719)) (node (lf 64868007) (lf 8175856285416508) (lf 64868007) (lf 64868007))) (node (node (lf 6581132809) (lf 24201947180) (lf 6581132809) (lf 6581132809)) (node (lf 8737021457) (lf 14593515615276) (lf 8737021457) (lf 8737021457)) (node (lf 14114132551) (lf 11426238319628) (lf 14114132551) (lf 14114132551)) (lf 16808995381)) (node (node (lf 41758343) (lf 8947295231422480) (lf 41758343) (lf 41758343)) (node (lf 25414690453) (lf 26890768436) (lf 25414690453) (lf 25414690453)) (node (lf 28105609360) (lf 16787446984724) (lf 28105609360) (lf 28105609360)) (lf 34021431997))) (node (node (node (lf 5509637) (lf 209815) (lf 5509637) (lf 5509637)) (node (lf 24607805063) (lf 7472301445513240) (lf 24607805063) (lf 24607805063)) (node (lf 8809174868251802) (lf 17483234322508) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 6381115388755739682) (lf 12942094397482) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 44898955) (lf 199555) (lf 44898955) (lf 44898955)) (node (lf 6588484109) (lf 27690310686) (lf 6588484109) (lf 6588484109)) (node (lf 34275686047) (lf 8174062599686152) (lf 34275686047) (lf 34275686047)) (lf 16042568028328)) (node (node (lf 28089589389) (lf 17478143769646) (lf 28089589389) (lf 28089589389)) (node (lf 23802237072) (lf 6415948594047022) (lf 23802237072) (lf 23802237072)) (node (lf 15970888682692) (lf 16236615331852) (lf 15970888682692) (lf 15970888682692)) (lf 8883330578753716)) (node (node (lf 79387) (lf 17474107496464) (lf 79387) (lf 79387)) (node (lf 7664854567) (lf 25012237366) (lf 7664854567) (lf 7664854567)) (node (lf 16797136168132) (lf 6204153822991396) (lf 16797136168132) (lf 16797136168132)) (lf 129729))) (node (node (node (lf 6907426824589445) (lf 215373) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14107824679) (lf 6133646834028574) (lf 14107824679) (lf 14107824679)) (node (lf 16017965) (lf 34157427836) (lf 16017965) (lf 16017965)) (node (lf 117349) (lf 16241447170096) (lf 117349) (lf 117349))) (node (node (lf 19364385924) (lf 13420736819216) (lf 19364385924) (lf 19364385924)) (node (lf 14911036943) (lf 23397948456) (lf 14911036943) (lf 14911036943)) (node (lf 17070649) (lf 6697143594672136) (lf 17070649) (lf 17070649)) (lf 61707947)) (node (node (lf 47000211) (lf 17343529416762) (lf 47000211) (lf 47000211)) (node (lf 32664021683) (lf 25815449646) (lf 32664021683) (lf 32664021683)) (node (lf 5984022775292528652) (lf 8174200843947022) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 13237654830239800)) (node (node (lf 8138255) (lf 37787664) (lf 8138255) (lf 8138255)) (node (lf 8668436843023510) (lf 34139077686) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108183) (lf 13078728568868) (lf 108183) (lf 108183)) (lf 217369))) (node (node (node (lf 4757210232804084740) (lf 214359) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31319216807) (lf 17475986544670) (lf 31319216807) (lf 31319216807)) (node (lf 8740697647) (lf 28364533802) (lf 8740697647) (lf 8740697647)) (node (lf 62245573) (lf 6697973865543730) (lf 62245573) (lf 62245573))) (node (node (lf 23529857679) (lf 13426107645976) (lf 23529857679) (lf 23529857679)) (node (lf 23533014671) (lf 8740315387177000) (lf 23533014671) (lf 23533014671)) (node (lf 5840188786643076100) (lf 8176261622958088) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 17486886587598)) (node (node (lf 12389946041476) (lf 66160252) (lf 12389946041476) (lf 12389946041476)) (node (lf 15717393957) (lf 24474840116) (lf 15717393957) (lf 15717393957)) (node (lf 27836386959) (lf 11427312061460) (lf 27836386959) (lf 27836386959)) (lf 8954181570909370)) (node (node (lf 18979) (lf 7048439709847576) (lf 18979) (lf 18979)) (node (lf 16255314457) (lf 33871689786) (lf 16255314457) (lf 16255314457)) (node (lf 38427) (lf 6626366559638566) (lf 38427) (lf 38427)) (lf 208165)))) (node (node (node (node (lf 99973) (lf 214327) (lf 99973) (lf 99973)) (node (lf 8034428933981316) (lf 24199063576) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 33738290859) (lf 52467784) (lf 33738290859) (lf 33738290859)) (node (lf 64093) (lf 8316453383075878) (lf 64093) (lf 64093))) (node (node (lf 7047339141565572) (lf 210291) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16105366963338) (lf 8738527338591262) (lf 16105366963338) (lf 16105366963338)) (node (lf 25954186911) (lf 5850794512885768) (lf 25954186911) (lf 25954186911)) (node (lf 16267922985) (lf 8317006091683900) (lf 16267922985) (lf 16267922985))) (node (node (lf 4463113) (lf 99884) (lf 4463113) (lf 4463113)) (node (lf 5478632320136138768) (lf 17479744648236) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 14112033289) (lf 6626363069977612) (lf 14112033289) (lf 14112033289)) (lf 16807930421)) (node (node (lf 78361) (lf 6555170228419600) (lf 78361) (lf 78361)) (node (lf 32930883221) (lf 27696077876) (lf 32930883221) (lf 32930883221)) (node (lf 109267) (lf 8316450967156756) (lf 109267) (lf 109267)) (lf 13449173917023294))) (node (node (node (lf 18098693) (lf 220481) (lf 18098693) (lf 18098693)) (node (lf 8104385361822854) (lf 26883428376) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17070651) (lf 17350626701388) (lf 17070651) (lf 17070651)) (node (lf 117443) (lf 8175716430542890) (lf 117443) (lf 117443))) (node (node (lf 53288587) (lf 213919) (lf 53288587) (lf 53288587)) (node (lf 14642600461) (lf 8881051534403614) (lf 14642600461) (lf 14642600461)) (node (lf 34275679903) (lf 11425701448712) (lf 34275679903) (lf 34275679903)) (lf 28628523)) (node (node (lf 23794621065) (lf 47269428) (lf 23794621065) (lf 23794621065)) (node (lf 91699) (lf 8949223403317294) (lf 91699) (lf 91699)) (node (lf 15970888681608) (lf 8175712404011020) (lf 15970888681608) (lf 15970888681608)) (lf 31780407)) (node (node (lf 41760403) (lf 8738113142679568) (lf 41760403) (lf 41760403)) (node (lf 5588619149531696150) (lf 13218587115574) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 45651) (lf 8174478674646052) (lf 45651) (lf 45651)) (lf 203659))) (node (node (node (lf 10231303) (lf 213327) (lf 10231303) (lf 10231303)) (node (lf 14105727525) (lf 6766965536346142) (lf 14105727525) (lf 14105727525)) (node (lf 5696917197384345644) (lf 14523468636172) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 27576869) (lf 6909079831214128) (lf 27576869) (lf 27576869))) (node (node (lf 37033092) (lf 13426105548816) (lf 37033092) (lf 37033092)) (node (lf 5444222897855679502) (lf 8738116363905064) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 25954187953) (lf 8597099701624840) (lf 25954187953) (lf 25954187953)) (lf 12814616116631596)) (node (node (lf 13906453) (lf 51216448) (lf 13906453) (lf 13906453)) (node (lf 8527149196461202) (lf 17478134044718) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 14919441995) (lf 8175712672446478) (lf 14919441995) (lf 14919441995)) (lf 65399529)) (node (node (lf 25677346447) (lf 8740312165951504) (lf 25677346447) (lf 25677346447)) (node (lf 16255315509) (lf 25818595386) (lf 16255315509) (lf 16255315509)) (node (lf 33072712854) (lf 16377276035108) (lf 33072712854) (lf 33072712854)) (lf 215325))) (node (node (node (lf 4758337233298133510) (lf 212315) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 31317117577) (lf 6556683935967262) (lf 31317117577) (lf 31317117577)) (node (lf 8740695583) (lf 14527771484202) (lf 8740695583) (lf 8740695583)) (node (lf 60132005) (lf 8316592432643122) (lf 60132005) (lf 60132005))) (node (node (lf 27824823947) (lf 13216058474526) (lf 27824823947) (lf 27824823947)) (node (lf 32128196263) (lf 8883526777761832) (lf 32128196263) (lf 32128196263)) (node (lf 14595424355460) (lf 6202638773266444) (lf 14595424355460) (lf 14595424355460)) (lf 17486885526702)) (node (node (lf 14592727393412) (lf 17488621141116) (lf 14592727393412) (lf 14592727393412)) (node (lf 15719494197) (lf 6768205439726644) (lf 15719494197) (lf 15719494197)) (node (lf 14321487285390) (lf 6626364143719444) (lf 14321487285390) (lf 14321487285390)) (lf 13378667733375036)) (node (node (lf 84643) (lf 11977602127896) (lf 84643) (lf 84643)) (node (lf 5622748059043647512) (lf 8954172816291898) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 113355) (lf 6626778876502054) (lf 113355) (lf 113355)) (lf 208167)))) (node (node (node (node (lf 75403) (lf 205113) (lf 75403) (lf 75403)) (node (lf 7392742919) (lf 24467500056) (lf 7392742919) (lf 7392742919)) (node (lf 33738815147) (lf 8880644854684744) (lf 33738815147) (lf 33738815147)) (node (lf 48719) (lf 8319477040074790) (lf 48719) (lf 48719))) (node (node (lf 7048439728771716) (lf 203659) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14642600491) (lf 8738939655454750) (lf 14642600491) (lf 14642600491)) (node (lf 34276212407) (lf 6624850704607240) (lf 34276212407) (lf 34276212407)) (node (lf 6489412817325690920) (lf 8389848737566780) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 10884489741) (lf 13425308103726) (lf 10884489741) (lf 10884489741)) (node (lf 10700453750263824) (lf 33317492780) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 5912387942937561096) (lf 8385581687526412) (lf 5912387942937561096) (lf 5912387942937561096)) (lf 32947153589)) (node (node (lf 14955017) (lf 8877338803584016) (lf 14955017) (lf 14955017)) (node (lf 32930876053) (lf 8881054487193652) (lf 32930876053) (lf 32930876053)) (node (lf 109141) (lf 8601361919826964) (lf 109141) (lf 109141)) (lf 66973423))) (node (node (node (lf 43324037) (lf 206149) (lf 43324037) (lf 43324037)) (node (lf 6587436581) (lf 28494047256) (lf 6587436581) (lf 6587436581)) (node (lf 16793237045) (lf 34145369166) (lf 16793237045) (lf 16793237045)) (node (lf 118467) (lf 8316591358901290) (lf 118467) (lf 118467))) (node (node (lf 72205) (lf 210303) (lf 72205) (lf 72205)) (node (lf 14645746189) (lf 8883525435584542) (lf 14645746189) (lf 14645746189)) (node (lf 8950050333482142) (lf 8174200038640648) (lf 8950050333482142) (lf 8950050333482142)) (lf 62773995)) (node (node (lf 12114126772360) (lf 17343527843892) (lf 12114126772360) (lf 12114126772360)) (node (lf 7933290003) (lf 8738254608165934) (lf 7933290003) (lf 7933290003)) (node (lf 16108059722890) (lf 8319473550413836) (lf 16108059722890) (lf 16108059722890)) (lf 65400503)) (node (node (lf 49100427) (lf 8738250581634064) (lf 49100427) (lf 49100427)) (node (lf 24608853655) (lf 8738942876680246) (lf 24608853655) (lf 24608853655)) (node (lf 45591) (lf 6697147352768548) (lf 45591) (lf 45591)) (lf 198921))) (node (node (node (lf 52236935) (lf 211285) (lf 52236935) (lf 52236935)) (node (lf 7663276553) (lf 8948396622106654) (lf 7663276553) (lf 7663276553)) (node (lf 34007775925) (lf 14522665423892) (lf 34007775925) (lf 34007775925)) (node (lf 30722629) (lf 8386823469955120) (lf 30722629) (lf 30722629))) (node (node (lf 10611334667) (lf 51191824) (lf 10611334667) (lf 10611334667)) (node (lf 32124526251) (lf 7261197358891048) (lf 32124526251) (lf 32124526251)) (node (lf 25953925296) (lf 13074970472456) (lf 25953925296) (lf 25953925296)) (lf 66181866)) (node (node (lf 22309397) (lf 99916) (lf 22309397) (lf 22309397)) (node (lf 8202250803) (lf 33331671086) (lf 8202250803) (lf 8202250803)) (node (lf 6020121941324106766) (lf 5992633124538388) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 32831091)) (node (node (lf 25543126158) (lf 8883523556536336) (lf 25543126158) (lf 25543126158)) (node (lf 7664849433) (lf 14593515624506) (lf 7664849433) (lf 7664849433)) (node (lf 31765065) (lf 8175715625236516) (lf 31765065) (lf 31765065)) (lf 215327))) (node (node (node (lf 22722974343) (lf 197987) (lf 22722974343) (lf 22722974343)) (node (lf 8174891678910600) (lf 8738115021727774) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8471211567) (lf 16795916888106) (lf 8471211567) (lf 8471211567)) (node (lf 27577895) (lf 16243057784888) (lf 27577895) (lf 27577895))) (node (node (lf 6132957785691270) (lf 41453086) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8386960926004390) (lf 14592710305836) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 101959) (lf 5992632050796556) (lf 101959) (lf 101959)) (lf 65923827)) (node (node (lf 14429715) (lf 6132545443344400) (lf 14429715) (lf 14429715)) (node (lf 8201194005) (lf 8949636525487156) (lf 8201194005) (lf 8201194005)) (node (lf 107089) (lf 8315626333429780) (lf 107089) (lf 107089)) (lf 13378666925963324)) (node (node (lf 84517) (lf 13764315338776) (lf 84517) (lf 84517)) (node (lf 8471737907) (lf 17068231530560) (lf 8471737907) (lf 8471737907)) (node (lf 128723) (lf 8315628749348902) (lf 128723) (lf 128723)) (lf 208171))))) (node (node (node (node (node (lf 5639) (lf 197939) (lf 5639) (lf 5639)) (node (lf 5263726380768838660) (lf 17475181238296) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 5660817894048289818) (lf 8881056097806400) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 17209452237978) (lf 13491315437606) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 27017941637) (lf 199017) (lf 27017941637) (lf 27017941637)) (node (lf 5372024291182003210) (lf 24469072926) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 17062196767) (lf 16243057796668) (lf 17062196767) (lf 17062196767)) (node (lf 61197991) (lf 15969252575288) (lf 61197991) (lf 61197991))) (node (node (lf 2285640201) (lf 44123688) (lf 2285640201) (lf 2285640201)) (node (lf 6589012521) (lf 47737900) (lf 6589012521) (lf 6589012521)) (node (lf 8106588688450694) (lf 8174063136557068) (lf 8106588688450694) (lf 8106588688450694)) (lf 16271074869)) (node (node (lf 40185479) (lf 20438855696) (lf 40185479) (lf 40185479)) (node (lf 5552520258781471764) (lf 8738942608244788) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 28105872017) (lf 13076581085204) (lf 28105872017) (lf 28105872017)) (lf 66443997))) (node (node (node (lf 6836920372497540) (lf 219451) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 24607806119) (lf 8879264022688792) (lf 24607806119) (lf 24607806119)) (node (lf 8809175004832922) (lf 8883531072729160) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 52837) (lf 8315629286219818) (lf 52837) (lf 52837))) (node (node (lf 19682827) (lf 217465) (lf 19682827) (lf 19682827)) (node (lf 14645746219) (lf 14589757528094) (lf 14645746219) (lf 14645746219)) (node (lf 25684700831) (lf 11288262494216) (lf 25684700831) (lf 25684700831)) (lf 33481396905)) (node (node (lf 4902734445166467080) (lf 45696558) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 25950507665) (lf 66123820) (lf 25950507665) (lf 25950507665)) (node (lf 28104297097) (lf 8385994004389900) (lf 28104297097) (lf 28104297097)) (lf 8883537143515316)) (node (node (lf 20574709896) (lf 12388846819344) (lf 20574709896) (lf 20574709896)) (node (lf 16792832788628) (lf 8953897133076532) (lf 16792832788628) (lf 16792832788628)) (node (lf 6128983214008076308) (lf 6696460157996068) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 130753))) (node (node (node (lf 43330181) (lf 216393) (lf 43330181) (lf 43330181)) (node (lf 6587436553) (lf 8883524630278168) (lf 6587436553) (lf 6587436553)) (node (lf 16794286645) (lf 34146942036) (lf 16794286645) (lf 16794286645)) (node (lf 124611) (lf 13080339181616) (lf 124611) (lf 124611))) (node (node (lf 11803141) (lf 219519) (lf 11803141) (lf 11803141)) (node (lf 6589009423) (lf 6415535471877160) (lf 6589009423) (lf 6589009423)) (node (lf 17071673) (lf 6274931126460424) (lf 17071673) (lf 17071673)) (lf 62772939)) (node (node (lf 4938833749578622995) (lf 13426116558906) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 25146780339) (lf 8738529486074926) (lf 25146780339) (lf 25146780339)) (node (lf 14651005453) (lf 11289067800590) (lf 14651005453) (lf 14651005453)) (lf 127609)) (node (node (lf 16001549) (lf 8738937776406544) (lf 16001549) (lf 16001549)) (node (lf 16930540709014) (lf 28501911606) (lf 16930540709014) (lf 16930540709014)) (node (lf 6165082517612825622) (lf 8315765919867940) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 218385))) (node (node (node (lf 70153) (lf 221525) (lf 70153) (lf 70153)) (node (lf 22726658697) (lf 41441310) (lf 22726658697) (lf 22726658697)) (node (lf 33873296052) (lf 14523475451942) (lf 33873296052) (lf 33873296052)) (node (lf 61196997) (lf 12943168139314) (lf 61196997) (lf 61196997))) (node (node (lf 27821153931) (lf 13424497027096) (lf 27821153931) (lf 27821153931)) (node (lf 32128197295) (lf 44079144) (lf 32128197295) (lf 32128197295)) (node (lf 100933) (lf 8386818101245960) (lf 100933) (lf 100933)) (lf 17074802255)) (node (node (lf 28628560517) (lf 65095288) (lf 28628560517) (lf 28628560517)) (node (lf 8201201173) (lf 8954171205679150) (lf 8201201173) (lf 8201201173)) (node (lf 32132931271) (lf 8314801699702804) (lf 32132931271) (lf 32132931271)) (lf 66975419)) (node (node (lf 12817) (lf 6766277536267288) (lf 12817) (lf 12817)) (node (lf 16257413685) (lf 8740317803096122) (lf 16257413685) (lf 16257413685)) (node (lf 47643) (lf 8316590553594916) (lf 47643) (lf 47643)) (lf 202021)))) (node (node (node (node (lf 71301) (lf 219445) (lf 71301) (lf 71301)) (node (lf 12392097727620) (lf 8948808133663768) (lf 12392097727620) (lf 12392097727620)) (node (lf 25685227179) (lf 34141699136) (lf 25685227179) (lf 25685227179)) (node (lf 47701) (lf 16789862903846) (lf 47701) (lf 47701))) (node (node (lf 27022140041) (lf 200045) (lf 27022140041) (lf 27022140041)) (node (lf 12805221467274) (lf 6768202486936606) (lf 12805221467274) (lf 12805221467274)) (node (lf 17062190623) (lf 8172413332232200) (lf 17062190623) (lf 17062190623)) (node (lf 60657319) (lf 8316593774820412) (lf 60657319) (lf 60657319))) (node (node (lf 10876100105) (lf 24470383660) (lf 10876100105) (lf 10876100105)) (node (lf 8737020457) (lf 48788524) (lf 8737020457) (lf 8737020457)) (node (lf 14112034313) (lf 8174200575511564) (lf 14112034313) (lf 14112034313)) (lf 16271067733)) (node (node (lf 48053911) (lf 10877016226832) (lf 48053911) (lf 48053911)) (node (lf 32932981427) (lf 8739492364062772) (lf 32932981427) (lf 32932981427)) (node (lf 43603) (lf 6697969839011860) (lf 43603) (lf 43603)) (lf 8918858818762940))) (node (node (node (lf 9703941) (lf 211265) (lf 9703941) (lf 9703941)) (node (lf 31052357287) (lf 25809682456) (lf 31052357287) (lf 31052357287)) (node (lf 96829) (lf 65073228) (lf 96829) (lf 96829)) (node (lf 118501) (lf 15965762908202) (lf 118501) (lf 118501))) (node (node (lf 53287563) (lf 201607) (lf 53287563) (lf 53287563)) (node (lf 14642600485) (lf 8880639217540126) (lf 14642600485) (lf 14642600485)) (node (lf 25683648159) (lf 8314800089090056) (lf 25683648159) (lf 25683648159)) (lf 17073763356840)) (node (node (lf 23794622089) (lf 17480965225518) (lf 23794622089) (lf 23794622089)) (node (lf 25816292496) (lf 6556686083450926) (lf 25816292496) (lf 25816292496)) (node (lf 14320680929416) (lf 16374054809612) (lf 14320680929416) (lf 14320680929416)) (lf 8883537139837108)) (node (node (lf 15899) (lf 23391656976) (lf 15899) (lf 15899)) (node (lf 8470687271) (lf 8738530559816758) (lf 8470687271) (lf 8470687271)) (node (lf 15146928408724) (lf 11704337454116) (lf 15146928408724) (lf 15146928408724)) (lf 127681))) (node (node (node (lf 69127) (lf 216397) (lf 69127) (lf 69127)) (node (lf 14103629321) (lf 6344753068134430) (lf 14103629321) (lf 14103629321)) (node (lf 16793233965) (lf 8954181137791096) (lf 16793233965) (lf 16793233965)) (node (lf 28627557) (lf 16378886647856) (lf 28627557) (lf 28627557))) (node (node (lf 19364385924) (lf 12528860032016) (lf 19364385924) (lf 19364385924)) (node (lf 6319525391) (lf 8948810281147432) (lf 6319525391) (lf 6319525391)) (node (lf 17070641) (lf 6908249828777992) (lf 17070641) (lf 17070641)) (lf 16805844557)) (node (node (lf 7400970914441363) (lf 50364451) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25146779283) (lf 26889195566) (lf 25146779283) (lf 25146779283)) (node (lf 5984586550283113484) (lf 6626363338413070) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 13237654830231608)) (node (node (lf 16530967) (lf 17474107512848) (lf 16530967) (lf 16530967)) (node (lf 8739122741) (lf 8883528656810038) (lf 8739122741) (lf 8739122741)) (node (lf 126663) (lf 14315683868708) (lf 126663) (lf 126663)) (lf 218393))) (node (node (node (lf 4758336132710927364) (lf 217431) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 31317118601) (lf 23395327006) (lf 31317118601) (lf 31317118601)) (node (lf 8740697631) (lf 14525087119402) (lf 8740697631) (lf 8740697631)) (node (lf 62245541) (lf 8175717504284722) (lf 62245541) (lf 62245541))) (node (node (lf 27824824975) (lf 42807320) (lf 27824824975) (lf 27824824975)) (node (lf 32123999911) (lf 33330098216) (lf 32123999911) (lf 32123999911)) (node (lf 5840189336398889988) (lf 8319473013542920) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 17486886587566)) (node (node (lf 14588969297028) (lf 66668158) (lf 14588969297028) (lf 14588969297028)) (node (lf 15717393941) (lf 8738255413472308) (lf 15717393941) (lf 15717393941)) (node (lf 32132404879) (lf 6626089265810452) (lf 32132404879) (lf 32132404879)) (lf 129661)) (node (node (lf 20003) (lf 11565293129752) (lf 20003) (lf 20003)) (node (lf 16257413673) (lf 34140126266) (lf 16257413673) (lf 16257413673)) (node (lf 63003) (lf 8174478943081510) (lf 63003) (lf 63003)) (lf 197927)))) (node (node (node (node (lf 71303) (lf 219447) (lf 71303) (lf 71303)) (node (lf 15692243223684) (lf 8738114216421400) (lf 15692243223684) (lf 15692243223684)) (node (lf 25684698795) (lf 17069305272392) (lf 25684698795) (lf 25684698795)) (node (lf 113365) (lf 8386822127777830) (lf 113365) (lf 113365))) (node (node (lf 7048438653193348) (lf 199029) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 6588487205) (lf 8949633572697118) (lf 6588487205) (lf 6588487205)) (node (lf 34276212411) (lf 5991532002289672) (lf 34276212411) (lf 34276212411)) (node (lf 16267907625) (lf 8387374836385852) (lf 16267907625) (lf 16267907625))) (node (node (lf 6581131785) (lf 33328787500) (lf 6581131785) (lf 6581131785)) (node (lf 10700453750265896) (lf 50364460) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 14114132489) (lf 6696731814679564) (lf 14114132489) (lf 14114132489)) (lf 6705727369736931380)) (node (node (lf 6564361) (lf 6766276462525456) (lf 6564361) (lf 6564361)) (node (lf 25414683285) (lf 8739904680926260) (lf 25414683285) (lf 25414683285)) (node (lf 108227) (lf 8386819711858708) (lf 108227) (lf 108227)) (lf 13449173914926142))) (node (node (node (lf 18106885) (lf 222127) (lf 18106885) (lf 18106885)) (node (lf 8104935117636742) (lf 39884824) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 16794286651) (lf 28508203086) (lf 16794286651) (lf 16794286651)) (node (lf 117411) (lf 8316453919946794) (lf 117411) (lf 117411))) (node (node (lf 44906123) (lf 215421) (lf 44906123) (lf 44906123)) (node (lf 8199096845) (lf 33327476766) (lf 8199096845) (lf 8199096845)) (node (lf 8950050334534830) (lf 6626087655197704) (lf 8950050334534830) (lf 8950050334534830)) (lf 29152811)) (node (node (lf 28089588361) (lf 51210292) (lf 28089588361) (lf 28089588361)) (node (lf 7933291059) (lf 6556823522405422) (lf 7933291059) (lf 7933291059)) (node (lf 104011) (lf 8316449893414924) (lf 104011) (lf 104011)) (lf 33353271)) (node (node (lf 41760395) (lf 8878850632083472) (lf 41760395) (lf 41760395)) (node (lf 5588619561984085014) (lf 7261199237939254) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 48729) (lf 8315216164049956) (lf 48729) (lf 48729)) (lf 205711))) (node (node (node (lf 37556871) (lf 215375) (lf 37556871) (lf 37556871)) (node (lf 7661177353) (lf 11566098436126) (lf 7661177353) (lf 7661177353)) (node (lf 25953662645) (lf 16246153205772) (lf 25953662645) (lf 25953662645)) (node (lf 30726757) (lf 7331292299425840) (lf 30726757) (lf 30726757))) (node (node (lf 37821060) (lf 37766672) (lf 37821060) (lf 37821060)) (node (lf 23802500775) (lf 8949360036965416) (lf 23802500775) (lf 23802500775)) (node (lf 50691773) (lf 12250335175688) (lf 50691773) (lf 50691773)) (lf 33885115620)) (node (node (lf 22295061) (lf 17068242825280) (lf 22295061) (lf 22295061)) (node (lf 8527424074368146) (lf 27694505006) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 14919441935) (lf 8316450161850382) (lf 14919441935) (lf 14919441935)) (lf 33484826856)) (node (node (lf 21381065870) (lf 33323806736) (lf 21381065870) (lf 21381065870)) (node (lf 8739122729) (lf 8879680902955066) (lf 8739122729) (lf 8739122729)) (node (lf 23374409) (lf 16789594468388) (lf 23374409) (lf 23374409)) (lf 217373))) (node (node (node (lf 4758337233298133508) (lf 218459) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 31319216777) (lf 6767790170073118) (lf 31319216777) (lf 31319216777)) (node (lf 17062723127) (lf 15971283161130) (lf 17062723127) (lf 17062723127)) (node (lf 8601235784829092) (lf 13081949796408) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 23529856647) (lf 13426109218846) (lf 23529856647) (lf 23529856647)) (node (lf 32123997839) (lf 45636652) (lf 32123997839) (lf 32123997839)) (node (lf 15694935983236) (lf 6624851241478156) (lf 15694935983236) (lf 15694935983236)) (lf 30729779)) (node (node (lf 14592728181380) (lf 5569595485728784) (lf 14592728181380) (lf 14592728181380)) (node (lf 7664323093) (lf 25011713076) (lf 7664323093) (lf 7664323093)) (node (lf 16383207117966) (lf 8315214016566292) (lf 16383207117966) (lf 16383207117966)) (lf 13378667733366844)) (node (node (lf 85667) (lf 12389920561176) (lf 85667) (lf 85667)) (node (lf 5624718865320142888) (lf 26893914176) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 128733) (lf 6697147621204006) (lf 128733) (lf 128733)) (lf 197931)))) (node (node (node (node (lf 83595) (lf 208185) (lf 83595) (lf 83595)) (node (lf 5298136284355380230) (lf 8738251655375896) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25145726619) (lf 28506630216) (lf 25145726619) (lf 25145726619)) (node (lf 65119) (lf 8389845784776742) (lf 65119) (lf 65119))) (node (node (lf 71179) (lf 211321) (lf 71179) (lf 71179)) (node (lf 8199099941) (lf 8879677144858654) (lf 8199099941) (lf 8199099941)) (node (lf 25954180767) (lf 8313700577454088) (lf 25954180767) (lf 25954180767)) (node (lf 12674634408824872) (lf 8390123615475772) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 12853769) (lf 13770113454126) (lf 12853769) (lf 12853769)) (node (lf 10700453749739536) (lf 54041644) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 5912387943877872648) (lf 12113433092108) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 33484548789)) (node (node (lf 5047131659050690568) (lf 8947707548285968) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 12943601780884) (lf 33333243956) (lf 12943601780884) (lf 12943601780884)) (node (lf 15725791765) (lf 5992772710976548) (lf 15725791765) (lf 15725791765)) (lf 66969279))) (node (node (node (lf 51712645) (lf 209221) (lf 51712645) (lf 51712645)) (node (lf 7661178405) (lf 8740313239693336) (lf 7661178405) (lf 7661178405)) (node (lf 16021037) (lf 8883531878035534) (lf 16021037) (lf 16021037)) (node (lf 118435) (lf 8601227433662506) (lf 118435) (lf 118435))) (node (node (lf 20191755) (lf 211867) (lf 20191755) (lf 20191755)) (node (lf 89647) (lf 8953894180286494) (lf 89647) (lf 89647)) (node (lf 8949980942916766) (lf 8314937528044552) (lf 8949980942916766) (lf 8949980942916766)) (lf 65919723)) (node (node (lf 14317311564940) (lf 13218609922102) (lf 14317311564940) (lf 14317311564940)) (node (lf 15450533427) (lf 8878992097569838) (lf 15450533427) (lf 15450533427)) (node (lf 14649955909) (lf 8389842295115788) (lf 14649955909) (lf 14649955909)) (lf 64874167)) (node (node (lf 12803069781130) (lf 25002275856) (lf 12803069781130) (lf 12803069781130)) (node (lf 25683644055) (lf 8950049110786102) (lf 25683644055) (lf 25683644055)) (node (lf 42567) (lf 8174890991509540) (lf 42567) (lf 42567)) (lf 200969))) (node (node (node (lf 43851399) (lf 212309) (lf 43851399) (lf 43851399)) (node (lf 14107828777) (lf 12390725867550) (lf 14107828777) (lf 14107828777)) (node (lf 25819444404) (lf 14522669618212) (lf 25819444404) (lf 25819444404)) (node (lf 30722597) (lf 8597929704060976) (lf 30722597) (lf 30722597))) (node (node (lf 10611334663) (lf 17064345530384) (lf 10611334663) (lf 10611334663)) (node (lf 25682075303) (lf 25813876776) (lf 25682075303) (lf 25682075303)) (node (lf 35395) (lf 15961199505416) (lf 35395) (lf 35395)) (lf 33885115620)) (node (node (lf 24333593235) (lf 54101582) (lf 24333593235) (lf 24333593235)) (node (lf 7664330277) (lf 33868544046) (lf 7664330277) (lf 7664330277)) (node (lf 6020685853485732878) (lf 6203739358644244) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 32831035)) (node (node (lf 13078081645710) (lf 8953892301238288) (lf 13078081645710) (lf 13078081645710)) (node (lf 16255315497) (lf 48797754) (lf 16255315497) (lf 16255315497)) (node (lf 23368217) (lf 8316453114640420) (lf 23368217) (lf 23368217)) (lf 217375))) (node (node (node (lf 20573393541) (lf 202083) (lf 20573393541) (lf 20573393541)) (node (lf 15966585310344) (lf 8878852511131678) (lf 15966585310344) (lf 15966585310344)) (node (lf 8471211551) (lf 14523746509872) (lf 8471211551) (lf 8471211551)) (node (lf 29150759) (lf 16380497262648) (lf 29150759) (lf 29150759))) (node (node (lf 7259957204161670) (lf 51199006) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8385998717799566) (lf 47212588) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 20746823) (lf 6203738284902412) (lf 20746823) (lf 20746823)) (lf 64349875)) (node (node (lf 14433815) (lf 6343651677450256) (lf 14433815) (lf 14433815)) (node (lf 15719492133) (lf 7050092735397940) (lf 15719492133) (lf 15719492133)) (node (lf 10892384841) (lf 12251945788436) (lf 10892384841) (lf 10892384841)) (lf 66451181)) (node (node (lf 7125357093) (lf 20421040152) (lf 7125357093) (lf 7125357093)) (node (lf 8471737899) (lf 17343110486080) (lf 8471737899) (lf 8471737899)) (node (lf 108187) (lf 8597103728156710) (lf 108187) (lf 108187)) (lf 216367))))) (node (node (node (node (node (lf 9735) (lf 205107) (lf 9735) (lf 9735)) (node (lf 24337795717) (lf 6415533324393496) (lf 24337795717) (lf 24337795717)) (node (lf 5660817756472759322) (lf 8951424842508352) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 113245) (lf 15965226037286) (lf 113245) (lf 113245))) (node (node (lf 27022135941) (lf 201065) (lf 27022135941) (lf 27022135941)) (node (lf 25144678027) (lf 8738252460682270) (lf 25144678027) (lf 25144678027)) (node (lf 8470158879) (lf 5779876012365832) (lf 8470158879) (lf 8470158879)) (node (lf 62770887) (lf 16248963387448) (lf 62770887) (lf 62770887))) (node (node (lf 6581132813) (lf 51204136) (lf 6581132813) (lf 6581132813)) (node (lf 8737021485) (lf 17066889341996) (lf 8737021485) (lf 8737021485)) (node (lf 102985) (lf 8314800625960972) (lf 102985) (lf 102985)) (lf 16807945781)) (node (node (lf 48050839) (lf 8736188997316624) (lf 48050839) (lf 48050839)) (node (lf 5552520258781464596) (lf 8879680097648692) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 54894225) (lf 16237689073684) (lf 54894225) (lf 54894225)) (lf 66443965))) (node (node (node (lf 68101) (lf 220475) (lf 68101) (lf 68101)) (node (lf 24606232199) (lf 8949632767390744) (lf 24606232199) (lf 24606232199)) (node (lf 8809175004828826) (lf 8954174695340104) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 51779) (lf 6626916852327466) (lf 51779) (lf 51779))) (node (node (lf 37558923) (lf 219513) (lf 37558923) (lf 37558923)) (node (lf 14641550861) (lf 41457694) (lf 14641550861) (lf 14641550861)) (node (lf 34275686071) (lf 6625950216243208) (lf 34275686071) (lf 34275686071)) (lf 17073763371208)) (node (node (lf 19499129481) (lf 51207214) (lf 19499129481) (lf 19499129481)) (node (lf 13217941770384) (lf 66649132) (lf 13217941770384) (lf 13217941770384)) (node (lf 31325522569) (lf 12938067865612) (lf 31325522569) (lf 31325522569)) (lf 8883537143507124)) (node (node (lf 40184968) (lf 37771280) (lf 40184968) (lf 40184968)) (node (lf 93751) (lf 8954172010985524) (lf 93751) (lf 93751)) (node (lf 29718055573) (lf 8174203796737060) (lf 29718055573) (lf 29718055573)) (lf 129785))) (node (node (node (lf 51718789) (lf 211277) (lf 51718789) (lf 51718789)) (node (lf 14105727527) (lf 8953893374980120) (lf 14105727527) (lf 14105727527)) (node (lf 17070637) (lf 33887942776) (lf 17070637) (lf 17070637)) (node (lf 124579) (lf 13492657614896) (lf 124579) (lf 124579))) (node (node (lf 20191749) (lf 221567) (lf 20191749) (lf 20191749)) (node (lf 14911036967) (lf 6556272961281064) (lf 14911036967) (lf 14911036967)) (node (lf 17071665) (lf 12112896221192) (lf 17071665) (lf 17071665)) (lf 62772907)) (node (node (lf 39660179) (lf 48842298) (lf 39660179) (lf 39660179)) (node (lf 24609384083) (lf 8879266975478830) (lf 24609384083) (lf 24609384083)) (node (lf 14649952781) (lf 8174063404992526) (lf 14649952781) (lf 14649952781)) (lf 16271069753)) (node (node (lf 9998691924977676) (lf 8950044010512400) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 16929599868054) (lf 33333768246) (lf 16929599868054) (lf 16929599868054)) (node (lf 108231) (lf 8597240898675748) (lf 108231) (lf 108231)) (lf 214291))) (node (node (node (lf 9804456457) (lf 210263) (lf 9804456457) (lf 9804456457)) (node (lf 31317118629) (lf 17063668111390) (lf 31317118629) (lf 31317118629)) (node (lf 97855) (lf 14523476500522) (lf 97855) (lf 97855)) (node (lf 61196965) (lf 16241715605554) (lf 61196965) (lf 61196965))) (node (node (lf 21378702983) (lf 13424765463576) (lf 21378702983) (lf 21378702983)) (node (lf 32124526223) (lf 27692932136) (lf 32124526223) (lf 32124526223)) (node (lf 11428729413) (lf 8175849306094600) (lf 11428729413) (lf 11428729413)) (lf 17074789935)) (node (node (lf 28635902613) (lf 65111672) (lf 28635902613) (lf 28635902613)) (node (lf 15719492147) (lf 6556824327711796) (lf 15719492147) (lf 15719492147)) (node (lf 28105870991) (lf 8596276678510612) (lf 28105870991) (lf 28105870991)) (lf 65922747)) (node (node (lf 33305) (lf 21246262296) (lf 33305) (lf 33305)) (node (lf 7664325145) (lf 8951424037201978) (lf 7664325145) (lf 7664325145)) (node (lf 63059) (lf 8319476771639332) (lf 63059) (lf 63059)) (lf 204069)))) (node (node (node (node (lf 75397) (lf 210231) (lf 75397) (lf 75397)) (node (lf 15692244011682) (lf 6767789364766744) (lf 15692244011682) (lf 15692244011682)) (node (lf 25416263339) (lf 8883529998987328) (lf 25416263339) (lf 25416263339)) (node (lf 32815693) (lf 6909078489036838) (lf 32815693) (lf 32815693))) (node (node (lf 27022144137) (lf 205711) (lf 27022144137) (lf 27022144137)) (node (lf 16105367754402) (lf 7260783699850270) (lf 16105367754402) (lf 16105367754402)) (node (lf 25954186935) (lf 8313150821636104) (lf 25954186935) (lf 25954186935)) (node (lf 119401) (lf 8386962519522364) (lf 119401) (lf 119401))) (node (node (lf 12853775) (lf 25007256620) (lf 12853775) (lf 12853775)) (node (lf 8737020433) (lf 17067426214956) (lf 8737020433) (lf 8737020433)) (node (lf 14114132549) (lf 6204150601765900) (lf 14114132549) (lf 14114132549)) (lf 16271059509)) (node (node (lf 48049799) (lf 6344063994313744) (lf 48049799) (lf 48049799)) (node (lf 24340417173) (lf 47224884) (lf 24340417173) (lf 24340417173)) (node (lf 58963) (lf 6909076073117716) (lf 58963) (lf 58963)) (lf 130687))) (node (node (node (lf 18092549) (lf 213313) (lf 18092549) (lf 18092549)) (node (lf 6415535501558918) (lf 8738938850148376) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8740173365) (lf 66123852) (lf 8740173365) (lf 8740173365)) (node (lf 120549) (lf 16240641863722) (lf 120549) (lf 120549))) (node (node (lf 40705675) (lf 211325) (lf 40705675) (lf 40705675)) (node (lf 8200149517) (lf 28495620126) (lf 8200149517) (lf 8200149517)) (node (lf 34275684015) (lf 6203875186985992) (lf 34275684015) (lf 34275684015)) (lf 17073762832552)) (node (node (lf 28089589385) (lf 13218341486644) (lf 28089589385) (lf 28089589385)) (node (lf 13217941770384) (lf 24204830766) (lf 13217941770384) (lf 13217941770384)) (node (lf 15969948371080) (lf 6697968765270028) (lf 15969948371080) (lf 15969948371080)) (lf 126583)) (node (node (lf 30235) (lf 8948807059921936) (lf 30235) (lf 30235)) (node (lf 8470160935) (lf 8879268049220662) (lf 8470160935) (lf 8470160935)) (node (lf 16797136168084) (lf 6626366291203108) (lf 16797136168084) (lf 16797136168084)) (lf 34157490368))) (node (node (node (lf 3936775) (lf 218445) (lf 3936775) (lf 3936775)) (node (lf 7663276581) (lf 6415121812836382) (lf 7663276581) (lf 7663276581)) (node (lf 32799285) (lf 14522662278152) (lf 32799285) (lf 32799285)) (node (lf 30724709) (lf 16791205081136) (lf 30724709) (lf 30724709))) (node (node (lf 19364385924) (lf 13425300239376) (lf 19364385924) (lf 19364385924)) (node (lf 14910510607) (lf 7049266491058216) (lf 14910510607) (lf 14910510607)) (node (lf 17068593) (lf 8174887233413128) (lf 17068593) (lf 17068593)) (lf 16805841485)) (node (node (lf 76309) (lf 50415168) (lf 76309) (lf 76309)) (node (lf 32664022707) (lf 8880229048160302) (lf 32664022707) (lf 32664022707)) (node (lf 5984586549879670796) (lf 6626775655276558) (lf 5984586549879670796) (lf 5984586549879670796)) (lf 13237654827085880)) (node (node (lf 16530959) (lf 27686640656) (lf 16530959) (lf 16530959)) (node (lf 7664855593) (lf 8953897401511990) (lf 7664855593) (lf 7664855593)) (node (lf 102039) (lf 15964957601828) (lf 102039) (lf 102039)) (lf 211229))) (node (node (node (lf 4758337232222555140) (lf 218455) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 23800924809) (lf 8737702704864286) (lf 23800924809) (lf 23800924809)) (node (lf 17062723131) (lf 14525355555882) (lf 17062723131) (lf 17062723131)) (node (lf 64342725) (lf 8316454993688626) (lf 64342725) (lf 64342725))) (node (node (lf 27829019279) (lf 51195928) (lf 27829019279) (lf 27829019279)) (node (lf 32128196267) (lf 33866971176) (lf 32128196267) (lf 32128196267)) (node (lf 28641168005) (lf 8389841758244872) (lf 28641168005) (lf 28641168005)) (lf 16455422287022)) (node (node (lf 14592728181394) (lf 66684542) (lf 14592728181394) (lf 14592728181394)) (node (lf 8202250789) (lf 8878992902876212) (lf 8202250789) (lf 8202250789)) (node (lf 32132402831) (lf 6204151675507732) (lf 32132402831) (lf 32132402831)) (lf 16807942717)) (node (node (lf 22051) (lf 7470652178059288) (lf 22051) (lf 22051)) (node (lf 16257413657) (lf 8883529193680954) (lf 16257413657) (lf 16257413657)) (node (lf 6237280849675981850) (lf 6274935152992294) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 202023)))) (node (node (node (node (lf 75399) (lf 220471) (lf 75399) (lf 75399)) (node (lf 85543) (lf 8878851705825304) (lf 85543) (lf 85543)) (node (lf 25684698779) (lf 17344184227912) (lf 25684698779) (lf 25684698779)) (node (lf 129757) (lf 8597928361883686) (lf 129757) (lf 129757))) (node (node (lf 7048439726935172) (lf 205173) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8200149547) (lf 13215365890078) (lf 8200149547) (lf 8200149547)) (node (lf 25954184879) (lf 6202638236395528) (lf 25954184879) (lf 25954184879)) (node (lf 12674634408839208) (lf 8388199470112828) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 10876099081) (lf 33337176108) (lf 10876099081) (lf 10876099081)) (node (lf 10699422554935312) (lf 52465708) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 5912387943877872708) (lf 8174475453420556) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 6705586425683814452)) (node (node (lf 14955029) (lf 21244165136) (lf 14955029) (lf 14955029)) (node (lf 32932981413) (lf 28501387316) (lf 32932981413) (lf 32932981413)) (node (lf 124627) (lf 8597925945964564) (lf 124627) (lf 124627)) (lf 13449173378055230))) (node (node (node (lf 37032581) (lf 200005) (lf 37032581) (lf 37032581)) (node (lf 8104935922943110) (lf 17475181254680) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8202775085) (lf 33340059726) (lf 8202775085) (lf 8202775085)) (node (lf 120551) (lf 8386822664648746) (lf 120551) (lf 120551))) (node (node (lf 53302923) (lf 219517) (lf 53302923) (lf 53302923)) (node (lf 14645746213) (lf 33864349726) (lf 14645746213) (lf 14645746213)) (node (lf 8950050334534814) (lf 6696456399899656) (lf 8950050334534814) (lf 8950050334534814)) (lf 32298539)) (node (node (lf 28097979021) (lf 17066632212532) (lf 28097979021) (lf 28097979021)) (node (lf 7395894803) (lf 7471617203530798) (lf 7395894803) (lf 7395894803)) (node (lf 20748875) (lf 8386818638116876) (lf 20748875) (lf 20748875)) (lf 66974455)) (node (node (lf 49102491) (lf 8949219376785424) (lf 49102491) (lf 49102491)) (node (lf 5588619561848556566) (lf 7472305472045110) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 45639) (lf 12116654317604) (lf 45639) (lf 45639)) (lf 206083))) (node (node (node (lf 39654023) (lf 216399) (lf 39654023) (lf 39654023)) (node (lf 14107824677) (lf 7259546749259806) (lf 14107824677) (lf 14107824677)) (node (lf 34007775931) (lf 14522663851022) (lf 34007775931) (lf 34007775931)) (node (lf 28625477) (lf 8175717235849264) (lf 28625477) (lf 28625477))) (node (node (lf 73231) (lf 42803216) (lf 73231) (lf 73231)) (node (lf 25682075307) (lf 25008567336) (lf 25682075307) (lf 25682075307)) (node (lf 50691761) (lf 6626912288924680) (lf 50691761) (lf 50691761)) (lf 33885115620)) (node (node (lf 11422413333) (lf 17343120734272) (lf 11422413333) (lf 11422413333)) (node (lf 8527424342803602) (lf 8951010109725742) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 14918915655) (lf 8386818906552334) (lf 14918915655) (lf 14918915655)) (lf 128635)) (node (node (lf 25543128214) (lf 33860679696) (lf 25543128214) (lf 25543128214)) (node (lf 8739122713) (lf 8950049647657018) (lf 8739122713) (lf 8739122713)) (node (lf 31765077) (lf 6697971986495524) (lf 31765077) (lf 31765077)) (lf 218397))) (node (node (node (lf 20573393543) (lf 207763) (lf 20573393543) (lf 20573393543)) (node (lf 12117354301576) (lf 7471477617092638) (lf 12117354301576) (lf 12117354301576)) (node (lf 17062723119) (lf 16246161070122) (lf 17062723119) (lf 17062723119)) (node (lf 118375) (lf 13494268229688) (lf 118375) (lf 118375))) (node (node (lf 27824823943) (lf 41436702) (lf 27824823943) (lf 27824823943)) (node (lf 32128196239) (lf 12531118139436) (lf 32128196239) (lf 32128196239)) (node (lf 8036632260609156) (lf 8313701114325004) (lf 8036632260609156) (lf 8036632260609156)) (lf 6669628066400871474)) (node (node (lf 77335) (lf 5921439209238544) (lf 77335) (lf 77335)) (node (lf 15718443557) (lf 8738530291381300) (lf 15718443557) (lf 15718443557)) (node (lf 16383207115918) (lf 12114506833940) (lf 16383207115918) (lf 16383207115918)) (lf 13378667731269692)) (node (node (lf 87715) (lf 12527360038936) (lf 87715) (lf 87715)) (node (lf 5624718865319612440) (lf 8739493974675520) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 113307) (lf 6908253855309862) (lf 113307) (lf 113307)) (lf 199979)))) (node (node (node (node (lf 99979) (lf 210235) (lf 99979) (lf 99979)) (node (lf 5299825684777029154) (lf 8878989144779800) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 33737762475) (lf 33338486856) (lf 33737762475) (lf 33737762475)) (node (lf 48671) (lf 12117459623978) (lf 48671) (lf 48671))) (node (node (lf 3938827) (lf 213369) (lf 3938827) (lf 3938827)) (node (lf 6051088909) (lf 8950045889560606) (lf 6051088909) (lf 6051088909)) (node (lf 34276212399) (lf 5851894024521736) (lf 34276212399) (lf 34276212399)) (node (lf 12674634408300584) (lf 8601229849581628) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 21242377) (lf 26218108974) (lf 21242377) (lf 21242377)) (node (lf 25950510761) (lf 55617580) (lf 25950510761) (lf 25950510761)) (node (lf 27030030985) (lf 6626775386841100) (lf 27030030985) (lf 27030030985)) (lf 34021419701)) (node (node (lf 20574972553) (lf 6415119933788176) (lf 20574972553) (lf 20574972553)) (node (lf 16792832795812) (lf 33870116916) (lf 16792832795812) (lf 16792832795812)) (node (lf 6128983214411523140) (lf 6203878945082404) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 17557085609150))) (node (node (node (lf 39131781) (lf 211273) (lf 39131781) (lf 39131781)) (node (lf 5513169417) (lf 33325903896) (lf 5513169417) (lf 5513169417)) (node (lf 16793237037) (lf 8954175500646478) (lf 16793237037) (lf 16793237037)) (node (lf 124651) (lf 12255703884848) (lf 124651) (lf 124651))) (node (node (lf 11805197) (lf 213375) (lf 11805197) (lf 11805197)) (node (lf 6589011495) (lf 8954169058195486) (lf 6589011495) (lf 6589011495)) (node (lf 98881) (lf 8596412506852360) (lf 98881) (lf 98881)) (lf 62248651)) (node (node (lf 14317311564936) (lf 47793718) (lf 14317311564936) (lf 14317311564936)) (node (lf 5516420955310679586) (lf 8949360842271790) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 10354461197) (lf 8390117173024780) (lf 10354461197) (lf 10354461197)) (lf 66973367)) (node (node (lf 10765) (lf 8738525459543056) (lf 10765) (lf 10765)) (node (lf 33201942183) (lf 26891292726) (lf 33201942183) (lf 33201942183)) (node (lf 61011) (lf 8315628480913444) (lf 61011) (lf 61011)) (lf 204041))) (node (node (node (lf 52240007) (lf 214357) (lf 52240007) (lf 52240007)) (node (lf 14105727497) (lf 12803044300830) (lf 14105727497) (lf 14105727497)) (node (lf 17343127581876) (lf 28362960932) (lf 17343127581876) (lf 17343127581876)) (node (lf 26511909) (lf 8316592164207664) (lf 26511909) (lf 26511909))) (node (node (lf 10615537167) (lf 17068640497680) (lf 10615537167) (lf 10615537167)) (node (lf 23802498703) (lf 13766463885352) (lf 23802498703) (lf 23802498703)) (node (lf 101059) (lf 16236078460936) (lf 101059) (lf 101059)) (lf 66181860)) (node (node (lf 28628560531) (lf 55658068) (lf 28628560531) (lf 28628560531)) (node (lf 7664330261) (lf 34136980526) (lf 7664330261) (lf 7664330261)) (node (lf 6020685853485730830) (lf 6274108103346196) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 33355371)) (node (node (lf 15897) (lf 8954167179147280) (lf 15897) (lf 15897)) (node (lf 16255315481) (lf 17479744657466) (lf 16255315481) (lf 16255315481)) (node (lf 31765017) (lf 8386821859342372) (lf 31765017) (lf 31765017)) (lf 218399))) (node (node (node (lf 22720877189) (lf 204131) (lf 22720877189) (lf 22720877189)) (node (lf 15966585309320) (lf 8949221255833630) (lf 15966585309320) (lf 15966585309320)) (node (lf 17062196791) (lf 28366106672) (lf 17062196791) (lf 17062196791)) (node (lf 62771943) (lf 16792815695928) (lf 62771943) (lf 62771943))) (node (node (lf 7259959083474570) (lf 17475986540062) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8386960926004366) (lf 17066620905516) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 27038279) (lf 11288799365132) (lf 27038279) (lf 27038279)) (lf 8813030826419378)) (node (node (lf 14429703) (lf 6414020422152208) (lf 14429703) (lf 14429703)) (node (lf 15719492117) (lf 13218318680116) (lf 15719492117) (lf 15719492117)) (node (lf 10892384785) (lf 6626913899537428) (lf 10892384785) (lf 10892384785)) (lf 66451133)) (node (node (lf 5262036981152760836) (lf 14176633772056) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8202774059) (lf 27699223616) (lf 8202774059) (lf 8202774059)) (node (lf 128715) (lf 12254361707558) (lf 128715) (lf 128715)) (lf 198961))))) (node (node (node (node (node (lf 4650039322884967428) (lf 212277) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 30783394469) (lf 23393754136) (lf 30783394469) (lf 30783394469)) (node (lf 5660817893911712794) (lf 33336389696) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 24422989) (lf 16240104992806) (lf 24422989) (lf 24422989))) (node (node (lf 22722978441) (lf 207209) (lf 22722978441) (lf 22722978441)) (node (lf 31590276779) (lf 8878989950086174) (lf 31590276779) (lf 31590276779)) (node (lf 17062194735) (lf 5850244757067784) (lf 17062194735) (lf 17062194735)) (node (lf 62770855) (lf 16799526607928) (lf 62770855) (lf 62770855))) (node (node (lf 4464137) (lf 17477338463272) (lf 4464137) (lf 4464137)) (node (lf 8737021481) (lf 17479207775276) (lf 8737021481) (lf 8737021481)) (node (lf 14112034373) (lf 6203875723856908) (lf 14112034373) (lf 14112034373)) (lf 16808995413)) (node (node (lf 41758355) (lf 8876926486720528) (lf 41758355) (lf 41758355)) (node (lf 25414690469) (lf 8950048842350644) (lf 25414690469) (lf 25414690469)) (node (lf 54891153) (lf 16375128551444) (lf 54891153) (lf 54891153)) (lf 66435773))) (node (node (node (lf 3412485) (lf 205117) (lf 3412485) (lf 3412485)) (node (lf 31052354215) (lf 13214560583704) (lf 31052354215) (lf 31052354215)) (node (lf 8809037429298330) (lf 55617612) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 58983) (lf 8315766725174314) (lf 58983) (lf 58983))) (node (node (lf 40704651) (lf 221561) (lf 40704651) (lf 40704651)) (node (lf 8200149541) (lf 17063668127774) (lf 8200149541) (lf 8200149541)) (node (lf 25684696735) (lf 6696318960945160) (lf 25684696735) (lf 25684696735)) (lf 17073763371176)) (node (node (lf 23794622093) (lf 17068648362030) (lf 23794622093) (lf 23794622093)) (node (lf 25816292520) (lf 17488066179116) (lf 25816292520) (lf 25816292520)) (node (lf 31327621769) (lf 15961736376332) (lf 31327621769) (lf 31327621769)) (lf 8742593090398388)) (node (node (lf 40183944) (lf 17061789063184) (lf 40183944) (lf 40183944)) (node (lf 8470687283) (lf 6768205708162102) (lf 8470687283) (lf 8470687283)) (node (lf 32939281045) (lf 8314941286140964) (lf 32939281045) (lf 32939281045)) (lf 66450113))) (node (node (node (lf 51726981) (lf 212301) (lf 51726981) (lf 51726981)) (node (lf 7661178377) (lf 8954168252889112) (lf 7661178377) (lf 7661178377)) (node (lf 32801341) (lf 34156379256) (lf 32801341) (lf 32801341)) (node (lf 8530729332999330) (lf 15966568214576) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 20208141) (lf 11221713563664) (lf 20208141) (lf 20208141)) (node (lf 8468585999) (lf 6767379195386920) (lf 8468585999) (lf 8468585999)) (node (lf 8740172337) (lf 6626774849970184) (lf 8740172337) (lf 8740172337)) (lf 65918635)) (node (node (lf 40708755) (lf 51213370) (lf 40708755) (lf 40708755)) (node (lf 25146254995) (lf 8949635720180782) (lf 25146254995) (lf 25146254995)) (node (lf 5984586550283113540) (lf 6626088460504078) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 13237654830239832)) (node (node (lf 81439) (lf 26881331216) (lf 81439) (lf 81439)) (node (lf 16930540702870) (lf 33870641206) (lf 16930540702870) (lf 16930540702870)) (node (lf 126675) (lf 12941289091108) (lf 126675) (lf 126675)) (lf 214297))) (node (node (node (lf 9808654857) (lf 213335) (lf 9808654857) (lf 9808654857)) (node (lf 23800925833) (lf 17338547066910) (lf 23800925833) (lf 23800925833)) (node (lf 8740697655) (lf 14523744937002) (lf 8740697655) (lf 8740697655)) (node (lf 64346853) (lf 16791473516594) (lf 64346853) (lf 64346853))) (node (node (lf 23526186631) (lf 13216056901656) (lf 23526186631) (lf 23526186631)) (node (lf 25681548967) (lf 28498241576) (lf 25681548967) (lf 25681548967)) (node (lf 11428727301) (lf 7331836686534664) (lf 11428727301) (lf 11428727301)) (lf 34288279215)) (node (node (lf 28635900549) (lf 66143868) (lf 28635900549) (lf 28635900549)) (node (lf 7126927893) (lf 6767930561817652) (lf 7126927893) (lf 7126927893)) (node (lf 32132931215) (lf 6203876797598740) (lf 32132931215) (lf 32132931215)) (lf 65918651)) (node (node (lf 33297) (lf 8736602387921944) (lf 33297) (lf 33297)) (node (lf 16255314473) (lf 33334816826) (lf 16255314473) (lf 16255314473)) (node (lf 63051) (lf 6204154091426854) (lf 63051) (lf 63051)) (lf 207141)))) (node (node (node (node (lf 83589) (lf 213303) (lf 83589) (lf 83589)) (node (lf 15690632610948) (lf 7049264343574552) (lf 15690632610948) (lf 15690632610948)) (node (lf 25416259227) (lf 8953898743689280) (lf 25416259227) (lf 25416259227)) (node (lf 47693) (lf 8175715893671974) (lf 47693) (lf 47693))) (node (node (lf 5921439234722948) (lf 218023) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 16103756350602) (lf 25005945886) (lf 16103756350602) (lf 16103756350602)) (node (lf 25954186927) (lf 5780013451320328) (lf 25954186927) (lf 25954186927)) (node (lf 16267923017) (lf 8598068753628220) (lf 16267923017) (lf 16267923017))) (node (node (lf 10884489743) (lf 83500) (lf 10884489743) (lf 10884489743)) (node (lf 8737018385) (lf 17342305170476) (lf 8737018385) (lf 8737018385)) (node (lf 10890807817) (lf 11701116228620) (lf 10890807817) (lf 10890807817)) (lf 16807938613)) (node (node (lf 6414433838244998) (lf 6414432739015696) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 32930883237) (lf 17066620917812) (lf 32930883237) (lf 32930883237)) (node (lf 42515) (lf 8175713477752852) (lf 42515) (lf 42515)) (lf 13449173917031518))) (node (node (node (lf 9705989) (lf 215361) (lf 9705989) (lf 9705989)) (node (lf 8104935923207842) (lf 8879676339552280) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8740173357) (lf 66649164) (lf 8740173357) (lf 8740173357)) (node (lf 124645) (lf 6697972791801898) (lf 124645) (lf 124645))) (node (node (lf 44899979) (lf 212349) (lf 44899979) (lf 44899979)) (node (lf 14645748269) (lf 8740314044999710) (lf 14645748269) (lf 14645748269)) (node (lf 34275683999) (lf 6274243931687944) (lf 34275683999) (lf 34275683999)) (lf 29153899)) (node (node (lf 28097979023) (lf 14594748753972) (lf 28097979023) (lf 28097979023)) (node (lf 25816289424) (lf 8738117169211438) (lf 25816289424) (lf 25816289424)) (node (lf 15970888682632) (lf 6909074999375884) (lf 15970888682632) (lf 15970888682632)) (lf 33354359)) (node (node (lf 15482395) (lf 24196966416) (lf 15482395) (lf 15482395)) (node (lf 5588619561984091158) (lf 8949636793922614) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 16796195850388) (lf 6696735035905060) (lf 16796195850388) (lf 16796195850388)) (lf 197891))) (node (node (node (lf 10228231) (lf 210255) (lf 10228231) (lf 10228231)) (node (lf 6587435529) (lf 6555859302240286) (lf 6587435529) (lf 6587435529)) (node (lf 32799277) (lf 14522663326732) (lf 32799277) (lf 32799277)) (node (lf 27576901) (lf 6697973597108272) (lf 27576901) (lf 27576901))) (node (node (lf 37821066) (lf 13216054804496) (lf 37821066) (lf 37821066)) (node (lf 14910508559) (lf 24203257896) (lf 14910508559) (lf 14910508559)) (node (lf 11263474171670576) (lf 8315624722817032) (lf 11263474171670576) (lf 11263474171670576)) (lf 16805829165)) (node (node (lf 22293011) (lf 50366016) (lf 22293011) (lf 22293011)) (node (lf 6556824359486610) (lf 45652014) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 5984586550283110412) (lf 12938336301070) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 13237654558650424)) (node (node (lf 5155429569463331854) (lf 28491950096) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 7664855577) (lf 8954172279420982) (lf 7664855577) (lf 7664855577)) (node (lf 126615) (lf 16239836557348) (lf 126615) (lf 126615)) (lf 212253))) (node (node (node (lf 4758337233296296964) (lf 210267) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 31319216805) (lf 6415946446563358) (lf 31319216805) (lf 31319216805)) (node (lf 8740695599) (lf 14526160865322) (lf 8740695599) (lf 8740695599)) (node (lf 64342693) (lf 8597929972496434) (lf 64342693) (lf 64342693))) (node (node (lf 23529856651) (lf 17343520503832) (lf 23529856651) (lf 23529856651)) (node (lf 32123999887) (lf 34135407656) (lf 32123999887) (lf 32123999887)) (node (lf 15696547384002) (lf 8313288797461516) (lf 15696547384002) (lf 15696547384002)) (lf 17486886575278)) (node (node (lf 7471476828873860) (lf 17488612752508) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8202250773) (lf 8949361647578164) (lf 8202250773) (lf 8202250773)) (node (lf 16383207118022) (lf 11702189970452) (lf 16383207118022) (lf 16383207118022)) (lf 13378667733375068)) (node (node (lf 26147) (lf 22588444696) (lf 26147) (lf 26147)) (node (lf 16255308313) (lf 8953897938382906) (lf 16255308313) (lf 16255308313)) (node (lf 113363) (lf 12116922753062) (lf 113363) (lf 113363)) (lf 204071)))) (node (node (node (node (lf 99975) (lf 198969) (lf 99975) (lf 99975)) (node (lf 7394316839) (lf 6767926803721240) (lf 7394316839) (lf 7394316839)) (node (lf 25684694683) (lf 27701320776) (lf 25684694683) (lf 25684694683)) (node (lf 66435797) (lf 8176265649489958) (lf 66435797) (lf 66435797))) (node (node (lf 7048439728771718) (lf 209269) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 6588487181) (lf 25811255326) (lf 6588487181) (lf 6588487181)) (node (lf 25954184863) (lf 10188750858248) (lf 25954184863) (lf 25954184863)) (node (lf 12673603213496360) (lf 8319479992864828) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 12853773) (lf 13424502794286) (lf 12853773) (lf 12853773)) (node (lf 10700453750265872) (lf 38956) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 5911824443228325896) (lf 8315212942824460) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 34021435093)) (node (node (lf 7656974857) (lf 8736601314180112) (lf 7656974857) (lf 7656974857)) (node (lf 32932981397) (lf 8740316997789748) (lf 32932981397) (lf 32932981397)) (node (lf 108179) (lf 8389843368857620) (lf 108179) (lf 108179)) (lf 6885977045520137278))) (node (node (node (lf 39129733) (lf 204101) (lf 39129733) (lf 39129733)) (node (lf 86569) (lf 27688737816) (lf 86569) (lf 86569)) (node (lf 16021045) (lf 33876932686) (lf 16021045) (lf 16021045)) (node (lf 124647) (lf 8597928898754602) (lf 124647) (lf 124647))) (node (node (lf 7118946179815563) (lf 221565) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14641547789) (lf 34132786206) (lf 14641547789) (lf 14641547789)) (node (lf 8950050334530718) (lf 6907562634005512) (lf 8950050334530718) (lf 8950050334530718)) (lf 28087851)) (node (node (lf 28097979017) (lf 17068649934900) (lf 28097979017) (lf 28097979017)) (node (lf 15449483827) (lf 24473267246) (lf 15449483827) (lf 15449483827)) (node (lf 54367883) (lf 8316587332369420) (lf 54367883) (lf 54367883)) (lf 65400551)) (node (node (lf 49100435) (lf 24465402896) (lf 49100435) (lf 49100435)) (node (lf 25683650215) (lf 25817546806) (lf 25683650215) (lf 25683650215)) (node (lf 61017) (lf 6626778608066596) (lf 61017) (lf 61017)) (lf 209815))) (node (node (node (lf 43848327) (lf 218447) (lf 43848327) (lf 43848327)) (node (lf 14103628297) (lf 22590017566) (lf 14103628297) (lf 14103628297)) (node (lf 34006726325) (lf 12938342332430) (lf 34006726325) (lf 34006726325)) (node (lf 28625445) (lf 8316454725253168) (lf 28625445) (lf 28625445))) (node (node (lf 10615529999) (lf 37783056) (lf 10615529999) (lf 10615529999)) (node (lf 23802500751) (lf 8949634914874408) (lf 23802500751) (lf 23802500751)) (node (lf 50690737) (lf 12937530994696) (lf 50690737) (lf 50690737)) (lf 62248164)) (node (node (lf 22292997) (lf 52528712) (lf 22292997) (lf 22292997)) (node (lf 92725) (lf 28499814446) (lf 92725) (lf 92725)) (node (lf 6020685853485732934) (lf 8597925140658190) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 33356411)) (node (node (lf 25543128206) (lf 34129116176) (lf 25543128206) (lf 25543128206)) (node (lf 16257413687) (lf 26892341306) (lf 16257413687) (lf 16257413687)) (node (lf 23374361) (lf 7331290688813092) (lf 23374361) (lf 23374361)) (lf 220445))) (node (node (node (lf 22720877191) (lf 220075) (lf 22720877191) (lf 22720877191)) (node (lf 15966585310372) (lf 24200636446) (lf 15966585310372) (lf 15966585310372)) (node (lf 17062723103) (lf 16383600024618) (lf 17062723103) (lf 17062723103)) (node (lf 29151847) (lf 15968178829368) (lf 29151847) (lf 29151847))) (node (node (lf 27829026447) (lf 42810398) (lf 27829026447) (lf 27829026447)) (node (lf 6697148857535630) (lf 12805997094956) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 15696546595972) (lf 5851894561392652) (lf 15696546595972) (lf 15696546595972)) (lf 64875251)) (node (node (lf 14430743) (lf 10464699363344) (lf 14430743) (lf 14430743)) (node (lf 15718443541) (lf 8879267780785204) (lf 15718443541) (lf 15718443541)) (node (lf 16383071587470) (lf 6626776460582932) (lf 16383071587470) (lf 16383071587470)) (lf 6849877879488034876)) (node (node (lf 91811) (lf 12802238994456) (lf 91811) (lf 91811)) (node (lf 95803) (lf 50370624) (lf 95803) (lf 95803)) (node (lf 108235) (lf 8174891259944998) (lf 108235) (lf 108235)) (lf 203051)))) (node (node (node (node (lf 83603) (lf 212283) (lf 83603) (lf 83603)) (node (lf 5299825134215644166) (lf 25004373016) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 6697975103968410) (lf 33875359816) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 113361) (lf 6626779413372970) (lf 113361) (lf 113361))) (node (node (lf 11278859) (lf 214393) (lf 11278859) (lf 11278859)) (node (lf 14641550885) (lf 26885001246) (lf 14641550885) (lf 14641550885)) (node (lf 34276212383) (lf 5992631513925640) (lf 34276212383) (lf 34276212383)) (node (lf 33481412265) (lf 8176268870715454) (lf 33481412265) (lf 33481412265))) (node (node (lf 10884489737) (lf 14182430317614) (lf 10884489737) (lf 10884489737)) (node (lf 23802499729) (lf 17070915889196) (lf 23802499729) (lf 23802499729)) (node (lf 31327621831) (lf 8174887770284044) (lf 31327621831) (lf 31327621831)) (lf 32943483573)) (node (node (lf 20574709896) (lf 7048438636105744) (lf 20574709896) (lf 20574709896)) (node (lf 16792832795796) (lf 34138553396) (lf 16792832795796) (lf 16792832795796)) (node (lf 6128138514200037396) (lf 11429459545124) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 130813))) (node (node (node (lf 43326085) (lf 213321) (lf 43326085) (lf 43326085)) (node (lf 14103629349) (lf 33862776856) (lf 14103629349) (lf 14103629349)) (node (lf 32799291) (lf 33341632596) (lf 32799291) (lf 32799291)) (node (lf 120515) (lf 6626917657633840) (lf 120515) (lf 120515))) (node (node (lf 20193805) (lf 215423) (lf 20193805) (lf 20193805)) (node (lf 6589011471) (lf 44062760) (lf 6589011471) (lf 6589011471)) (node (lf 8740698681) (lf 11700579357704) (lf 8740698681) (lf 8740698681)) (lf 62248619)) (node (node (lf 14317311563912) (lf 51211318) (lf 14317311563912) (lf 14317311563912)) (node (lf 5516420680164066322) (lf 7471892081439790) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 14649955853) (lf 8601223407130636) (lf 14649955853) (lf 14649955853)) (lf 64868023)) (node (node (lf 31253) (lf 13213486841872) (lf 31253) (lf 31253)) (node (lf 13081309170838) (lf 47749174) (lf 13081309170838) (lf 13081309170838)) (node (lf 60999) (lf 12254093272100) (lf 60999) (lf 60999)) (lf 206089))) (node (node (node (lf 43855495) (lf 217429) (lf 43855495) (lf 43855495)) (node (lf 14107824649) (lf 21226346526) (lf 14107824649) (lf 14107824649)) (node (lf 33873296058) (lf 15971281588260) (lf 33873296058) (lf 33873296058)) (node (lf 62247653) (lf 8319478382252080) (lf 62247653) (lf 62247653))) (node (node (lf 21378702987) (lf 17339223439376) (lf 21378702987) (lf 21378702987)) (node (lf 32124526247) (lf 26887622696) (lf 32124526247) (lf 32124526247)) (node (lf 102083) (lf 8175711867140104) (lf 102083) (lf 102083)) (lf 122479)) (node (node (lf 28635900563) (lf 55674452) (lf 28635900563) (lf 28635900563)) (node (lf 15718443571) (lf 8883527583068206) (lf 15718443571) (lf 15718443571)) (node (lf 6020685853350202382) (lf 11289873106964) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 33355323)) (node (node (lf 15889) (lf 10878089968664) (lf 15889) (lf 15889)) (node (lf 8739121705) (lf 27697650746) (lf 8739121705) (lf 8739121705)) (node (lf 48733) (lf 8597928093448228) (lf 48733) (lf 48733)) (lf 198949))) (node (node (node (lf 27015844485) (lf 207203) (lf 27015844485) (lf 27015844485)) (node (lf 7931189803) (lf 6556821374921758) (lf 7931189803) (lf 7931189803)) (node (lf 8471207455) (lf 14525088692272) (lf 8471207455) (lf 8471207455)) (node (lf 64869095) (lf 15968447265848) (lf 64869095) (lf 64869095))) (node (node (lf 7259959083474566) (lf 17475986556446) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8386960926002318) (lf 12806265531436) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 54366919) (lf 6625950753114124) (lf 54366919) (lf 54366919)) (lf 125557)) (node (node (lf 40185491) (lf 6554757911556112) (lf 40185491) (lf 40185491)) (node (lf 15717386773) (lf 7472305203609652) (lf 15717386773) (lf 15717386773)) (node (lf 10891858449) (lf 8597238751192084) (lf 10891858449) (lf 10891858449)) (lf 66448109)) (node (node (lf 5263726381306497570) (lf 39868440) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8471209515) (lf 28504533056) (lf 8471209515) (lf 8471209515)) (node (lf 104091) (lf 12941557526566) (lf 104091) (lf 104091)) (lf 201009))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3988e992cfcb162cf501b40683c25895f17349962928dc9f628d5e8b0f887393dac73a7a2873d003c00e43a8f696dcc94a6dc53e31a189424f8836e0dc9f152d6ce3a2d65e8b021841d75acb9a0cf4f934218f914fec1da75a501b40694c5430d0ee430501b3d290194fcc0ba07d509f45d909d406d6260da957e40687d61e987be58295fa25193e1406d62655f9f3e40653e33b088ae7a250231879349406c36a30a83ce0f29e3e50092ee4fa9d8a39893f23498bb240696d60eb82ea06a81d20758f3e31093e24fe94062bc88ea3fd8dca408501b78f93ea398836a232895225394064f88c363a6913645d901a45c8ff63ca82ea37283a607593f97cfd6260da8c2a0c08c420e99eaa7cec3ce4d25eab0c09ea979dc3ea79d4ff72438ff57cdcb722db87656f9cb162ea82b23868c162d05b731a19e21664c95278650af6649be611e9b712d6cb2230b8b59409c3020e9834a0d081be4094de36fb84be37850270ad9ee5408cc36409902243b914242b917e2ad8bce3cb4ff710b8765168c5a2460911e3fd5f332c88b597cbce967c4df124575f2b2ee8c222c582a63838b427c9deea3a55efb2c582a67be5f230b382be0115f1f0c59f1b0da83b57c5c30a1df9ee611483460b080457c4d16244e4783169877f1df8b9e1e05f0f3ea90ee45a5f0b3ad8e127c1c8723b95f032f98bea2115eff2c59efb3838b417bdcace07e5e832fa9e817bcc94a7995eef04483497bacd3a44e5ee703d80ea0115ee33979e39407c75e200901e7b7d16240f5edb3ab9e5d7b5d1764065ed379c9135432d1764328b85418d0664185ecf46090ab44790a950dce621e894357b2cc222c58e0e3b9837e2d05d5f1999d5d7b1c9525b54b5b0b28b597b0dd520115ebf33284197aec92e7ad80a60ec5eb724b9e8634583620115eb324896d5769cb227695eaf0d983a57aac25a0d25ea745090213e3d1423e35ea345d9ea1789de2645c5ea3415899d7a7c07a0b49cb300c81a1166c59a72c5e9b3b189523ce5e972c88b592d4cb222d441330a4869d04bc12e00481317a4c68620f5e8f3ad88663b95e8b1a188457a1c92e7a0c3160ea5e7f0d981be0e9502b419902979ede3242d5e7735f851d79cd17645c5e6f2239e1d79ace720c59e671a18785798cc3639988e63c85e5f30d8e662448f21796ce662399e39795c9fe2975e53458915d793d1667908b4142ed0ba3b991424595e4b42d9e47458907d790d14242e5e3f25183165b55e3b30d8eae7878f2278dd15e78cd16245e5e2f0c0834178ac30a0d04fbb43b8fb93e7d1623e75e2745d9055788c30a39e8785787ceae3b95e1b0c096d5345c3660ea44030198401344cd163448ba1785cd8a375512f0f98d1644b5e1301e81a13e5d0ee3e5419301e9d520645e0f32f8d4d781c3ea7815e0b0938191781c15214851034408fc177dcd0677d5e033338db577fce8a34a41a70598c05067c19e00581a577ec2d60c887e977dc0b611a5da30fb9da1562c5ba34184d276f558356195821a19589413d11a4135da30a487227685df33518ea577ac15e77a5def75481a141cd0ea41c5deb16b851d779cfd63ef5de326d8b362754b4b2d282e1777c08a2d382e144bc0c21194d870228d853dbcf6e44b5ddb0dc836e0115dd724c8dd53d7cf5e003467b0f5875219e5dd33fe8631773c3e2021872610950074549005772cf3625949ef26e89ed771c0c22e85dc333e8d4d41bd06e44ad11a44a5117440911576fc0b611851034558ffd3f5d1523f54fdb0f8808e33884213d8cf623f64d7b3148f6e4404adb26f80ba2b68d0a2814d7735d8d7a3014ffb3f591523fe5dbb0f88cde37d842600686a13a8cf023a88e453fad1563fa5dab13083e2169900a1078c563169da9402c012005846231a851d3d9cf664025db726e808e33889e576cc9ba0238ce227a51274498fe74548fe576bcd7e36b5dab11880261475da73098b59768cdf61a951330f8808e338841d3f1d1323f15d9f364816a14850f73d890f63144dbb3098c4136ccdb23168db93ecccfa35241ff2e18fb245090d107ec1fa00981fd4e8d3624e88e224ec59d367499d62a29915766c09e33c843d765d5da5758e0e5735d9313d84ea3328d49417d13e450905d356cd5a54f5d8f45190874479085762cb0e3104d5b52b8d265594d573568c563555d872c88ba1760cd8e1475d7f3608dd175ecece3b28c8d755dd560ed9d770d98045361c9ba2d38cda27b4d833618d823014d3b45890b534dcd3a3118d3575cd0ba4508fa175bca6a2a44aeb2c089fe2ba5d6b27f8b022b85d673b08f15378d95a66284926664ddf3788c6a3775d633ee90ee4615d5f0d6886e2005d5b3648c05210c81e059852120fc842300883d755c30e0d883b55dcccc235256d70da83a950dc6661d74bbf2ee87ba3a547c32c58b662ef8b411eac7c21ea97721e797051f0d45a50d879650947ab1f087aa5b55d5305381563015d4f3208c5a0218425752c2921a85d470f48401) (ReplayFast.packedGroup 6 0x50d60d77b49e31834de7278c60cf7cb9f093facfea3ff60cb0469f9d829e0a629460c73ab89067e99e363c85f0324688a61a19f010b9cfaa41142db0b9801a0b660c33838e9582fcd0611a608f18ea08d82ec15e0115f1f24b88a60da9f1e1a1877e20f8846174815e7604fb73ab9e4d175cd8a175851d2aecfb62ae60b73af89023c860b310a84f582bd0e62ef60ab054851d7e1c0ae7e160a701d89ed828c9c23016013384a011827c07e109609b3978e95825c44613b609335c8c8d823c44613d5f073ad9f05822c6863b18845821d0763f4608333489e581fc36607883a581ed11a0d35fcf2818ba12a7cb3a7f38a9d7bacb3a7ba8e8d81dd0ce45260730bd9eda81bce66434917d81accc25dca06731b8e45277ccda2776063200904b412916d817cdf2391605b1e88e95815cec63ce605327f8add813de7e7db604b29a90d9811c082278604333689e980fc9f645d603b07781e601160373499f4180ccec222b8f1580bc10e0d3602b04383491a6c69a37e5fb33999fb1350cd42323602733889ed808cb9e0d2601f02b84ed806c9c637f8b51805c95e0ea60131f48e95803d0aa4608f29802df262d0600702089e57fadfea4604aaf2ab9ece3c7600344684f97ffc14a0665ffb39e895e3ce4fb742a8fb57fdcb823a55ebb2559eb97fcd17a7949fa57fbcbba7fb5deb3b39de97fbc7d27b25feb42a8ab57f9ceae3978f1d7f8cb162978a6227c89c63e28d3a2ce4d8300c82d12b5cd822b58a717cfc7ba7cf5fdf27d8ab17f6c0762785fd705281a17f4dece2ab5fcf42590bd7f2c32666e5fc77b594357f0caba7b38f25792cc0e2729e4a2cf5fbf2f691857eec28e0e95fb73979fb33ab8f217ebc3a60da8965440ccda2794e577ba8b39392ce563178e49437d10218d400f00390dd7eacebe3c85fa73088eb621f8ee57dcc44617f5ebb111878d7adc1520685e6f3628521766c08e338842545dca6a2ab51631c684ca1e251571a1877d454cb527a582ce279514302289e544fc4461df51233518a61447ce723a9511b01b80762d551130c690ff02c8ba143ec3167ad50f30c59eb93fdce663fd50ef1be9f71408c616408440332e840143acc2279b50671259d99402c3ea40244370f5843519fc3de19f46830f7868110fc3d610f443b0f58439140c3da14045070f68505274c9b627449d726d89d50ffc3d20ff4ab330c8ab12d0cb162d04b3b2c58b392d1cb162d14f2330d8f210e7cc3a0e74f2730d8f253c7cc363c74f2f30d8f2d2afcc322af4abb30c8ab92abcc322ab4ab730c8ab5101c3d210143fb0f483f9412d0664124bdb43b8bd9433d0ee4334f8743b8f853ead0ee3ea506b45590693f0d1563f050974479095434d14243442874508285439d14244f50134509011435d162435508f458908d403d1624034deb45d8de9436d176436503b45d9039414d052444507741490753dfd0ea3df50334469031438d1524384f5f4548f5d37ad12237a4c5343e8c51438d0f231450df43f8c512f6d0e62f650db4378bd9435d0e22f64b874358b85434d0d22e150cf4368b853e2d0ce2e142873e282857e8ccf2110c3d61104ea33308ea13cacc363ca4bbf3988bbd04cc3ee04c5df70f99df577ac3ea77a5dbf0f99dbd76ec71e76e5d830fa9d81109c3e210944230f88421277c9ba27749eb26e89e937ecb2a37e48430fa88410a5cb2e0a5441b0f88419107c3e210744170f88415119c3e6119446b0f98469145c3ea14544630f98461117c3e6117445b0f984592d5cb222d54b5f2c88b5d29cc9c229c49e326e89e1279c9ba2794a0726f8a05146c3ea14645230fa8521147c3ea14746a70fb86a51aac3ee1aa46a30fb86a11a7c3ee1a75d4b0fb9d497e7c30a0d25f1f2519f1d562c3e65625d9f0fa9d9d7e6c2fe0cf4b0727f8b062975f9779f80457e4c1d27e3c36a25383ad7e2ded23a55f8701a811d7e0c95e7a05f7f0bb87657decb9e0d05f7737f8ea57dcc6ee1bf9b8d7dbc3420d282ba7b95e4f3889e4d7dac1127d9c3020d25f6345a909b43b9099793cb16308889a7935f5f4309169791c9f675b8a2e791908d793cee60ac9e4d792de4a28a41bf06f81ca0115efb2ee8c227be5f5b2e68a5d7d5c7b63988e957b2ce5e3ab8c222268e127cb8ee5457d13a3a350b73978eae2ea8e0e3a5913a45890b64579ec97afc2ca78a522b4ff82a658e505f417899d489c3e27af501b3cf962640691730f293fd406cf4a589957e40687d61e987be58295fa0c2922648a83c20f383420d294ca4d382b67b98366409501b589901a218957e0f391727d5935230a9d897d5cebe2368c2a7629f564089e262675173589901a55f964a3af88da7d5917245d9136590962a3978bb23498e997d5cc363c88e5e590501b4069615420d1424204faf4198fad7d4c302044833d7a8d1721839ea17d3ce9a44d917630d91723c85e333af8c3623e8e663c8503f78c903d7d2cebe23e9d5d7d1c27a0e980ea03d836275d5f431ed9f3f)) (q (ReplayFast.packedGroup 6 0x28e8a058b6c36a0e962cb0c0834a79f9ee58aacb2626f8e6a2e852c373c9a4a2a29ce949cdd424b4525f4b0925e38392714b0ce1a38492c181cc10e35450bb38890ba2d05d434ac8d9e48843978b28f563d489ba3218c6230e8f468b4a2c24ad92ca4ac92ae4b492da2bd8a6a27d8e5e3068bb23ab8aae372924a8aa8e424af8b1638389ca81c8b3a49f90b224a90ca0e59d418aacc268b3a2a98b5cc262d462c32708c7e26f8c722c2a2c22b862d326e89be31c8c622c38a52295811635362cf26e8c863188b562d482ca39162cb0ef91b18b1ced230152933af8eae4a462c30768dd62b762bf6bd9b121ad9ac98aecdd62bb62b7136841d8acd2da8abcdca49262ab0ee91d98a9d9521239b99854e1520d262a30fca19a15aa1b520bc82e301629f8a69c5a1559c398a6c52614f9c918a5cfae0e262932c989be3bcce7a3bc628f3b08c05650cb2626f8e723bcc30a2e84a6f1df844a1139dda75e8845071c1c629b8ae13b8d9428658ee26e684b26544ee38659b75350cc262d54b4f2d389e934fcd3e3504bc33b88bc23bc45df0578d8a17760d72eea0d67cf628b0208cd227b628723f94d189bc516146801689b5e770549e758a0c3ee0fa884d419c3d64195f870989f8589fcc6a147627b0fa852231f804589dc01e0686273332841d868c07e868626f316841d89ac1521456267332a26301f841d897cd06117625b128855255f625733284e2894c072107623b135a239893cfce3df80d1892cf7e3f3624731a8dad04fc52e04f62432938125543c90623e950d5ead7aa54e623f54097765d3c9065d3623b34180ae1196237358850188cd892372986d88bcd0e117622b02d8459889c06e049622302b8461844c0ae1165de702b8d0611855a75648dca5724207081809a0344eef3bb94b224295a53bbc916243949935acd6a35ba1123bb459f779859d887ccb63798e2553fc8ee23988da53f551724488fa545620b027a2095eac8f65ea621b3438461885c09e110621333b8d2d167c0a2167a209883c332034620b33d843d881cd2e4148fe1880cd0e76f61ff01783f9672c6de1b99bbd653d94e12a84a667254bb240891652e594f6f084be6534feb0ce831d359c73a2d3873518ac15e174851d04fc13e359858218a8fea14045df177851d87ec0da87dd0763e0613724da1353c9cdca3c961f319089b1732c06a0929ffd6e1dcca1b986ba6e15ccb6e786ce73261ef02a833a86f4a4b2928cc601d89e92a7cba62a761eb0a3815a01161e70c5892e0ec61e303d82c60cf61df68e9b6e15b9cad876cde619e61d701d8cc629289e5874ccd636b61cf01f81a17b4ce5e7b461cb16c851d871e1966e69b4a1239951865e19611d84a665c619766d847a702595b2828d49650d942128848a12e9939650d94212b847e65659438659941870cd8a82a5f1755f9f1659061bf01b81291d1c7460a486a986ec39a356619b86ea19a688853e67f619b152a19986eda666ed853a71961b786d85421599b6586dda2e14d9a0986cc01600c82d586bc01200a82d586ac03a00881a1696da5a86a9c721509a6d86ac54615c9a25696dd16717854a69661a70dd8c05868ccd6107521b52b92170ee93dd484d2124858666486619f3378419866c56e6d648437678d8a2108c05865c4966ce61931368415863c0320b85af76bda18e6e286ee6ae618f1ba86e66bf5af77339af61bf9b7d862c07a0b86187307818e0e25deb0da884620f9dea0eb5fab3979fa9078c1ea0788045860c0860238b5585fcc7231f8dd985dc3d60f787612ffc3b22ff8b9a2bb4df7309a17237d9d4a85d617b3338e4585bcb5285b9e9585dce463368b5585cde962d4829285bc08a0b4616b2f98bea2125ed33a59ed23c7616700481957f4c07a0208b5575dcdca27d8a6a7f48f2d06fc30e06f81cf0c383b20eb831275d41c307081ce01140ef03e80ee011616301fa0ed857ceb63b9615b05281f541fc9f67928a2a41f908e0de9d6d855c36a0eb61532e68a5950dde3240a94350c3c3620c383a9853c6ca1d7608782189d1852c9220eb61470c39eb1850ce967c48ef11c1dbe60ac886e19987057d2cf7e443503f7d2903e78c613f29a8ab584ec2b26ca613707483ad84cc3ba55c612f2f5838984ac93607483b181de0763a661272c29551848cb0e297611f07b83ad846cc7a36b611729c8c052aec1ba2ae839d2a7cc0e2728a9d844cbda45a610f398a0d9405cb421c1d0161c1610b3678ee9841ce62397979d833ce1283360fb83ea10a8419c3e1599a19842c526154854e688610714d853a68e60fb83e9b6e67d85426d460fb83e99f21569b59840c526155854e71960ff14d853e72b60fb14b852a67f431f0a2831d83dc08683cccde1094d0302289ed28fca3e2e84cff3408cfe2e860ef335842583ac9ca2cf60e77d79e1d4d9ce1a4d9566b244891659a5f8b3848eae7e28f21838c846760883d837cd9e74e502b40a9189836cbaa3838c128025017430901550dc8fa) (ReplayFast.packedGroup 6 0x309970256da41e2268d263a48e9e44e91463e88a8e421a4220e2647f37f8e1276994560b2970191ec30a7bb64777ba913627190ca27c8a5591cdf9a011646f3348cce2d4646b384a059919c07a0b545d7175883d8f4cd2656d4e931f38e9179edfb679e9efd83ac50a17e50bb30490b981dc85626c4ebb03e827127ec64626c40e33038baa2c582f63988c3a3498e5680da3d281d913644e89fa7b59e7234e875e8b8a0ea3ae80e1918c0a601160c32eaa0c1917c0f60d3645b2c381128c38b9a7bb6457279834d7a3cc123838e967c49e8d80dcbb280d645301584050a5c36e0a5644f040a44b0b0834d5dcccfe5dc64473839e8d910cd1e00350472f690458cbcb9a0d25023408a32e4d0643f3679605276c0b607c4093276911a7f4a182024603f2bda03d90ec44639e895a1e35eff3049efd3a4cd263a464373049e8d90cd82234995c590bcb0e36e642b052827d901ce7a0c2a0562b18ba12a3d08e7948a8e9018bc12a3cc1a3ba8bce2a35ff72dc9ff5909cada2e864232a28a295d3c9125d3641f5c087ce56d40e30a080e1903c9ca903641b5db87b656d64175db97025f98e627c964135db87a25c0640f2ea8c0e2ce4a9342c90be79c90962a48f218face7a252a0558d1ce628505eeb2ea9ee90d7ce5e0d789063afa3d28b8917a45f9ede4398e8e1b886be200632b3648a717fdd0e67fd4a9b9018a99829e3ea8d197395b3c7d21ee96cd806c4468ca5e578b5a0823c550832c089fe8299e553a7d0e64208e9e8068a29902c44613a64072718dfe8b564032c28db942ec2aa42e4e9739887ae3a563ff29a86818d5cc1a8d563fb3838ee5412ceb630690498e7e39e3dc63f73198c8a3916067315a0658fcdcfa1bc9ba57c1e0627c163ef3188c8639163eb8d18e1a62063e734484658e5cc568e563e331c8c863a0a31d8b1cc8631f89c28b14d4b3188c7235263df33f8d498aecc7226f8c7e270a2b9741dd0a6938a8a74163af3afa3ad8f6cc6631d83e60f8a3d735284ed802cbaa8024a932f38a91809c78e1df8e761a9408f023a0255b6c7d21ee96d98f4ce5e3af89067d3480f02184210f7c3da0f7880d83bc08683b47471d187398f3cc5a3178ed18f2c2921a963c73198c8236b63c376da2d58efcdee3918c563a063bb116845e02f8d118eddda64408d41279ca4644689e5846cc5e84663b335f85218ebde728b85fcb3369fc98eac4fa13a8d065dc63a70a488458e8c63a26c5eff2ea9efd8e7cfd610d4ac32b08c058e6c7ba5b7639731a8da58e4cd9e592638f2c28a718e2cc5a31e8e4585ee37685e63873168c7a39063832ea8bba51c634f398a34d8dfccde89859377429b9e12b99b9336c32a0cc993527bccda02089ed8deceb63ab97d58ddcc5e31e8da57f2dfca6c263731e8a0cd8dbcd7e1465fbf3af9fbe78c636b05481998d9cd9e2258bc18d8ccde1085f8b3979f8982be0ae459473f1ee8e624399ea62ef875e37f86621cf4e573498c0e2728e55807e01e13e635f3929b11412e35621e84fe41263573ada355807e01e048504b41288058d6c9067ea635721ea1098d4cd9e0608a958d3ce5e5e44d033348d01816ce628164a777948d3a3068baa3838b3a29d86818d2ccde39163473838e125ca4a7729d8edd8d0c92a87c410b042840a13a633f13f88058cec29a87663378cd87ba1f496d18cdd4221e8943183fd11a0cf48e37c48e91235c8e2235975d53fd4fe83f95258ccc8863848ee5795cb02795632f408861a55f632b25091558c9cd9e5f45f277c987a25db5ce30548045713db7a7cf9c455bfce6239797751fec7fa3848e0e5bf47fb5c28e1a60147f71fd9c7273887fa74547f71fd9c661fc9c4d1fdc7fe1fd9cd98c8c52231684258c7c9be2c98ba17e6c2ba7e64e572ea8e558c6de0e32fa2451a3c5be16d8f390a5c68e0bf82958c5cb920d063130fb83e61e25c9f2e38b2a1a98789265dca272d8b366bb49832608992261899a72749832609c862659ce5260c98a2609c8183fc8d683f630f2978a5633189ed8c2c0a601a8125380e2e63af885a1998c5345e9ede20046832c58c0e4354393397909e0e4a2ed039c2ca80b40e33858e021a08f66314400303880020394e933a48b6e3a7613f3ca9ece84f4e573958e9d8c1c30a80a5f272ec8c0e2728e1a7c9630325396d50e4c3922ac62ff2c08c418becd9e53162df30689ca8b762f70eb8bea31062f30c589560ec5d8f7638a298bbcc3679c90ca2f2a2e18bacb0a31061db303a0e917ccc760f983ea3208dd217c60ff23388da5445e4b2e99e49545c8e6545608b1afa1d9672c6ee6725f3f149a0fd37ac94a8224b1f2ee9f3d0a1cb1e0a14b1b2c68de92d3ccda2d35e633ab9e617e1c4ce7e14feb02a8fe9872cd8a87261cf054a1cd864c07286460170c5a015100c3d21005eb30c09eb183dc73283d62e73af88da8b8ce5e3c84a6f1a1840e1028a6d8b7ce0e7c9df262ce4ad730181622b55ef339e9ef17cbce5e7cb9e1d28ec0b2))) (q (q (ReplayFast.packedGroup 6 0x45585a626c5e6778a9f9e01b82e12aec9f62ae4c531998c5278c5de33ad887a8cf5bbf3ad887e0d688016e2c9a626b9c8507fcc3a27d81ba07f9d752b5cad63ce5aff87aa4b12b2c31639e895e8059f8292c8d162fd8c422e88aca4fc5afb39c9e65030c0c21185abb3ada0623b948733ad866621c9f0541bcc26446a3b5293c51e247852127ac0ae293812e88983420c2a239274cf3617a8ddd25cccc627a46ff2a08a1e27446fb2cd9de241b8e291bcd12e11980be2e8459f16784051b1dfae25c46c31b186f21bf86f61b09afd1b1daba1b19bbe1b59b811b1c6c61be9b896aedaba6b086ca6b246ff1bc9afa1b49b291bcc6fe1bc86ce737561f218888e587619b866a1b615c854667c64df379867d892c05a89280d93fccca21014fe31d4a4dd10fc47610140073f88ff210f8006140611f24da11d943d0b2876650b0a69e290b9c2e60e265070c0834a940e2ca09683620e964ff31b86a58bacb0a8ba64fb0c181ca0e964f70d389e636e64f300e8022066461f4d5861e5a462978a590c593bc28e0dd613b388a13993ac3e20f984e9892e24a10064e722696d1938c4fa13b80ae11a64df3f590068858c4e19f61f73278a22000a1f627464db3978e625b761eb0ea834a0d080a601ba1e9935c072108ccca10864d30578515933cb2e2c882e1932d59e349971191fcc8600886a60b8a1df7de878583fc2c683f5f470c09f45203c7322034a6f877a47d113c91a29b868620f877e1cd873a113844a7c88e3e38c85123234a6f2468a6d363cd8e1485ccf9329b8a73786da73364cb9329bbe1ad9cf9932c6b21b09ba5931c0a2161843d930db6a6e6848a6cf5abf6af86d66e961df930a1de153855269961df9309a42159a1dd930c56a15b855668e647f930a47e67d8572877647f157a47d930db7a682855a6ed5fcf3449fcd92fc28e0b464bb2c88b2a39464b70c09fae92c4b7725e80e12aacb762aa90d58bac1d68ba8be22fa8ae22e683a507fcbd62f281fe0e74abf3ca9ece2af64b30c083b1325c04e3258a8a92bca2227464ab31b8469929db026c486f66af64a30ac88926795027409a49f0d8a2c9925cb6e78e6493364851d923c78639f834a26ca48702b84ce11841070c2834a04190f153fc30a39ca311235c8d653f469b39d8699876cba6876630b092a30929bc3e229b4d6b3588d6975dcaf675d5e472bd9e455f1ce225f1647f15899fd91dccca8dac08610960ef83da0ee3c54ecf204878d39bceca3b38d3e75e8e6e3a9633b3b786e23ba56cf3ab8ee956ccb2e2ca86a13fdc7b23fd542f56381ba56c4dc75b3941a1e8942d06cc1b2371800d8b7c07e8da60a32459fb57c9cd9e2a55e572c9a0a1442cbf6444506b41a91094a5c63e0708271284c95a1a3878d0e4e2de45e40e30f097ee79583920f08a1291d8f3e5bf80e27c997fd038ca1230aa47e3108b0a0f0a4763cf96fe7958bb20e497fe605976e4a792965fe89120bd89f6038a2ee56d90b28cea02d91dde560e4a47e0f08a1230a8c428c18af22c297fe56d97fa78aa05b34989f67b0c29a7925e570f08a1230aa48550dcb920c19ec10e4c3c25fba48e9248a120f0a47e91d8f3e36e8af22c283923cf96fe60583562ec8a0a5db97fa0bda05a24489f650d8dfe8bb97a28b59da63e68ec2022829a9259e550e4d136605976e5fe891229a8391924c3c25fb8a1230ba47e0c2a1e29238a0a440829a0f0a4760d5a49244e8f9e9269625795cc2e795649328483c291fa4768c1a48e2eca4923978e9a56d649392483c2605649b224a185925c8568619625924cf3e284648f28483c230ba48776297e591dcb5a5c04e9b34987ce3a65d63758839d906c34e0d28b9a8c3808a29540e31ed80e1905c2fe0ad833d09fc17209f62df7b78805882c05632b840582cc0c613d4b4f0228b4d7f8d40e18293fd7d3e0b21d951032d591027a543932ec89f60e45eeb3979f4d673c08610542970ad829542fc16209c4e8f0b180911e4c3ee0f9879109fc27209f81aa2bc8ab1235c8ee2354a8f38e9da50abc2ae0034a33121a209285c3ee0fa883d284c3c260483c25fb8a8e0f08c3a306a47e28ca48e2c58e0e2ea8e8e42f89ca5dba4162ce82f639890b28b79eea432a41a27d8a16284810e91397fa2788b0a6734e8f3838c1a5db81122c38baa2c58c3a0bd8e627f88e8e346a47542fc3c25f94a3391f8c1a0f0830a8c1a4862eca48e38389ca56d8b3a34990be0d290860318a31923ca8e922c3c25ff648791f83c20c29eee5f94e8f0448e8e3469eee2e6a1212dfc7ce7b24a332ec9eea2df8a3128bc9f62bd8a2d28dd08628d648328d907a4279e722ac839a7ed647f0ee83c25154a8f0f097ee36e8b0e0f08a8e2ec97e52a3c3c20ee8e863d6945636e8b0e2c2a47e3068a8e92097e630e97fa5c0976e27d889a81682f6398913644e90ca7948bca3b9648336e8b0e908cc260b2a07b81ea3b52a3c35636e8b0e2bc9ebe0c2a30639e9d8687889f28ed829a5f98c1a) (ReplayFast.packedGroup 6 0x8b254bf7e794be0c083aa0e981d225954bf36c962653394be8be88d625a9d15755cbaa383a34572cc07a72c82d545cdd5645c9625755d62a7558f565905d574ff9e0a7faa2ea7555feb3d1964a3d49646397a3527a18bce1ee9f2a58e8dba2bc9fea8b895e58d4cbea7629d558b8e1367555feb58b963629a8e5e3ab9fea2b0934a7f9a42e45e963a34e9ef9558c8a655862b728b827f031827d88bceae886ce662439d757aec31639c9eb9881ca6a436a50d867c3be531610b78e9fda0d360f31ee8d457f3cf525895dc77719fcd4c5c3c24c560a30ef93497f0c5ae9345d5b7568851779c4d67795f630c183497cdc92a8885f271caa19d3fdc2ee3fd450f143885139fcc6e39f86a61e1470738687a21c15f23016a4ad128dc0a1289bdd7b3e3f265945976f89a9a1659c3d793c5e288b5e3b02289e1782d3fe0ee94c5755c3c64d252ef0ef92ed6e1cdca45d4d370268a220369f4a34d58fb1afa4dd63dc26a06758c70209ded5e4ce8a28984be34d421716fa219035c09a0168caa28786fe08580d55e3c3da050809a3d7578b1fb86a9419c49633c8a2232aa2064194fe30a08fe15e1c14a782578301ca2b54c0c17a06393015dfcf0a36c577b34c9f4a037576f1caa0f1381e49e0e94b1b80e9d5519bce62381866e2c649db16e89d945dd17687657538058c027fe56d3074a2f109fc9f629a827e75b566f7cd8b41581cdca7f055af29aa351541d8fa63d875263154332539e194dbcc22227a10949ec2a62cf4d472f3927a3d4976d2f3ca7650c83ca5db936e5e28f465e38bce5e18a7650c9efa79091663838c225e48d46787536f828927b29d83ca50c517742c909e80f50977b391753e9c1d206f9fd244682712b5dec62548ec62e78ad60eb4bcf5df978e581889e3088b7629d943290f818e0f28dba5db8af22c28f465e0979229a8eae7c98bc37d88ee92a6cfa63eb909645b8eea2f08bce2a64d472279605024c2ce0244b7729d94320f1936d2dbcd462974aff7c89e952a7cc2e3014a772a7978629d927a49f8dba0f083ce541a5064db4a9f56b97922bf978e3ab8a763088a9e5b488827938e222db83c278e950623288da78697512bfca7690d8f4a29d978a49e927e30a8c422dda5065414a9f29d927a49f8a9e4db90260f095052a7c3ce29ddb864db8a765de977e2bf8a765dea0a25e2976e3d4978e6e1936e05f966e90897863838a9d59bd5ae5e4976e3d4978e828978a6e1936e3ab8c2249e927e5b4a4e63849e1e4569e728b84a775db977e56b97923d4978e828978a6e1936e3aba54a30d927a49f966e36e978629d917a8b8e2e22329afe0ef950559bd76e5df95ae828978a8d397923d4978e6e1936e3ab927a49f8af22c0978229a9fea59b83be54189366bf60a33d5976d2a7e43e2a75f0f7c383896e1d76e3d4978e581889e5dfa43e56b97923ab8c229528c363ba915a45a9e729538a6a5e0a2ea5418f565e29b8682881da59b654f426818e3088bda7c98b162bc8dba5e15b8756b97925db8f525e396062278eae308977e90f8eea4569e727f98dbe8b888ca952916a3eaa1860638db292c9506241a0a20e6975259b9aa6677864217e88a6206a1ce6e196d1040c1020d1654b0d5835a5419eb25d455af56b8f465db65030c0a501951c6aa1d055af56ba4370f3936d56bd77e56ba2ea5e08a6a30c830279f9ec65d4835a3cf978e308927a49f8f425e2a4367db978590dceb62c58e0e2f6916a90d55af5418f460f0976d52cc2ea0d0549f2408dca3af8f2d23fd49e23f890252c549f527891656b654356495aa24095dd6bfc3026bf480f337880d94fc3ee0f9877d92bcc9e92b653b0da8ec6254884994dc22288365333978f292fec96207b8f3a2fe8c022bb8b9a0ed6333386a0097fdc11a0d25fc70bf82b60d05faf83e96255f1ce1a1f4a009558c68624691567eb883d53ad7c65f6531f55894e9410c3020e9501f0f0931d184d6b218493a52f1ceb638488861f18666398901e2f1a332833915a2dc9fc5407ce62200901e7fd904194bc3c2531652b53b951e1999505949ce2221c65230f094ad947c3c24ca651b55894f153ad4ea53d65171f187964dc64a705881f5558d56255c8e2255755633848e1a55840d741d8f8203554eb38394e9600ce7a2e850ff0c190fd5c1e43261553a31529b514d9d3a24d9939d1fec7fa60698023889705914ca4202c8a05829ccb69145f3f0f983ea17d5e6b829988a5cd8e2261f54370bf94354d9ce0e4d94ac337296350e8c3a22b049472519e696dbdb6e8409f3e70f5b6f6db9bb614c9b598b2ce0e7e99f5e7bf42e705e82e57eec3020d2a2ca0959fb98fcc4a61239b416dfc8268db50ef92990ee8fc46f71bd9b7d1b2c6ca733651394486be1ba9b81944db8e1b49cc58cfc4de489506b0a49d4a24686a5275c0523268a222cd89d641a8d31889c3028b65feb37281ae7fa8f1d87ace721e161b73679639818c30a1e15faf1ce9daa26c5f07229891a1a1883e)) (q (ReplayFast.packedGroup 6 0x7b14a7729d919a47d51a32239e59466c396464c3c24a84e6b2708b2630aa28d221cc1222196a529dd1a239a83ce0dd919a29d83ca46451a339a91b246883764a39eb20f191d9468d1a20dd928629d91d139ad2ca64092ca0dd92b631f8c7239a8f1a37492924a39f928ab927e49296c24069c121e99209704c02e31c929211a901a704920939ac3764b6928e39a92c9704c42e7044e6b7e48e6a85f9e99527c88e5b352b30daa14929dc03a00ba22650c81f50ddca764b292b229d83763d492d24d692be7ffa2ca7e9829a4569e2a79c8d4678c8f464b643774ac92b647683763d492d10ddc7ee26e8b26010803a3b59e8a4afa2d63098f4637f92da8b19fa639783764569e725279e324928d460f196d246c60bf78d8ee981bc52e0e252af4ab8d264825fff4af8e0e4b45f137c4a4457a3ce0e45752b329d92b28b49e8d7c4df128305feb0f3939d7a3dfea4a852b329d92a27a392b17fcc9ba0088042350a2d638e82d17a3cb2626f92ae4b28bb25b08f3e3bc935a4b48d467a392bd5b0c3ca47652b329d92a24ad92ae5b092da4b283ca476a2e646090aa39788da3af89f60c0a3e24ac8a6a2bd9d762ac924a06aa2f17fac3ce46c504307490417d6d1d24685e8b0a9a2c9795ce5e75d5ba7350872e8b55af7350a0f68b551d30f191d1457cee6794915d6afc5e607d46cf1b39af61af86d26af592f8a8a1991bddcce64b86f6944592f73386e29444a7729d99033d592a129dca765b0c3c247d4a770f292b629d91d95a9ce227964a775a98f4a5b0994230c88620d692da4ac8a6a30789ba4b48a767969e6237f917a8b586824af56c33af8eb64b856a70c0a2a95a2c2ee81b9e3159dc9ba0088042350a2d638d82d1599ce728c754173b09415598ce3637a54170da9e554e5c0220109e2a55882e14d6cc268b346cf6bda2be1ae86ce6e944e3138a4d54a4ce720c5a31d495c3ba520524367e9a1e14f9a5148cdfd27ff4f8b063817a4e54e0316e9dbd303c0861c9841508ec23a28980012ddced622f4b037d683492aac086107493f24d8f525ad92323e292424958dba2c08c0e248892e24d893e2dd96ba8d38e0250382ee2ee87ba2aa52573e2924224d893e23296ba48b96ad48cd23224d969548ed23a5ac4f8b24d8f89493c29a78b523324d893e5ae893648c8936490924e2328f5648b96b1493d24e24d96ad493d242303893624f8f563d4924e4d696c25b18bb249583c6505525724b893624f967a39883020d082ca5988c228dc524f4908c0e24d935638092470f1940d380cc0e24b8b7624d88ca0c083420b28e02596524324889365a0523f052a166856523768d99fa1499a1d48bdfb63839ff1432c2ca0d0508f0b29e2d41ec726895a26664b837a6444c0f24d8c0e3e2cf565ac4c0f8ba92363b5922e248892e24d893e2f38bba0bb87ba3988aa92e1cc322e14aab30889a65a096ba377a37a5a99e3221f835a30d917a45f9cf66408aaa4344b872bd89f62c58c0e2728f8a4328b86423907a42aa2b548ecf4a5ad523724d92333d496b548bc93648b940d3dade8a3da522f49183020d0829a48b9eee490892224d893e40992368ba8f5248c923d48bcf56490892224b893624f922e599968e5a196562ea87a27b28f525a2522f490892e24d893e232922e59e967259482b279e8f5259d522f491922e24d924e48e522f4918936495922e48e52571c19241491c93649152430c09eee24f893624b8302495a2ea0d280ea48e8c7632292422819d863d58e81495cf568f8523b0c083427ee83020d280f680a83423d489367fa902609289a636c95e61058a6d48ccc162c58c3248c925648e92920d6a20579bde6e6c0833264c5e6f0ca832666b45ef0749f9284da12a19085ee2fd83662e786f231a8d0e14885f917bc1d27e4a13619085ee17f836679b5feb9419fba7d154bf13aa0be13e531768183826ec501b0c0a029380c35a3af886e3144ac3591931640694be8ba8ac23d296423d496263cf964a30d88e6585963658b835a8b98ebe29a8e0245e83ca1a095f64ff8b5a58e4ac33d281068ba9f923cf95e63d4962623796425928ac294c963658b9fcf46090aa80f54bf52f96457d4c04680e9ead7cec3c64ff57c73998e62593501b4068d454c5d6464c58f4a53196423d480e14c5d6463d496260f3931558ac2a230597c5533c47672352232559afd406d64648894be40693fd52fcf52533501b3d4a306406522359183ca7f34deb0b28b5d284de661a5a1e9249ce7a284a485175c8a6249a3ea37a86864558372175521f2589173074a4b12dbcb962db410758a9172041921e58983ce48796260f094c67da9349487deb2531961e828410758a917252f8f52587921e48896164d296460d68c2221f83be5318f460c081065928d4678c917a3e783420a6962e745c17e0e2561f90b8b0e044a41952fd17258a94be533df3a58954bf7628c2a22f8bea04496260f0961e52f9d8a30aa42e3d0a52e585963a59196427d4829a) (ReplayFast.packedGroup 6 0x10e843633d80a263b85ea62a44e72688262139864a15d85c610e8cf663b520310a8b8e2e498e633c9fa2885843a028989a15d98aa48d824a8c4920213b88ab268865508ac082627843e3f2903211d8b222cb899222a87e262c8322919408311d875610f8fbe3f59006020838208a48ab26488a9472cb222cb806e1c882e125cc06e933422b635822a63c897243ec37a62c497301b872e933422b635842a2e38b920de98b208a878a633875263ea08a00287ee110843633d857663b89a6772422b2ca8b2e20487121a9408310f807663780663f38f7e11d897262640773f38f7e020989e01d8fd241484762c8822a43e989a2928a46639a04233c9dfe63c50fb017847625cc09e94d407701d808a62698b20278222472422b020989e0178476638897201d808a62698b2027822a4724973638989e3f490523f38f7e2c889726398cf234b8a0a27849732c88a4a25c989a282809e43e40833f490523f38f7e11d8b22020927a6398a4a25c989a28280560278332037527b2c8808233c8d2e34a8a0a3a2a04263c443f11d8b222f7927a10f83fe019805e637989e8a298ea15598ca63d8c4149ec47610a8b222e38b923248cba32b8cb663798ea63ca28a627a1fe15998d63c4a4ba1c5878a6338752351475710a8b8e2e4878e6368756351524b1ab86b656c98cd48dc06a2c98b2e052a461477c56a14d98e9472c47a01586e60cba24e10f51c73f88f71470c52a699519346491c2686854668e51c315c854a70f51936909c461509cad43bd0ee154856214b9b6543bd0ee682852668b50ef14c855667c4dd776d880e2d44ad31f587ae5264833333a4b907ccc563168dd500bc02e00e81f11bdcb8a2b48c051b8d0ee1b899ca6b086ea6ca46cb1b2a51273346cb1b286f51b8d0ee67286da1b89ac9100ca8a100482f20c882d43ec22a0364217133821541ed23641e9b6a14b9b5541ec55214e9c39228ce0e90347e71f988a21d2978902dc14a0948ace02d9abd1e0c9aa1e05003016a1f5100c0661004207013820529dcc1a29d4ffb308949d3f1cbae49e46ff32a86fd1b4c6d28874c472cb8c453d8e2ba0dd4e9f8b083753a6c16a8ca4dc305aa49118ac5d276f8c6a18a41b337081b139acbb23a7473f0bb873d378c94a9014dcf397a2ed352cbb23a64c732eea011311cb927274bcf23b974d1b3cd061359f3688e469b0c0a1e206f45e73b28699121c32e037440332ea086100421702b8215106c5e688044130f193a5042c1d2934404b012810a26b847211b89a630085223168c6a3d58d4d012c6ce042846e89b841a24d8c02079852201280721048d7e26b8c6a1c3846e44c84a211b9f263548d4e2828e862f384863118d4a31c9aea1239929352dc9a12399a131ccde6352848e7248c727224d4b667999631ccca61be4c4771e848e661448711b848212190792f3cc7231184b27039ad26fe9c067058ca62f34c4765e996e6578c466484c736fa9ace6f69bf6311ccb22f344a31288c4637884b612c9971311c4a26589bde12e9c09128c4a2311848612299b5311c4a2662849672344a31208492123999911cc4a211ca4c212084926dd44a331184a212684aa6fb4c476cf9b3a12d9b4911cc47211f94cd079c3ea0c38c0289e851600b81e60734bfb3018b920ea46cf042846e1ab841a2fe86ce3c088c1300c3ea005803a05781cd2fec3ea2fe8516148893631e830e1a94bfb009801600c803a43e869d106c41a1058c5a0058521210e4d214583660eb410b269884293485ae057830e079a27a1488c5a31a8bfa0428f52230410b3d5840a042a3d52fec842269a4d207b837607483ea6bf93420f193dd2f3cde61be4b5f8e1a54529dcafa56b484326983ae2fa8bf63008366210851626b85fd27ec47208686224008fc63d89d46311a4c5262c31680948ab0ca87e1189c6263fe8439211ce8a57545cb3738bf90e5c2e201183067db43770dd91920e583770dd928e47d9e3e29d91f6492836a39a8e8600e802e21185ca3d1892285281f622a898a47783c6470498b4b68bce4af91da1ee90b522ac9ba8b5927e2d745cb21185ca4929f59211c5ca4ad8a7647d924a4a18b9e0da8e6a3a1a2d27e4a17e7a6a2b24a8836a3a180223218042318892222a8e420b5898a21189fa74391ca1e891c527ec846743832a6cc498b3a18d4a22989fa4ab9b2e0df9d31172ca7647d836a39a85ca25e8e863d645cb47d92862e7836a39a8c7e31c8c62254a0560eb8dda36985ca49c898a261899a72e498b724898a740528747d9ec629d8e868f8524b47d8a763a183024a1924a47d99924a1c3764a34b572d487322d5525f29b957d22ac36a84d892226e8c7e00e920a2d788a64a1484732180421a8925e3b088aa21152874a496a64a18b555a9c8a61c8a0e14a4c8a626e8c7e00e8b524a1c51e85a527f22989ba4a18b561c8927e20f528785a927f16b89b12d7c9ba00880420b4a3ee2d7524b78fa3e1482cc2e50551d337288ea3ca519b7a68b9e)))) (q (q (q (ReplayFast.packedGroup 6 0x264942d08ec2060e38dbe04e80a2635807600298c22fd8bf22e389aa6368f3a212839a62a958a63984aa08e8646276814a0f4c382627423b0e38b8e2e4a22a23f874a1e195962419581081c2060a083d262684a657783d262684a60a08dbe04e800a6308bf208e98e68979ffa52b423b0f4989a12982390f4c2060a08dbe04e80a2635800a6308bf22e3a2228448d0663984aa5778f3a7fe89aa26494a10a0c00a63084d2639846e133823b33b8249088c3321f842070818dbe04e80a2635800a6308bee2e28b920888aee2b7825e1968992133989a0d283325154223081813a02898d600298c208898e612a8cee08e82821338992563428312a824b32880762c8824908ec2226398cee12a8ca201d800a6308b22372823a133824b62680563fc8fd24148d2a34b8e8a2828a2263c89de637423b12a95c9088c13a00298c234184d2888989a12995a5081c20626a98d9081c13a0288bf62fc8b92232884a0ea951e24094d504ec0a200298c22fd8bf22fb8b8a2e485be16e85b62bb98aa63683b6212813a0e68206546413b00298c216d85ba63698aa0e6800a6308b2a2fd80a22fc85b62128b2e63598da1fc98ce1aa845604e863a2e485ba0ed8b8a2fb85be2bb820652a94c212a91de21e98e67838f4e555420700298c216f98ee16e98aa2a998e204e864218e8b922fd85b60ed94ae12a84a663989ea626413b02898d600298c216d98da25f8bf62e485ba0ed98aa0e6952d028c00a6308bf62fc8b8e2e480a2092813a081871201e98ce5e182221a385b6636878621483b61d388d626ba23d088c24a26b813a081807a0928b222cb82d61958b920988349081c13a0928bde081826a310420700298c2092813a8c598b20ca9f86626820626b8655081cbf62e485ba16d98aa0e998da08389860e692e619093c504ec24a0288076627805e10f989a129813a6398ff23f38f7e10d98e66268b8e2e4872e63c8ea63a2820662a834a088833208e930a09798e104ec43e62684a6627805e09280a201d800a630958a62a809a04e8282081c33208142830f48f723dd8fc2101a0a631298f23d787161cb98ce0a098b110fc24a028800a63083e62fd8bf22fb8b262c88b2e2e38b9202b84ce10f84aa6398d065628a4a88e846205b98de24985b601198da0ed878601b87161a198b263c8b365df98de6278b2263a8a8a5ec9852241954510fc24a00298c202884ce02b83e62fd8bee2c98b2e10d872e01b804610f958a05b443f63c8b8e6398ea6211443743e989d092c076632849a2668436627855208b90de87f4097632989e154822e126899a01da1fe3f08ffe18885763f38f7e3f29032017800a630989a0cc824a1f880d2341874a025846910dd8ca266849a2c88b8a2e48436626834a0cc823610e957e15598ea8a2843e63798e62968a224f4443b6268056632849a01d83f213e843e63aa20a1558fce10e8f7e02580d110fc00a6308d0601580762c8a28a32f98de32e84063f28fce40c8f7e1fa80023a1995910ec49a0fc83fa3f28fc240c8ffe1f886221d2857652f4437632899a126807600298c20f9923662a821a10d957e13598e632890de0ff4437632800a63083e648d98aa08680ae266849a02880760fc8b2215598ea8a298de0198cba1018fca3f090323ff843634184d6118857618c4437632899a639843610e83228c587ea1cb8e8a63c443b01a8b8a04a811e0998a5110dc43610e8116067443b01a8bde80782663104437043819d100ca0a288a04663740db0268212036424b63998ca62783f213ea25908fca2257040a302898b20ca80a28c5823d090d8e62e398f23a98e8a568423f01d9421028cb220b68b922cb82e201b834901dc6ae1b686e61ba86b663598b263c98ce01d98e612a822a6278b2e77791ca63780a2626422b01ea4cd028c08263a80766398a2215b8401020cf1220c40772ca8ea1002c42a1d5800a1ab86da1ad924a31198d620498cd002c4762c8843e3f38f7e0028cba32b8cb632898de63a98f2639a28a292989e626805e027822203680d2282832e2d398b1002c43e3f38f7e1d5847601d98de0198082627800a1d498ce0fb822a48d989a027824202885c226a8655028c43e3f38f7e01d98de0198082627800a1d498ce0fb822a48d989a02780a208d98c908ac47610f8076637806662a859e63b875600287526338b2a1d28b2e1aa8812635899208a98ca153858627e422b2e485c626a8f361b140a311da20d002c082627843e01d98de0198fce3df8fbe4018fd61d5847610a83f208a98d648085ea002989a027a21610d8cf663b823e62a858663289a2195820209a80a108fd89a637824208f88aa632423f6268bf618084ea08f9ef62b38dde80582364ce423f62698de2e298e22958a1e08f933d090c20209480a30368a1e638400b17a84e6632800a161824209298a9002c43a10d8c4e00280a219f98aa63383ee48d42432e38b92161858a62a98ee02992368568ace8c498e2090919517ac576) (ReplayFast.packedGroup 6 0x77384ca1ab870e62c8346630878a63380520cb8fe202787523dc902e4fa80d218687e102dc11e02d98d621d800a62d813a08e807e2c88b2e2e480de0d282d5037c11e00298b6037813a89584c6081411f00298b6037813a634873208e98d601d98ca868821263a855e08540b708f800a62d80de04e873263c871a6338de66348bf22fd884e1ab807663283e22e38b922f7824289584ca458989a630875219e975a3d98f163f780b604798ed090c46e6358076632800a62d80de04e98d2263873263c871a6338de608e807e1ab8b222cb98e63268e8a3898f6e40d9df908fd8d6227823a00298b663580de04e873263c8eda63aa1a26348bf22fd871a21398ce2c88b8e2e49612383961a3a984ca45898c21d495fd04ec13a62c421701d98ca00298b6895957e12d98e5081d8e663098d200298b62e38b921cc871a63c8ea6633878a3a2875258240df00298b62c88b2e2e480de08f8b222cb80720b840df6358b2e2ca8bf22fd820621386a21d2884a246876e6308216037989d085c07663298d2263848200298b60f8a16263a855e08584e248d98e662a8cf21618625085c00a62d807e01d98ca634898e2c88b2e626820e0b798b20cb86de506420f2e48349081cb2a2cb86a6081820e627800a62d8b8e2e4878a092989a01c84c6105420f63398d600298b62e38b9201f8242634878a1ac83d21328421081cb2a2cb86a663398d60838b2a2cb86a6633828262798d2090989a00298b601f807663284b2081842208542076358076632824200298b685898ea15783d213298c21d482050f4d89a00298b663980965c483872c88b8a0238a59090c07663298d600298b685898ea157807e0f884e248d98e662a820e634898e12d824213198c233c85861d48625090c07663298e612d800a62da3620904283092989a6358972037424b03198d600298b60378b222cb8b9208fc086088c34a0b7421763980c600298b62e28fda6378a5a2889599083c6b263442071ac95e9037c38662c407700298b6037a0f662c80767c9a37e081407701d989a00298b6037a0f662c805211b84c213798c263498e60278cf208398de28884863dc8fd6110874a1d49dba633420f027800a62da0f662c80522c89db27668a0a1ab871e12191c663340df01d800a62d8b222e398f2083821211b84c213798c263498e63a98c9a3a2808e6398cf2626809e00298b62e298de296805a2888d32441910e3f58f7e11080de1e787525c5871a633421300298b602198f26268b8a2e3913210798de6348cca6398ea62968e8a12f823d083d8d201d989a62c805200298b62c88b920cb8346083846e13084de63098e60278cf23268e8a27598de76c8a0a5de420f01d989a0cb800a62d8b2244c98de2cd947101dd8d200298b61368bf62fc8b8e2f7807620398f25e0a1928958c0e3158cd61c698e63a998d63c598ea633884e3a28eda57897da591849221787f2630981a63680ae888892a11942076278386635407762c98d200298b601c84da2c88b8e5e0a25644c8cde63998de63c8ea62cd8e8a5748492630a31601d41fb33ca4c504ec37e635411f1628a3102dccfa081400b00298d1028c26e31040972c8840101dcb262cb83e602b80462fd8bee7e1811e095816d019ce22384963d015d5fa38395f1002c00a630807602898d601598ca263854e12680b60198fca3f090323ff813a188857607e98aa16398da589957e1b3989a025833210e42072ca8b2632fa09107ecd0663598ca2639df676f874a13587e20cc989904ed8ca0f9813a62a823608b989a48d989d04ec2020828212087989e62698e201a80ae135a241019c056632849a02898d615380760fe83fe0198cae63a40b701598ca126807602898d615398e632883fe3f08ffe263800a63083e602d989a04e923662a821a18d413b0288239019cb22019805e637a28a62740b701598ca12680a2635854e0fc80c613e957d015c07600298c20f98b2a2c981fa63b8d0e085989a01584a6088897a02d8d723238c9232f8cce10198e663c8fca3a290320cc87e902dc22225e800a63081fa63b821662684a6015813a02898d601d91de0fe8fca40c80b6134820689740b7028800a63081fa63b82166268056129822263591de01d83fa08e8fca44a904e40c98ea25e8b2a2cb98e602d98de08398f23a28eda1b487e6633423b0f498d5083cb2227b40b700298c207e98ee085989a015807612980a263591de0fe8fce41c98ea2888c961bf989e63880b662a809a083a249088c0a2635899200298c207e98ee085989a34383e62ca8b262e28b8e0888d723238cbe3338cd263998f23a998de2968e8a28897e9088c0a263591de58942071d2822107ec13a00298c22fb8b8a36f82060e3823a0a084365628e026398cea12a843e2b781fa095824910fc25e19644370a0823a0818dbe04e80a2635800a6308bee2e298aa2bb843e6398d06888989a129843510fcb8a2fb8dbe2bb98aa0a0823a081813a02898d612a8437)) (q (ReplayFast.packedGroup 6 0x36e97d23a7835d268cc668fd84350d7d47e624983e4b3903e2ec8d468c1a506576956a349835d266d89260f985a61b8e5e3af903e27d8a6a3518aae37296b65b489930ee9569263e17a91b8435262c92226c46f702e8b8a30186f692949732628971019e0fa55f40570198055262c88e21896ed261c47e6ff497f3b8852a55f49735b8887e5c2454b6799b221529ae1110c442716924214e9b9d249c84686248ff2c89fd277b48e337b8e81161e22a844827107ec58677481f9235c01200981a122adc6a1649a9521ecec221348670168d3514adb6e219887a14a855e6d9487b6de85466d448676dba10215a9c4d09dc2762199a361579a51219c5721569c9109ddc82692856273c415f0578275217c152293403700da275212cc328ff452f464884a217852e470485f2129c661569a2d212c55e1588532688484700c801a06846df1b79ab520cc5866f4480f2c88a9d1fcc01e00f82e11bac2b26f99d7292646ab1ba86a91fac15289e47e780e81cd1aac6aa6da47575b485ee0748eb9111c446262474f0f193690cac3c64d743271d383260ca997d1d3d9260cc9add137d0ee137474b0d68391059c51693481660e943933af84fe240839282d471f23e8912538470f1c3852e1529af11c3d9e214c99e9137c4de1c3856e4e8470f67d853e68646fb1be965623e96511bec90224396c91bae29e6d585326e746df1a985326b146db9338c051b4cd1233f84711b3c01686346c7337a09d1aedc8674085566e4407301c84151acc53e6bc46ab8a69c391a9dae66b685566ac46a36ba9b0a14c9add1a4d63a585964a1a3cd4623e922d19fc24a92fa11519ecd068889f9d189d59257786262438d45192c30a4558686923462756495de9508916189441b39e83161e3975210683b118dc2ca0d3463307c9dc237781f2420462778f94ad188dce66ea86221ba86e67479da26c546237399baa1ad9cd1186c35a6ae46170c383160ec898a39f9dbd02dceee02d958517ac69237e45c717184a612c9b75171dc8e1279b99170c7a27b2459f7b79bbd163c07a8709dda139458b2b78ae236f81aa7588f2d056cbf693b9d520568271154c012191840a52f454f0c0833d139cec621444e31859591137d0ee6de9c4614e9a41136e18210544d37718789133c88221896e90dcc51e370851a0dc8c05131da861249a81121db4a70c856e685445711584866d7854a680448715b853e689445769b9bc614e9c71110d242152856e6d5443f7549e1110ec7be183899d10de2d64509da5109cc5689144232f48bd62f08a95101ce3e7a5440355983ba51e43ff51c83ba55643fb0ef93050fcc3ba55943d353b83ba508438723c9d5d0d1c3c64c6432f0f1932d0b7c8e27e942ab29a904675742830ac82a2514424b0058d81090e34a8f0423f0c0a4fa7e5400735e800508ec7d20aa8e1a6c442333318cc22d4422f1e7979508ac3c255942277b9833d088c3ca4f2421f308835a7c39fa5086c3c255a421740e9055084c10e18f84f9081c7962198666731413b52ea286588411f3b58ac1037c5d293440b75658912524409723788e65ae40833578a8a36840771d38d45018c4ee11c957d014ca1a56e404f131a221002c00a62d804e895800a62d80b6013808263c809601498de63980766328b222e398d23a984b63a28062037872662c8b364e795d2043832a51d406300298b602d808263c98e66348e8a01d98ca2e38ea6018989e01498de33598ea1588a8a58c40df00298b6013807210940832ca8b22337872a0204097018989e01d822e63240833c08e51018c00a62d804e01d98ca0f8923662a80820868061020c00a62d804e01c80b65db98f201498de6398b222e3822a62c98d23a98b361bb8e8a5cb406300298b6013807202d976e63c98e601498de3278b221ab87261c398d262c98ce3a28b360188de64e786fa0998a1a6384053639800a62d804e01c80b601d98ca0f88b222e38b9276c8ce229198e20209236827841e5db98aa1c384c604598f23a9821e01440832c8800a62d9db20138a466388ce2639807202d80766328b8e2e4989e08c9d9a107976e1c384c604598f23a9805363498ce1e298c23a287524dc404f634989a02d800a62d8b9203798b20d1832e01398e60148082627807e0e180965db941e1bb98f1020c00a62d8b220238076632989a089805201398e600298b602d80de62c832e2e4834612c8b8a6378a5a4008a222a2941e63a86ee02098f1014c04e639989a00298b602d80de62c832e2e483462c88b8e1ca98f23a98e8a51d8b3602398dd013d89a00298b602d80de62c832e2e4834601d98ca12c8b22014989e01384ca4f6811e1ca98f22cd9132637411f002922662d40df2c88b2e2e480861c98221013d8c2027804e01d98ca08984b202d832e0348f72037811e63386ba3f8411f2ca8b2e2e38b921a98ece1a840df01d98ca12c80b600298b61ab870e3f898cd014c00a62d8cca626807663284b202d8b8e2e4807e8998426) (ReplayFast.packedGroup 6 0x2c89da62d484360228c5a319821213b82be558a3ce142815a3018a7275490bd142c92e06f42bf76984ee0af821236e8b0a3d18c2690b84363158c5a3748c663178b520228f5603b8d563a78f522c88e821bc8ee235195c657795da57295be3aba21a56481c217d827217f8e9a20b9e0513ed3d60ee94a513bcc2690b843691b8c5e3168b52769808a06e827e36e8b0a3d183d33d48b2219f8ed257d9e9e29b8822137421336e8b0a3d18c2690b84363158c5a3198c5e2d49da602280ee06e8e9e3d48f5687b812a28e9d86009802a3a08a7243ca16e2c895628f3a1a503bc1ba3098f463a78dba2c28f5690b8b22191a3da08482420f4850a769843602282be3158c5a317823213e826603b84ee558a09643c8f5236c851a1379e0913bc64613ba4e20fc8fea0d9a135142c24238f89e68ea43d390b8c2608482423d586468f681ba3d18e9e36e8b0a3d48b22350a2d60b38e321cba3aa26c82660968db229b964604183d21428fea4ac893e351a37a592962e8869635142c3f25dc84ed0f4d0f2782435f1dd877a771424376d8b55084e42e3098f5619181ba36e8b0a3d48b2227789ea8ed8242084a42e309827e1918f563d489de27aa3da06e8f463a790f20f4421390b8c261918f563d489de27aa3b606e8f4636e8b0a2c8821213b835e0fc828a0b443f37718d123a0435f30989ea8ed8b223178c7a10d82c7817867d084cdba90b8c261918f563d489de27aa3b606e8b0a2c88211090c4fa084ddb6266824106ecf523d5a42e90889de084a42e309a4221368dba3d18e9e3d58f52268a506277827e2c28af25cf971a5c8959e5ce973653b971229a89f63498eae2ec81ba5968642171a48109fcc263d18f523d5a42e1ab898e0d789de0b19842623985e09f95de1f38d268e49d0909fc27e90b8f563d486ae2778213191a30680a810e084830613e84f692a824109fc35e3098f460b1985e3068f566238e1236e8b0a61ca42e61089f62ec8f521ab89de2bc94821f483f2577864627aa3b60a685fa2e0850a456916a459909e3e5909a39a8336288827d142cf460b18f56623835e384850a61745fb3d182c63d5988e0d78e12520985e31c913a794850b8d996490fccbb23498e920338a3645142c70fc850a0b1a45d142e42e30986ae0fc8f562258dba2bc8b0a61a983a27d835e3ab8f463a78f52268a50655981ba5ac821213689de19095d611c985629a898e2c8a3b60ae83960708026185a1ee8f99dc624a8e5a87c8aae36f85fa14288c1185df9e09c8d46054879a1aa9641084e42e3d58f52277821276d9af50fccf56309889690b8f521ab89de51e86161e787ca35195d619189ea8eda4be7a183f1185cf56309a42e225983a6158dba2c2986a0d78eae3d486ae27789a23d18e9e2268402185864627a81be24f892e8868d4527ae18280046173098f56225985690b8f521ab89de0d7898e575861673c9cee3679f15185e42e30984da3d58f5227789a23d18e9e2c889ae26984723e9a3ba78f8615225c35e90b8dba2c2889627a982e2ec89ee7fb946d27be3061708d4527ac35e90b8dba3d18e9e3d58f521ab89a222589ea3068e5e3ab89de2bc8a6a28c8b6a2ec8aae36f8dca27b89f928cc35e90b889628c89f61708d468c19fee5184a3390b8dba3d58f521ab835e22589ea29a8c1a1918e5e3848eae2778af22ab8dbe37289ee7e2a09a232913a794a0763b949ef19187d21e88d468c1940e24aa08e0969f7127ad8222ec9eca1f487a2519a30635148970d7a42e3d58f521ab89a23d18e9e36e8b0a27a889627b9821225e42e36e8b0a3d18e9e3d58f521ab89a20d789ea22589ee60b48970d78c1a90b8dba2c28f463a78f563d486ae26889ea29a889627ece123ab8c362269eca7fb9e1e2d8946245a8bda941835654f489727e835e306a42e36e8b0a3d18e9e3d58f521ab89a227a8e5e3848eae2ec8d267e29ed245788ca372885622589b219095e527ee42e36e8b0a3d18e9e3d58f521ab89a20d789ea56f89ef2ec9ec927ace5e3848eae2bc87d21f387a257195ca4f795be3518a6a941830a7e79f6e27d94ae09b825a2ab81ba8318dbe56495aa24aa0e9277cc2681a823210d49db3ab8e660bd8912797917a45f9e527a98ede3baa33a85341bb24581ba581435f3d48f560d79889275d57a0ee948d266e2d631e8df219f44db8608dd68d89e950d7cc2690b8f523d18dba2bc8b0a0d797d23d586ae2688e9e624983e616986e39789f629a899a55a83ba51f89d636f8dca5ad864224789da2ac81aa17e850a2b089de35595da1368d260fd839a6f049df80aa02e0bf82c60e549db3d48f46624a42e60f985a397835e5f4899a55a83ba51f835642890a63e790e635295da80b829a9268ac1275ca6a27d8bb23978c3680f8aae4298bca43990d235282ea80a95d9266cf526168dba2c2986e29aa42e60f89f63d1989278f9f924ac8d465ad81aa372890e2af435f3d18dba2c28af23d4a42e2668c261fb9d8a3d48f46))) (q (q (ReplayFast.packedGroup 4 0x90b8b2200580b202f992e3a685161479d823018c5a31e883610d806639140bf355957e7c5a1964c540b30048db22c8a3ba402846264b8d1257d8772019c2ce1cd401b90b8f5630980ee3d480664469fd209c801a3558db218a84de55f9f16171999a66d849a654401b30980664469fd209c815a90b8f5603b8d5609f8dba2c28f463d48b223b880ae2698db201884de3a6801a229881a02c401b0068016363810a86940b31df821102bcdb2497406790ba3b60568f5603b8d5606e8f463d48dba01980be099a1ee04a80ae02c9d86238a3be8e5872e29b806102fcf5236c8b2290b8f563d18dba2c281ba03ba3b6019815a3d4827e0848e321cb89b202f8d560b140bf8ee83f224d80be0c742c7018897e7ad8a6d0afce9a20b42133558b22819a3be1bc8ee2567406790ba3b605681ba3098dba2c28f523d58b2208480668e282c5019c212019a42e8ed815a3d580ee3558dba2c28f522c8872e26c892a246835e36c806225fa26a29b406790ba3b60568f5603b8d5606e8f5236e8b22099812a00980ae4448e7639187221cb877e11c806624a891a145421336e8b0a3d18c26316815a38f8cce317a42e8ed81ba09f83d1056cc263d18e9e36e8b0a3d4a42e) (ReplayFast.packedGroup 3 0x3b801a36e826e09a89ae02fa42e3d58f523d1827e03b801a1908dba09b826a26b806636c825e26a8e9e64b83ea07380b25678dba006826a26b8c263d48db264ba42e3d5827e03b864209b80668ed8b22042872210d8c5a146883a0dc410b90b8f5603b801a26a8dba097826e09a8f5236c8f463a7827e19089ae019992e0fa81ce02c8d5606e8d6613e810a6749d060cc93dd042c0ee00689aa3d18e9e36e825e3d58f5209f864209b826a26b8066073a42e35681ba48540b335580b2356810a12a84ae11f9961042c4c60e6994e6e440b3121a1968a9406736c8dba2c28c26)) (q (ReplayFast.packedGroup 2 0x26b8db201980b20f981ce78280be04a95da57195de57295d656f86265648eae79540bf02f815a6ec8572681415b15a856e698412b3558d5a04a815a12a84ae15a99ad056c15a6a1839a6e4415b12f994e0e6991d04ad93612f84aa655410b367970502fda726f2856674b40b390b8f56) (ReplayFast.packedGroup 1 0x6e42e3d580ee35581ba09f8f463a78dba2c28f52006864226a825e09b826a)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,141381939357200680925007990306),(2,55399466),(3,276136600307031751799606276),(6,28639053969),(11,13423693340815),(13,83597),(18,3483441563472314004),(19,15828877396617),(20,3608797902843972136),(21,8740316999117356),(24,15966584522796),(28,24203315849),(29,24444170803),(32,6561154026616150029),(35,55675557),(36,15146926041733),(37,17478118047287),(40,29574374025),(43,4546255203561707560),(45,4582072756907572776),(47,4259573763872444461),(48,15832234676391),(53,3840672102620681),(54,4758337853920645636),(55,25009409679),(56,25807876639),(57,14661586334353),(59,28639056529),(64,11634166278277),(65,36908),(66,4474619266447233581),(71,129580),(75,13766483845257),(76,12806297577109),(78,8949633556176428),(79,3908838338076685),(86,4185964751536282149),(87,7330467011696779),(89,12805221465750),(100,8811239531946125),(103,73869),(105,8811239545853579),(108,80637207133469539620634987596804),(111,6838846670840452),(112,3500961728144154244),(113,14321486209675),(120,3735817413582200452),(121,13081709985412),(124,34154072750),(126,1893767015942594575),(127,307625210509685375486410262),(129,3392978336688664117),(131,55390856),(133,164667),(134,33864349761),(135,4406026038945804),(136,21246280222),(137,1792257901245116261002),(138,33327476801),(139,2328763736210811415065),(140,31332874453),(142,8595173534886425),(143,1792258112626897789572),(144,15146925779621),(146,24199113355),(157,8316454733639725),(160,7472301440264725),(161,14816060118673427),(165,25146241683),(170,151256398062362725799429958170),(171,141381939357543657493976585222),(175,7755020648674987),(182,28501422229),(183,4406377164338744),(185,5677776621934225425),(195,49888915),(201,11702210941977),(202,24196966425),(203,8736601314180121),(209,6344063994313753),(220,8812202962803883),(221,105667),(225,11056284545346095),(228,2291984497710488090),(229,917802228369371332678788),(231,10066995192540174),(232,2309813579994122501775),(247,11056284949038618),(252,1201772849801370405523094),(254,20438859288),(255,28495654996),(256,33327493240),(257,15766344002196),(260,33323806745),(261,24203315844),(262,17549015994527),(263,30645766788),(264,1154870302116011849228),(265,121575),(269,32809003720),(270,5766898775894548009),(271,17209452210829),(272,8315216172445741),(273,1755797816258301607570),(275,1007656878432833691275938),(277,4258094783294110765),(278,12530342776454),(279,15829952975015),(280,15828877659782),(281,15829951401606),(282,15829952974470),(284,15966584522793),(296,15966584508457),(307,8738530291384893),(308,4438944934575039638),(310,7755225998905509),(311,8315629300946989),(312,6133634352569389),(313,8985096728695962),(320,10492233332577802),(321,10492234943714826),(323,4511881036657417882),(325,25010198154),(326,31455796395),(327,31452649098),(328,31455794826),(330,8316454741559341),(331,8316454741547053),(338,2180108499150053595668),(339,21380802696),(340,1783395803992955359365),(353,3284824957994738316),(354,257992979207228885844251915286),(355,316253494454461093876841388678),(357,1737170469836129591343),(358,2198555448270330287631),(359,28672815298098),(360,6903389177123720206),(368,4477021453315637),(370,17556538482335),(373,17549419703989),(375,62740111),(377,32812922551),(378,8813030826407605),(379,3483476473503891089),(380,8951012270366371),(388,8737700825825841),(390,2255887531376670258),(391,6767375970229289),(392,3429363182604941365),(396,4584399398148332712),(397,28635902600),(402,1783540166366877539481),(411,14539545719369269),(414,8210557758951065),(415,1182753860344605956975236),(416,7516303142908367898),(419,6412299902691899),(420,4583129114574385708),(422,3843905729190507153),(423,12806297577106),(424,4257602199915354644),(425,2179892327468521247764),(428,2179891545427051039252),(430,4258095195590520877),(432,8597929985124405),(433,32930613901),(434,16792832002101),(435,28501420683),(436,8142044708023337),(438,4511354094763977348),(439,2179892327468521244692),(440,16792828323893),(442,4263160526952986),(445,4511353887800238223),(446,3357094071376838196),(447,11407237869474308),(449,8326480686645),(451,4257600687010240020),(455,3357022184479157812),(463,3886432712993730489881),(465,4404040798633028260),(466,4476532222090797),(467,8949219376785433),(469,1783539743326548072581),(479,25549431974),(480,6803183414632107),(484,16930540701334),(490,4474338760936452153),(496,23380216293908),(505,3501490389229839492),(506,6556063871863940),(508,28501427861),(509,4258096022131628091),(510,4548368743013608000),(515,17419637986458),(524,1737062235410834150415),(527,13081982624938),(528,13081710778015),(529,75405),(530,14680278366460442),(535,16106311734925),(537,2165426927223971337),(540,1155014416064719907354),(542,8914590545564826),(545,4477016615448117),(552,11971292707461705),(554,2198555242800705986090),(565,72327),(575,33612212877),(585,28501420685),(591,25954172462),(593,17136296487583),(604,8879680917633588),(608,25550741569),(609,3392554749162181157),(610,13288141054111),(612,33864349721),(613,2254040225876890908720),(616,8883532837513379),(628,32132136591),(629,8954169065012348),(630,2292234091281279519),(631,8883535525286068),(632,28506688132),(633,8037183764400777),(641,15833181032070),(644,2300445387566697493142),(645,25550747299),(651,5911824375046506504),(655,8671395412546198),(659,16106311734922),(667,8316454739974189),(668,31461054090),(669,11689812091492881),(675,34013014676),(676,1611500467848723836206092),(678,2632502502866713606156),(682,30645766805),(683,1173570164624520418374),(685,11759150178276366),(686,520199608588817691063318),(688,63532),(690,8984613942538896),(692,3284542377171382814),(693,8987161402359450),(694,32130567823),(698,31998186126),(703,2254473452291820688518),(704,15970888659592),(705,15970754437768),(710,917894696594267584400516),(711,25854790888985),(718,11970670340647492),(719,11969020535539732),(720,11970670340647444),(721,11970670339852308),(722,7789308166874244),(724,32806906564),(725,15146924731045),(726,34013014681),(727,312561662090451577768747542674),(731,8777910330937992),(733,25819444349),(735,4477021453314601),(737,832476018731502141739542),(751,25854794034713),(753,2256061597810978357),(755,6768205724679711),(766,8811238468959898),(767,8388131031955086),(768,25546276491),(771,25411275413),(788,1173568190860884732442),(822,8313700577473049),(832,31865277077),(836,31059431062),(837,25543126155),(846,213845),(847,4494115958587740834),(848,55937172),(849,93238),(850,13237654818941481),(853,33347178664),(854,8739490763428382),(858,591367652369285510092314),(861,16318114931866),(865,64326293),(867,33737496202),(876,129261),(878,109264),(880,53304491),(881,3465180459479367737),(883,7444423326557568022),(887,34154060974),(888,4601074728259382937),(890,16796192172697),(893,4548368810390939288),(897,3500504126089405070),(914,17350658468020),(917,2183829458319077417),(922,1990149272467577810226232),(923,2319560567160327459490),(931,15146926027397),(933,13237654554444343),(934,54105771),(935,66684561),(956,17551704288921),(967,26267917806702),(968,26267917806654),(969,13449173906783279),(970,26267916753982),(984,34142510222),(986,8600680110843048),(993,219921),(994,17474107496973),(995,215833),(996,168729),(999,213789),(1001,1040888705965631709200017),(1002,219933),(1003,221981),(1004,17074569464008),(1005,8744173873717),(1006,219935),(1009,23376992438297),(1017,199467),(1021,10915890115400217),(1022,26130479634497),(1027,213813),(1028,215861),(1029,548644650502140644844564),(1030,22724555409),(1031,6414432741911568),(1032,22586360369),(1033,6838228195553937),(1034,196407),(1036,204601),(1038,211771),(1039,17061146165),(1040,12047289496209),(1042,2254513278874835482),(1047,13268983380734000),(1048,222017),(1049,3842321375841801),(1050,8527906587371157),(1051,28640880777),(1052,207685),(1053,208709),(1054,6204153847115821),(1055,491976252709082385125956),(1057,217929),(1059,28635905689),(1061,13483184410630726),(1062,219981),(1063,211791),(1066,217935),(1067,1755617073034107052073),(1069,8744182524472),(1070,2256098365818300953),(1072,219989),(1074,28635902614),(1075,7732335187937758230),(1076,7588219999861902358),(1077,7516303143849202714),(1078,7444245549811274778),(1080,7011619336587609122),(1081,215929),(1082,26130479638593),(1084,3501596492101915268),(1085,7155734524663464994),(1087,16933217178247),(1088,15146925762692),(1090,16929593823879),(1093,187185),(1094,29583807109),(1095,33484296375),(1096,8775229330510472),(1097,191275),(1099,26757124263),(1100,51728549),(1103,13081309175465),(1108,8600684414210229),(1109,13081847360166),(1111,591423245649162930270268),(1116,13080230441617),(1117,3876132708717076),(1126,34288006815),(1128,4477020783280695),(1140,13449173369913903),(1154,17414667204255),(1156,6556824355235372),(1158,22590074920),(1159,17546996429457),(1160,6838367380127385),(1162,28494026773),(1163,4477021452532795),(1164,15146911080077),(1166,23386452014),(1167,14179603914381),(1169,23393754129),(1171,41759253),(1173,34131213343),(1180,66160237),(1189,917756237926429680013444),(1196,25953123982),(1200,4258307123239483448),(1211,10464699366936),(1216,10464699625485),(1223,2328764795595381860894),(1238,17350650070681),(1241,4548368741393558032),(1243,26130210396717),(1253,4402985749447536281),(1272,1196551429484893186896529),(1276,7261679217876618),(1278,14252096446097),(1285,17415606728351),(1292,25144671897),(1293,2309813013807095421572),(1324,40183831),(1327,3284824958128164998),(1338,2328764796002597368885),(1343,33468270233),(1345,7436158243466800),(1347,4546042854865141307),(1349,6768202503454263),(1368,16793505459893),(1415,52769425),(1418,8330916686361),(1432,17139789556377),(1433,33471426198),(1434,3825468013987003935),(1435,823534562519113306608520212),(1437,33476150936),(1442,1173064704009599479321),(1459,13378805572876348),(1460,24607800977),(1461,25550470806),(1462,4546044366290186777),(1471,8950049109503552),(1473,17069317870156),(1492,34288004767),(1504,30648126089),(1507,7009926146103710212),(1508,12674428244881929),(1514,2346201817042747686455),(1521,17488064310828),(1536,17551704288918),(1585,17209452235405),(1597,54878861),(1611,8316453934667821),(1613,4259572110838493225),(1616,33471426201),(1619,4186036773160776233),(1636,34274623129),(1651,24203315861),(1686,4258096021049998381),(1725,55937189),(1726,8773990497479318),(1727,13357122403993),(1756,17548613347993),(1759,16312198585515),(1761,2290824721524350484),(1762,13288242442288),(1769,28639853237),(1775,21594709194290),(1785,45665790517),(1836,28494080653),(1842,37558921),(1848,3500820990654745732),(1861,5119331438384654353),(1872,51182189),(1874,16654588274325),(1875,31588436629),(1877,1155105053072296013879),(1878,2310084147881922356378),(1881,8918445423950011),(1882,26749511816),(1883,5984022775561750540),(1885,1173570162493812407343),(1886,8847113526539938),(1887,4584082121400360090),(1889,33073499286),(1890,57774737),(1891,6795093470842489924),(1892,4475677003494018184),(1893,8883532694874664),(1894,51734693),(1895,53310635),(1897,64072340),(1898,23801450149),(1899,62245035),(1901,52529829),(1905,8669814325333654),(1909,4313690218268815022),(1910,6838640511356036),(1912,5660923447027194394),(1913,31318429321),(1914,6697975103971999),(1915,17209452206724),(1916,17144231334569),(1920,33887214314),(1923,17074301029544),(1924,39131786),(1925,17486885510315),(1926,25550470809),(1927,13378805574973500),(1928,17549015999641),(1929,196417),(1930,48050836),(1931,41759380),(1932,51304494647),(1933,196477),(1934,28506688149),(1935,49114783),(1936,215893),(1937,850138279326084241416),(1938,1876493624525753364),(1939,16449638322343),(1940,213885),(1943,26267917774367),(1944,26267918565943),(1945,14593138176658),(1946,17350649800821),(1947,12939161532441),(1948,211839),(1949,31855302285),(1950,4477021452532756),(1951,21380014731),(1952,29712019103),(1953,25952075418),(1954,8606197249561),(1955,591423245648336684886588),(1956,6697975105284778),(1957,32806906516),(1959,24199113357),(1960,6901805881992699433),(1961,215863),(1962,14383751438991),(1963,21380013195),(1964,25953123993),(1966,17135757513375),(1967,28636441241),(1968,2687810404523217478),(1969,34274623126),(1971,1736990112672211292710),(1973,211767),(1974,26267918560799),(1975,213819),(1976,2292234987865406524),(1977,3500503712831706249),(1978,2292129433137478712),(1979,27017948305),(1980,17548613347990),(1982,23381431069209),(1983,23381431069204),(1984,15212957494965),(1985,13288005790383),(1986,13378667592840757),(1988,1155105404916018214456),(1989,17069317870124),(1990,13081841052814),(1991,13288005790367),(1992,22279223282185),(1994,4406377427791897),(1995,1173624313787094956088),(1996,16797136153241),(1998,39868433),(1999,16378903742094),(2000,13237652943826473),(2001,1921962380580056539790),(2002,185097),(2003,750631223547800872388947478),(2004,1792492405703832046724),(2005,13237654554439209),(2007,195413),(2008,40177799),(2009,41759368),(2010,27019522705),(2011,3843903803834835594),(2013,33484820597),(2014,64828052),(2015,5588619561984085017),(2016,34283548319),(2019,25144671886),(2020,25144671889),(2022,28628559496),(2023,48050824),(2025,51035564091),(2026,26267917515835),(2027,3465391293261224000),(2028,26267918564407),(2029,26267918594622),(2030,3501032098635262609),(2031,1173064844747624705562),(2032,25010984591),(2033,47526547),(2034,16237696440345),(2035,26334344288841),(2036,29583809157),(2037,37558916),(2038,28506688137),(2039,11757088458445326),(2040,11977607111192),(2041,26267918594670),(2042,28491950145),(2043,8744182508057),(2044,34013021848),(2045,27022144150),(2047,17345813475957),(2049,30654171789),(2050,2183901959383445524),(2051,23038101347390),(2053,34273574554),(2054,12875151531689),(2055,2143431396337335214212),(2056,64828040),(2058,22722981009),(2059,22722979985),(2060,8918445423949493),(2061,25854782762537),(2062,3500961729889246852),(2063,22967089928777),(2066,3811453721503374023194),(2067,3843903804640930961),(2068,16383207118025),(2069,17556546616507),(2070,1376465171890818028073),(2072,16930540709017),(2073,17350658477748),(2075,2621097097565259445268),(2076,4205462953214157449),(2078,15146925765268),(2079,27824827531),(2080,31862131332),(2083,8176061791425160),(2086,13238067549745208),(2088,37771295),(2090,31452649101),(2091,26198391418393),(2092,15966585310217),(2094,3500820990655270020),(2095,13484220847536188),(2096,13237930111314488),(2097,4477021058004511),(2098,27025822361),(2099,1155105404916419293237),(2100,55465244215),(2101,4476744286105113),(2102,4406377427791892),(2103,2254760798308279810093),(2105,12006615063509052),(2107,4566454059486235285),(2108,24459375129),(2109,64309909),(2110,6626779440683053),(2111,15146913442949),(2113,8954172278895223),(2114,28506688153),(2115,4406372991004180),(2118,124653),(2119,14250881662618),(2120,15969948344968),(2121,14383615089694),(2123,10000826532636684),(2124,8883525435584537),(2125,13286388872337),(2126,4402138085548390453),(2127,1173497823493786729486),(2128,591413968163010435381304),(2129,25953123987),(2132,15969947824776),(2133,25550470798),(2135,13378666921752635),(2138,15212555105962),(2139,8600133710196882),(2140,8600133710210712),(2141,10915271776421398),(2144,29583821445),(2145,9997661137810452),(2148,24205675145),(2151,41441297),(2154,99981),(2155,28494080647),(2156,28494080651),(2157,14585334900813),(2158,4474619270875348495),(2159,7048439730082438),(2160,32123737741),(2161,8174203805159465),(2162,32124524170),(2163,44911245),(2164,62248101),(2165,61180553),(2166,23376050819604),(2167,6697630292061332),(2169,25952075406),(2172,13288409751185),(2174,5857215541300956164),(2180,12674015933009960),(2182,2292126543291641391),(2184,15828877659785),(2185,25140474510),(2186,12530342776463),(2187,2292232096407907887),(2188,8954175500115503),(2189,10492439491008010),(2196,30645766793),(2197,61164169),(2199,16036111405223),(2200,30645766797),(2201,31316855437),(2202,25010198157),(2203,12805221470373),(2204,31316855428),(2206,6556063871077508),(2207,31049995914),(2208,17205151221402),(2210,31865277069),(2212,34276732569),(2213,12004201134041100),(2226,8606197249556),(2229,64072388),(2230,25140472974),(2231,22994559117),(2233,26267917517371),(2234,54345361),(2236,24607800974),(2237,27967176334),(2238,10874483153438),(2239,57777865),(2240,25144671894),(2241,24606225041),(2242,13766481484425),(2243,7473407563731076),(2244,33065617046),(2246,33348244136),(2248,6556685708891268),(2249,8879258239005741),(2251,52245128),(2252,2183900309168876052),(2253,12531143864889),(2255,31320007333),(2256,13288140005009),(2259,34139075191),(2261,26130198591021),(2262,26267917514271),(2263,2328764795594038341652),(2265,13378666917816877),(2266,30648912533),(2267,31858449579),(2269,66184941),(2270,34140125819),(2272,28494066265),(2273,17350658479828),(2274,17350658479796),(2275,16108462350986),(2278,2346021459751724148761),(2279,9327575639805446),(2280,13288409751209),(2281,4510297602468162195),(2283,28398221294651),(2284,31858448010),(2285,28640880772),(2289,121507),(2290,16655125145237),(2292,6766960581055040),(2295,8741766572904598),(2296,17488084298902),(2298,34288006839),(2300,3392558803611570697),(2301,17350658451619),(2302,6849877880154925628),(2304,55942801),(2306,6450858252650632),(2307,11971017158466121),(2308,6767930576764985),(2309,24333592200),(2311,6767791527198777),(2313,8671807727021199),(2314,7330463521511048),(2315,55939729),(2316,13766475698764),(2318,17548074373782),(2320,76834243267332305723870937615364),(2322,24333586565),(2323,24337789573),(2324,15833585258121),(2325,4115038087373206164),(2326,14595547013764),(2330,13237930103434805),(2331,31869745365),(2332,1968078747561822850180),(2333,31320001173),(2334,27025814161),(2335,1002943681208161340304530),(2338,28504533023),(2341,2292234641046010940),(2342,9997660198286356),(2344,3391923839000926732),(2348,25543127694),(2349,4582425151189889678),(2351,12390349482628),(2354,7049266503930420),(2355,28367202948),(2358,8949361646300724),(2362,23666706056),(2364,51191949),(2365,8037183761232532),(2366,10947106513543),(2367,15899210901138),(2368,3771846210603000457),(2369,7366887130083985),(2370,48050709),(2373,4473984290415471120),(2374,2328764795595381598750),(2375,21244183056),(2376,22590030376),(2377,1154581824209887717914),(2378,6556824353924638),(2382,17548748608671),(2383,49901219)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25531,get4 s25531 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25531 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ba80626248c365f4973a616986e351835a2368ebe0aa44e30c09f660d080f61fc9fba06fa50625981d27d140a310b81ba2258c162cc8b1622383c21388c363ab80a20c29e2a7bb829a134951e0d6954a54fa1da42c90c679090da3eb91662958389028c4e22948eae3a7897a8ba8a120d688da28d8062351972229f9719018c3028ba8e9e4099f6631d83e63208062374a4b60e99f3e2fa80a1284d28a351902622196e5138c3c22cc84e255b84d38ba84d1138c3c25f5835a305956e3a792d63519026233a5265cf44d30c08e721389e2a7999f6a2cb8292134442f06e842e0f2947e0f083ca3ab943e0d688da4f294668ba8a1251b8d4629fc84a45e9e61295ca7e3fe4a138ba96d251b940e51987973c985a3212917910bc8960f2948106ec8963058b320f08a1210b8e7278f830a78aa30606e9eee0a688ca250956a223956e28d94ee54f86862e9878a263867a7dd442f28483c21688796624956a3a7897a8baa4b64068dde88a806235195da5ad986e5ce842e37288822319c25292de2610e479716883c27e49569168ca120f087961688a49294c3c2292cd4628ed54a798917a794a2fa3fe45a33ab8e9e25ea2ea7e4a4b6786901a06aa22a232806228d959e5c88d46596842e3728f2618385a128dc88e3058e229258fb5018d01a4099f6a7d98c6631d83e20fa8c82095a30a3698d5213780611e5ca120f08a3655b888e3a78c1625ea4b6786901a88a88ca28e8d4657796ba5cf879610b82b2388843a415905a7b58d3a59b4a3b40690267da9f663198c760f8920e0958d5211c4a370f09f9255b4a130f083ca2848a3378f93c9284c3c20f2947e22394824f2a2ea7e48a1228c8d464f7940e79887a67a84a333ab8c16351940e519946e468a21a37f94622c39df20458b6d284c8ea2399409263e0e62d048973d0898e225822a27ee2920c28e7a8c4895e6bf49ef5ac860e57548973cf89ee3d089fa225964262296b25f3835a412985527ec98e3d0999208a49ef2638f4227b8229222c88a2238ac127bd21e0f393a527ac9f62bd9e49225c8965d588de5a141030b08101266cb323b58e228d7498f3d0897f0f2947925cc3ce4c2491734ea1d9238c3167bc489723488ce59c45cb25885ca0c383761f945cb25885ca07b8b9e0ec459b6a6859a70f4853254836a21447430fb801e00f83e20b587411f2c7961f2482f233882d216c962136482f23796811f2c7a6567477b218888e5f4477725e888225c47732fd83a51c8c3ca1a5c3ce4c146930fe93c9192c3c24f246170f092e5143c862223944507ae07e07a8045121c8d223a97c905fc0b205f97fe12196ae14386167fa987e5ff988639796ae8ba984e61986f2474918242aa03e60d9d8a30a8f59185d87e5ff9fea0c09ec65f08f3e62088d24af92ba1798d462f190265ca45e72579e82805975292c9d8a2fd8ada3bc450f5ff83c2556448761f80b25ff817e143955a50c97c212198868b9917e4399fea0c096d2074901a35183a65738bea80d9d8a60d448702c97fe05f850e1219559143c0b292244874879fe90ffd39e5b4955d0dbcace4fc417f02c97fe0f2947102ccf523d5817e3d1836e62083fe02c9eb26138c1e86d955a621972a2768d450dbc36e4e780b20ff9eb2121436f05f8f460ff80b27ac984e0db89aa190864636c987e620a1b6556988635195ce59a87b6740436f61f988222989b2232984e307a1b6621963a7ed8eae227a0bd065e42a09e417f61383fe02c85fa392939678a9f9e01b82e21a5836e933830a246877e344850e4e7817e1b381967ac8db21c883be69f931e557450f246877e7e79e2a17e8e4a179a53e91ea3068428d56888a34236c8c0e3399d7a1438c8d167c59e45e40b33d497c20ff8616613988221f92be4ae80b23518f46621835a0c08c1e40f9e325ca917a4098f9e0d0939e0a69d1518ac0f691246173d4864a55697c26208f1a8de984e3d5988221f8c1e61fa35a45e9e5286d8ee90ffc61651c862a0ff8f560daa1363d18e9e8ba89225b58b9a78f8f5261398824ae98865ab8d4661f8eae06f87ba2438bba1a49eea03f8d1a84846f362186f2619472386d988107fc91607f462b3d486291bccdca5ab462b51c8f5618a4693351986660da21a5ab462b18a98821a486491aacf9a8348d451a4cf465f0984e61f8d4678c917a794a3561a4464b3d1988518ac3fe3d1984e24b9e820f1939e8ba96d2762988262197c23ab987e61996ae60d8e5e189c90275d42e721f8c220d682e677846174e783c651c45fb7c188a62468649171c92e26c450b24fa4b113ec92e94f80b113bc49a24f4217233885a199899e0858801138d4fe6509025136c30e80e83b1131d72a4ae92be40942739408271126ce660e444870ef95590f4cc82011435f044a0710c7c60a13842c725081b909fccca3378ea5084c8822239731073caee0dd41bb0c29afa284412b247a1f103bc1ee0dd40b37e790f201b9e29006e42e30980ee006806709084d9) (ReplayFast.packedGroup 6 0x10e835a3af84865cd811a267905679c8f222de986a6158c1e284411b0c287be0d295d6046a3062c444872c293a510ec6128c189ed0e9c30a0c4c956136427329a8a41089c30279f8225077cca688d912638a41cf0c0a04d025c9be27081cd018c3c20f383ca028809601881de09c932a3d08f4a25ea40290b80ae351955254f956a55b954a88b94d502be42e9008c263d08dba2c88f4a39c830a7e7a3062b79d86196826609b80661e3a45225b86d220480ad09cc1de0f083ce4ca8f4a0f081de3d08212351956a28e956d084e40225c8dba39c830a78a9f9e2b79d861e3878a914894231ba3c9077cf4225c83ce0f281de084935e4eb82721dc84524dd427325c935e2208c263d093ae4d588ea3d293aa46a91b20c0a0fe36e9e3e8898d467988a564628dfe4189da610e82ba4d081ea7fd8b11084c3ca0778f4225c83ce50c8ace351935e4eb903e4dd41df0c08f4236e897a79f88ee0779eaa92d41df0c09e7e23b901a309a42e019a0fe8ed8f423a7897236e8f4a25e9f92074904245c877622e81320d488ca35187ca07782125ce821740f97d1084e42e309830283fa3b60a68dba3089e62295917a4628dfe3e7906210d838a2678c6605c860209c41df1f292d662497d6577973e940a37a199821666a849e6e0406302883c255680a20f3939e0f283c20258f4a25e84d23d0a2ea01882120778dde1bc831222e896674684861de431307780a23d2897a0f3939e0f283c202584d23d08062084901a78688ca1318d46620988657396ae2929e61077c0a20f3939e0f283c20258f423a78f4a25e84d20189f92138409751c93ca3d2809614381de0c493063d08f4a8baa42e520943e51f940e51b94665188eb623683d10c4cf4259d8f4a25e96d27ae89560e992fe4c492ea22e92f623687be73941df3d280963d09482351943e51f9e623ad917a5199e524db93fd025cf423d29e3e077940e5208d46025930651fa2ea90b8eae51b94660f49461077de3e3098f4259d8f4a7e4894e8c09f8e463930e4be93120c383120778c224688a5237fa16d2bfc35a3ad82150ebc1d2258863e0eb8bea3e94adf3098b22762a402771431b0c6844a1e24ab38c194ad186cc22186497338d82ca598834e7de8971260c96a2604a432bd9fdd121c4862ac47730c08c2683f8dba4238b2239c966653f9e2a7e79d860ae87722909dc6914a4fe1e24acf0c0966653f92210e9ce720c589561e48e360e982ce7694ab3236967d295cc224684a5338d8afd25ce1d63a94777143908e1dd494738d915208c911d0f4cdca7f38f25075c30279f836a3b081d693e8c060f48a7123bd4fe6509f6d0e9c31639c83a5225cd7636a41cb0f28971028c0a20f393a60f080a25598a5602888ee0728abe8ba97ce5ac98562b79869072cace23b81ca1ab83ce29580a22258b322518a3646d91ba4de903e488937128dce9e2ac48ef0f380a24e981ca29580a22b38a5223b8a360ac83c2559a2ea6228c2a76298565ac986a6e19839294cace50c89470288229072c3c20f383ca29580a2072936249b926a53c9426294a2ea25197252b7c35a3af8795251d65e372971e0c083420a691767da9715072c3ce0288ade4e980a22958b262af8b1a30a8ace31083c22259d8a5598e9e25e901a57589ee35581ca7e7902609b83e60f88471072d01a259a4b60c381ca096825e88a89460f890ad2c9c3ce02893a60f080a25598b1a30a8ace3108b0a02890425b4835261580a261a8a5630d80a23058b1629a97ce7ef8d452c6c0a22258aef25e8f592b7cace02883c255980a20a583ce0da93a64b1a4fa25148ef2329e1a23b4acf0f280a251e4abf23a88da5a14ab30c08a521fc83412a7c296889836a072a2822514a7f0728945070c37607049470c09e7e8ba83762514a5702888966234a530c081d23814a1330ca049251dee601182c215348ef23a88ee53647a70d5835a548477b1de975e23496791dec8de233968d1dcc30281f81ea1dc8045028cf4a02841d7075a225196ca121e2445340f8d450e9c9561e1878e1a284522c642ab0c180ea0d240a302889460f38896028865a0aa8a9629f88da28d87228de897a46a91b24d793560f09fc64ca830278b9afe7d9806e2598e72295917a3c9939a81f81ea011910a0e942ab225865a1de80a20aa8a7e2a583ce2368a3646a91b24d783c24ca8a52488934235187a6798918a41890222674a970f393ad29fc3ce4dd4a577e7830a39c88da7b79e526ef90ea1988dfe135c78a3a984d619e47731dc90fd294c302913834a7f180f27d4465b028865a251c3ce4ea48870f09331196c2aa02888960f393ae196935e22183c23519e3e4ca465b947829646c91aa4eb897a2519432889830278b8d464d59f660a682c279881ea45e939a3778d3a3728a524e3811a4d0865a1e9860e7254a538769391284cba2030cd12030442f0f2947d0aac0a21c8421b52081bb0f193ad028c8962cc81ba10b80a20aa84d208642ab0868c162c5897a)) (q (ReplayFast.packedGroup 6 0x4f9d8a3a383ce028815a1f18882019897a4dd932a46a91b20d683ae8b988da0c08d46462a0ca4189342267860e0c4861d058c3ce028815a39787c6220813e058835a0eba2e62368d4645f918a4399062267817654f932a3528ab105dc13e309830a83fa3b60ae860236e80a20568e5e1f181ca2c4938e46a91b281f8bb23528046826934203c8dfe1128175072c05e04f8ed65b4a3060c78ac1058cdba0f3806604f951e4a393764a2a505056c3c201780ba0f3813e0178f3e36e80c64b692d694140c73cf93ad02ecf3e55b406702e805e3b0813e2d68ed63098b2202880620f083ce36e8f3e53b932a2bc8b0a55b88821f19d8a5548e5e54f954a27d84f253580c63bf8f02058a30610e80663558d5a74b9bb22b0843e05641630588d45031c05e02e83c236e8af23cf956e0f3932a2c2955204f954a0288e5e3099d8a54f89f613c94d63078bb22d694ee1f191f647b8ec23b58b220188b527a589c602282ba2b0843e0639d6e79190920318e6a4a58d59058c8e62ec89f62c88dfe38b8e9644d914e4278dce418827280f82ea26781aa36f83f218081c902ec05e3b0813e3098b22018920a0c0836a78f9e1a889999283f8c0636e83a20588a722c88c6a3208c7a3a08ba202ea45291c413f0f2864a475841a0178a8e0b3829a3098e3a2d49ff20288f3e5208e5e1a582028ba9d8a51ba082518946606f8af627d8a6a80c8c1e23284f250f940e218835a3afa2e65b48aae45e917e4628d463e79ede43990621eb838a201a03604f899d106c3ca309841a7628695106c3ca19294221a58dba2bc841a0288e5e8ba9466518946e27d84f25039f925b4845250f44f34748dca425441b01783673cf948105dcc262d4843676d8cc613c405f028806225e805e05d83663d6841a03885e71799569106c06225e8f5a0d98c26017830a83f935a05d83ce46f888607dc30a17b895e136417701783ce028806225e83c205d87c61f583667af8f5a27e931a8c1949505dc3c2223805e05d83ce309806225e83667af88ba07da51e762a3062778d5a73b43670f0822207dc05e3098b22018897a0c581f63d6848660041f7017831636e8b22018897a3d6a0162578e7a5d483660ec8ba22b180ba07da43a10645ff3049f110ebcebe0eb42f30bca51917bc5e62b2441b25784190cfc9360cf45eb3b18851143ceca17a44e33058fc506dc05a1bf40633a18061010c04291f41b306d81b1134cc1a2a644cf3049d550ebc8fa314433f5b485ed0bcce864c740e72eb90b9017c0a225e833e0eb80e20bc80e60179569039c4ce0398ad1017cd460bc833e01783ad0bcc33e25e80a20bc83af0cf81760f38dba30980a240783c24cc93222338bc60f2931a1859f320b28e3e9158d410cfcc260288e860cf935a0c0a0fe0eba42e79f91020b282ba26883950ebc3ce4ea833e42381760f38d4602893762338bc64d7433f028833e1eb8d450cfc3ca51f897a0288e861c88f5a05d8d460f28dba2c2837690b80a23a1943e51891d60d688ce0cf83ae25893de3558d2673f433f50f88ce519940e41293fd024c0922c4417705d85fe0c28dba2c880a23a1897a3d68de28fa8ef2342a4520d242f3038822105dc3ce028897a05d87ae1f682f240780e21338ad203993c10bcce8625e8c262c884e105dc0a225e817614382f203895690bcc3ce221417735185fe184850e017c0a2398a40290b8c2222383c236e8af23098e86552955254f8c3227d8bb201780e67cc82ca9488d5a37f906e0cf9f5645782ea4528bca433405f02883c254f8bb247a91f2398888e30884d253b913a451914a3848f9e4039e52421a1423b98d9a3658bd62f28eb243382ea0bc82fa0d0829a1c2838a0178a8a05da44228a46130f3850e94745ff14383c2088450f3098b220288e8625e84e30db8f59134d4ee54f8bb291a44cf1eb87c6537422b3089e1e7e99525081c2328f741cb17d82be17f411b7669af5028c0a2018817e0468dba0f08c26018956607283027cc82ca0cf8e3e2798d41072c06225f411b0f2811a01884ce0728f3e08a849e3cf8dba3098b223b094160da8c0651e9e1a50c8302889a0fe05883a229c8c6a31e8e822e886f69149f9a07541cb018973601884d208a811a0f284ce0818c260c0a0fe4d681ca90b9e7e2689f6d081c97a22e9486510942637d8205134c97a0188f5a0f08c262c8836e55944cf0468d45072c06204683ce94581ca0f0932e0c091b64dc91ba25e93b23d69992216937a1848afd131c7121c59da5127d88e5f3903e5cd43ff3729fce474436f0da8ad5046c062028811a0db83ce0f083fd0dbcc26046806208a831625596d20f381ca8bc830e83f91b646ea03908ac06208a411b01880a205f8c2631083c2046806225e849e0c58f5a39ea0165d4895e76183660ec84860db449f0189565121c95e0c59d8a5d48ada0ec411b01880a205f8062046897d10edd8a81e411b018822a2d68c2a3cf80626238c4278f80625f3806278f8abe0f384ce) (ReplayFast.packedGroup 6 0x8f8964607a8452586842e57f41eb017962658381ea0ff43cf50093ee50183ce4f943a701796260e99eb253143a750094064ef93e60f09e3e24393e90b7c936111422b25583027a0a0fe0e9421f3058b1608a915a45a90c21f09efe2d195221e98eb608790da29e954d001c00614082de53794e253d871e78c917a7b7a52a6ef42df351903e547400715d8502549957a54491fa47f94fa55d835a3ad86660288c221e88e62384915a459a0ce0b79ed640e866e4048b662dc8b6220287021d88d6a328847e33c8005140c576142893607b85f203b44f33888e1a62544cf24da11e07b8bfd121cc22787444b05680b1010c30a24b84fa599935a010443f017952d10bd03e38481ce2439681106cd460fcd73e0fc83ff3d5849d0fcc3023a18e62056a3e202c989207ac302309a0fe1e88e623088e125f5835a3ad80a283388724568b662d888ca23c90da92c830e5a8925229a81ea5aa43cf24083c338481cd0d9c05e5c0805e11497a10d8c9aa72042330179815088c05e51541cf3089ee1058c05e5bf970e5dd980a056c7a201940c72ea8d262728af641f40bb08c8d4d028cc227c2405f0f0805d018cc16307984d017c0ba058815a30a805e0288062031817e547835a3afa2e645e83625528c42212a125031c22202e81620288e5e0568c2a031805e018817e53b91f647b8baa22b8362762953e5528c422728af22c2955227d83fe53593e235187ae0d9a02e78e81cd0d9d53e52b8d5a763a0350d8c0ba05883ce4ca422302e816208841cf2229ce9058c1620d98f1a0568e9e8ba8c2a76281ce017806205f8c4202883f20d897ae60b98220d68ebe168a2e50fcc7d67d9a50604392050d8c1620d98f1a0568e9e8ba8c2a76281ce017806205f8c160288baa2c58c422bc83f245c901a41088ca0d483621068ebe8b99eea45ea432349884a572441b4a297be5ed95aa81682250fcc0a23978c3640683f20d68ebe8b988da7ba917a90c8d264358a6a57243f35ef97b60ff96810d9c1ce0178062056816205f8c160288baa2c5830230d8c2a0d985760fc83ce46c937646a9222218835a3afa2e62368d467ba917a45f918a3e79ede43590e641888022018d6e051a09a2678676385841a4e3a2fe4e6884a4e4441b46991ae34790f63fb8342140829a81b43f31eb8d460f2c95694f80ed0d9c3ce073815a0288e5e3b593764d588620d683922b041cf056816230a8c428899eaa0f3816250c9e3e03180a2351935e4d587ae05688ae50c8ed625e8ac222286561829c81058c3ca0f381620568c2a4c19d8a51841cb27184e1058c0a21c883ca058a2ea017806205f943e51b835a3afa2e645e884a51941633979f928ba946e50383fe51940bb05681ca05880ba028815a3cf985e0178062073817d0c7cec222b8a9d09cdfda78e854d073cf3e3a78c2a3108b0a2bc9d8a4b5984261c901a94089f6577854e3499ec1058c16205641cb0568f3e2a540ef92c80ee6bf41772ea8e0e263415b0568f1a09c415b0f08176056806225e81ca0c7956a4878f59072c17605680c60c781ce179815a0c7956a05d9f6a05d81ca05680a25f4886235196b660f87ae20b901a576860e417a0350c7c3ce05693a9073d57a4b792e24099749072c3c205d815a072943255a41cb031815a05d81ca78f957a6dc94f5072c17605683ce031897a072999255a41cb4ee957a4b7974a073a4b505dc42e056c3c202881ca0f380c605d827205683f210683660c7441b39e895a0c287928a492210fcc88e02883f24878d461eb84ce8be95490fcc0a24ca99920fc8d45056c17607283ca02883ce05693065b493c90ebc40a902415b4c193ca7e4815905dc0a2072827205d83ae10685ee0c7c31e547441b07283ce09c81760eb83ca10693ca10ece7a0c5a0167e08bf61218ba1106ce7a22383ca0288e0e4b992f24bf831625788d218686621e143af02883ae1068d4639887ae17f951d106c0a23058d463838e621eb924e80243f339887ae17f93750ebc3ca05680a105dc27207283ca0f380c605d8a3266483676dc94ed05dc88e0f280a23838c160d999920eb8d4639887ae05da00a0a6a02e52b860e53541773838baa05d88de53543af02883ca223836666493290d9ce0e2ea8d467f88176237940d0c7e50a8b243130c38a7d05dc7ae05d42730188aed073c29629f41774178e95056d43e3518e621eb85fd031c3c203180a21f1805e0188e5e019817d031c17630a815a0f380a21f1805e0188f3e310817e0318b0e0198e1a610a34e6178e568c195dd05dc1ce018805e05d897a1ab88ba39280a222087c673e41cf01880a2017815a05d87c622081ce05f8baa30582b26f9901634e866244e956e55aa46a351894a78841cf028815a1f1999278f81ca0ac98928d3a0d9072c05e018817d05dc6ae79a415b05681630f28365056c0a2017806205f82b238687c61ab813f0b6a35d019cc160aca331017c3c2017813e01983ce2d694ee4d7926649881cd019c3c20588c26))) (q (q (ReplayFast.packedGroup 6 0x4c0819e4f2947e51e94663679a662309e3e8cd9a51002c056001800a0f5805e2318f5a36c813a02b80ee08488c6059805e09781d660197f60ac818e6c8892669941d701883563ab8eea276916a3ea81d5097e3067e79e2a7999cf201c82926ed86b673641d7017976a5d882b292640ef017941a0b682826c840af017838e231816604e8db264180ee900821202b98120d5805e3088eae3ba89da4569766284976103bc3562318db2017813a0469bb6506945e513818e087a49a1b99cf1002c00600282223d280ee017952e231805e0978e9e36c813a09c818e0759a6509cc05e5fb425f2318167017819e0598db2699813b6048d9e5fb40ef3d2805e54b88c60468c260c0a0fe03b901a3a79e7e36c81a264b8a6e0fa864e16a869903bc3022318db2067816664b8a6e69983ea19585aa49c84d9019cdb26c8400b017952e0018056088813a3d6817e30a8c42017800a3a78b0e2c28a3609c85e6377806674982ba0ac9b261fca505019c30279f8c2a31088b63bea2260da834209782521069d4e021a38e1b6400b05f805e6038e5e002805e5c080ee019a0ca907400b0678166002805e09c822669742bb5be89ca5bd42275f989ca5fb400b30a8c4222d8efa3c29e1a50ca226205865608983a200298a214c98a5059c05e059422701788b63c29e1a50ca22620589d219585e648f9a7a691853268c41d700d88462498225059c17a063937d04ec05e2c88c260468f5a1838e9e900a42e54b830204e9e7e83f85e637781a244082ba07588b60599bba69a853a71a460f017952e0678f5a0468c2604e865610684d329ba0fa91b9dad106c8b63c29e1a20584dd04ed43204e428735d8dad015c00601582323d5973e3d4828602c83560ac84f261786ea86198963eb916e8d9428700683be4eb421f36784d1015d73e00182323d5805608c841a02c860e3d4821e55e98965f880421c1979d087cf5213c82b208780420a1460f522944a0d686ea51a441b0158232520956e3d488c2309935a0c084fa83f841a24d830e136869e0f8a3f61b2441b3d48419015c2325209eb255b400700183ba01546031f4879e5e6405700180563d483d73d2805e062c3be60380e24e04057001818a59283d63d5800618080b2305964604180562e984863ed898e456829a79c9e2a7b695e9182d7363ab8e5e05d8baa383829a457a02e9324603006a0a200143d70628f56508818a59194023088eae3848ee645a90c26f980b200692ed0e7d88e8b297d50a1d88e351a34e056418b017818a5c042130179701062c05e06282323d68222604830a08483be01793825ff9eee3ed8ba65f942130e380ae06cc05e0ef938102bc21202b418b01781b208c98120ef8d4630883560bd9eda2448e6645e917e46091863e79e527a990aa3ee84860e78e221bb8e0a38786be0a1838a1da83d606241b308c81b22448d4506cc05e60483be3518c220d582f67b68e6645e917e46091863e79e527a990aa3ee848685d875e0e78e221b58e0a387866a0e2818b01793825ff929e900a42e5fb97fa5f9818a06ca03d001c11e00145ff5e897e65fb97fa5a48ebe18945f3017962517bc05e08a45e75fe8dca5a4443736e8436316a38d170c05e3d2980d168c17e112980d153c05e0f193890fcc05e0f193250d1c3221f487a90b7c3c64e0400700182de3d583f215394f253d94fa308834602c82a605d43470068345153c3f2153957255e844a02c801a0f19331153c2a20fc8322308854e02c82da39282f22eb898e08e9575153c3f2006832e111dfee0f193350fcc3f21119739140c2a6308a4da05da39a7ca44530068329111cc220fc844678f83c611480b20a98502142c1765cd45035d1a2ca5bc44530069345111c3f21118c220f1845202c8bae0a99e6a2634453006935d111d7465b7a4da1ee9f2a02c801a1d343f30fc83c6624844602c988a112ce5e58a444700693a9085c21635143ff3ab83fd0fcc3c60418bb6112844678f83f1112dfee3ed934e00680b1111d64e4d4960e00697c611243f30c883f211140e73ab9fee03980b200693a5111c0b20b68e4a039823a0ffceb65f743f300693ad0b7c006017952e017970201782de60482323ab80e60f4c05e5ff42df0b783cf01798110b7c2320b783c6309805e0f39d8a4e043cf3ab805e4e097ee5f9a2ea78f96d25fe97a25a489020f443a701793810b7c2323ab83c6017836635193825fba2ea90b9f925fe97e6886969108ac3c64e14007047800507ac93613641af3728afa06ba13d04ecf5208c805e4a692a208a836503bc05e90480665c04007017962604e8f5659181ea531805e58981062829432010893623080060c3863a1a79f1635580ee4849cd507ac05e589940250193be4f98936041830e2ec8b7e170957e4fa9e3e0b7413b01796265798f5659183a60f381ea53294b6534813a0f041eb0179626041964601081ea02c8ba60fc8fb657e86fa48b95ed0fcc05e58980420fc960d07ad5f601796260108302) (ReplayFast.packedGroup 6 0x1b786a614986b1059c0e24f141633059efe4319e423eb91660e28bd68fe411b588a2ca59340ef0a68ac2308964a039c17659040bb78c88fa167409f3508c2693d400701981b20198032002800602780b902bc2d292fa3a5027c32230a8f523d2809e0b6824a05980ae7a780ed02bc3220b680ae09a8db902bc05e02b980e1f49a4902bc3220b6811a017818e5fc87d2039409f3d28f5230a82a2017809e6bb80ae05f822a6c8855615885326b0a4a26b8807e1b18152759a32102bc11a7699ac23bf85566c8409f3d28f5208082a201780ae05f8162928809e0638efe6ca8e1a5fc41630989e6d027e4a20cb854a061818e766a33e8649daa6c69b1e64c9ad62889f22027849687e40af04680ae63d8db902ec00a019803202e800503bc52e29ba0ee3b08d8d02ec2a20c8805e3d48f4a02e82da05f80ee0589aee0849b2208acefe6ca8e1a6034213155856214c9ac2928a2de6b841633d4865e19583223d280ba05f82da0a8805e0588efe6ca8e1a08a416315d83220b682a26c88162766a33e130a1926c69b1e6b5906664c41630c882da0a89b2205f9ac214f9ae216b85ee8bc844a05840bb3d482a20c8811a06780ae05980ee02e8a6d059cb2230a8efe91ba16e0a3828502ecf52046819e3d280ba0d19a4a039db8e15b9cf102ecf52195811a64b85ae8bc40af7698efe0cb4067001800a00c832202b8f56019801a0b680b239282a679a9b29019c0660ca40af01780665c0408b0639a65019c3220a880e602282da0198f5602c8e4a84e9b2a13c8e1a0f193660ee82f224b9e3e5b49b1653a89025af408b0398322309811a01980ae0c882a20468db2006819e0cb824a29b992e3d5808a3098b22819a38a148851e18e878202e883620e80be3018a728bf83ba356408b006811a309892e0c59e3e0c38d1685b8db2067a38a148992d019c2a20c8805e022813a36c80667a79a6606383ba54a408b039805e08c81665b4a2ea02240e70a8832203982da0848f5602c8e4a08ea13a08b9b01084c32203982da0a8805e019c13a01940e70c882123d5801a0ac82ba0ee83c603993310cbdac26c8856e67942bb06786023e29a490accf5637d801a04682b236c819e29b992e26a8c021b2a38a14842b337d892277a89b1084c2320a282120d9428b01782730ee952d084c23201781668ba9f92022c13a36c85e63779d3500cc03202281b33d48211022c00a022803223180b20a98c162eb88c23d583ba06c9e3e0bc94f626394f906cc0b20a981b25ce8c1614241b35d285025d1408b2318032114800900cc0323d4808a00c800a06c82710a0c3ba0bc427302c8bae0c882da2309e3e3d58e4a08e83ba55d8fb655c41b32309e3e06c421f3d583ba0cb41d791b889506ccf56075408b00c800a0018f56022821e02c8f522eb83220b682a2392823a06c8fb684c421f3d4808a075c01a07583ba0f193327fb932d075c01a07593b60ef9575075c3220ee8446275408b0228f5202c8bae0c882da0a888c239289224ac823a06c8fb65e583c61e793b26c181d224396bd06cc6022669895022c322309801a3d4811a23089ae4aca14685ba38a780808a48c84dd022c36a2698c262c888220dc8bfa8478e9900cc00a02288c63d281b222d9e3e017803205f844a085403307588c630a88b63b083223c0a16e76980320a3880e7628435085c3ba54c41d703b9e3e22d41b322d805e78f83ba54e408b001800a2318f4a075808a017980e2318f0a3c083220d18c2a22d8ec2112817e2c8811a06c41d70d1808a017981e058811a2c888c630a88b63b083223c08f0a06cde962d4a16e092828e20398c61108d928e38db9022c8c63d2805e0d1854e06c85a204688b62318ec2067907a207880e3708b2230a881a2059d5a0c88f027a58b5285b808a0a280ee2c883b607b867d06cc346017822a112817e23188b606786560468c2a0c88f023c29e9685b84420a285ae2059f1a03bc1b20fc408701c8416021834d015c90e7ec404342c90c679c8fae84b8f21002c056001800a3d4804203b8f5607541ff78d936d07acd46616983e61b96b60bd8e662e981fd075c1d608580b201881ea587860a5ce421700681eb0ef935d075c35607580b2085961e07a985a1ba9889085c0b20ac80620ef93a605d93a9075c3be00683564e993924ea83c2063821e244a1869428d4503bcf5650880ee00683f902be1721b240433d480ae07580423d594ee7ac88c25ce8e4a36c9e6a8379719010c27255a9eb2010821509cc1d602c82b230581763d595667ac80421278d4507ac2b23058fb605d8ba660e41d7309801a046819e36c81ea07594ed07ac3027aca0fe2308a6e64b89aa07941d736c8f564d681ea006819e36e8af20468c22075954a0638d9e0878422682a49a1b99a51075cc263d5830283f81d507ad56a7ac84fa08541d70c09eb213e8d4640f849e10b928a07a40af02b8f56075425f51f8d9e51941d750880ef02c8c160ac947e05d947902bcf5636c801a)) (q (ReplayFast.packedGroup 6 0x35188560018c16229961e0d3829a03b8176622956a5f4985a624983e841804105dcc1605d839d010c8f60638042876428f136850a51f42870cc991906edf66515400b002805e4e0800a06e805e7d98441091d5321f494e5087d80e1f49701069c1a611541bb002805e08d400b3d1821e229800a3d48f4626b89a602488560a382461f787ba06e8ac262492ce4b497d235195da397835a0e496b60eb830d06ec0920a382461ee87de0028f462698d467a1835206e88a62158e5e0f1934a4dd93427a2839202c9356131913d091c00a7d98f46520800a7d98f5251f828e39788a60029f663d489ae2698092215943e47591da4ff93061d2817a503830e0918c2636e8db20ac42470d68eae3088c3602ca3822c5a3fa48b8286456916a23e8d1a79c90da3e18d467f9a2f282381aa07b93de51b84be12d8aa209142b37f4a1820ac84dd0a3c00a7d98f560178412146400b3d1800a087c856001400b0fe88a6131800a3d189a6024821e21586921f787ba35181ba39783ba531951e52b874a44f94d5087cf56087828d002c3fa3d188560c8863600243fb3d1805e21580b20fe88a600143fb3d48f460fe84da10d850b8de850a3839efa52093ca50f8e5e83144db3d5947a0ee85210fecf520d3829a13683fa4ea44db3d1a37a1369efe142df5e11744db3d585220ef93a5059c166516436f0db97aa5dd41d72c881d50dbcbce15542133098b22038836e54b4093024821221580323cf88c504fc7fa04f42371369381084c0922158f460014193177a155024c236024851601788566048f0e3cf88ae60597a25898e5e1d2842e064845251583ba54b9d8a5b497e635182120bb88fa835917e346a3d27a9863e7d34193024805e08d981222b8f0e3be8f0a589938206484430f19455064e4160d3834a0b087262e483060648442069dd9e069a279114df66038952d08dc45202485163a18ed63d6805e08d817e3098b223b580e254b836e22f42371148092145805e3b580e208d952e7ca850a3988d45136c3be54b4453024851601782de01782373a194567e7834e18d8d460a6a10e05f409314589a626b8f46024885622c88a608d989200680b22b088b23a184520a983ba55a801a22988b236c82d6037804a1a8445322988b251f97d22b09f667e7834e36c872654386b908dc01a02c84523a1823652082a67a28162046818e5ee409314589a63d1809213688b20f193a9136c8b24ea88b251f9f660fec3be55a409322988b2215809206e8e5e7ca80b23098dba0f191b246a934a4dd83ba1d2932a4d5830e7f4a18236c82b2110430f0c387e5024c8a6024948208ddf9e0d3829a0b280b28b2a0da398975d024c8a62158e5e15883fa4f2943e4c191da47593fe1d2940e42d80b23098dba08d88fa35183168bc84da07b809108ddb8a08d99b1133cdbe13345630d3829a0b284b202c451701785161588f5615bcf4a604456308b851622c9889155d516540454f0f18519152c18e0d3854a0a6a295152d7f20d3829a0b282c205fa45a87697e9145c5163b5805e14e980e61589a62298f465f38db2590988e2418d9e740453b0178f563d097ee60583ba14683be4e09f9e25c834e35197fe0a682c27b6a45a45e89165f945173b5805e1489f661468516149980e61589a626b8db25908d9e0b59fc9149e2ea0178f563d097ee6058eae13c8d463998b767e485e658981fe3c744f38ba97fa5fb9e3e5b483165e8842e13c835a24087965ff45235598f5654b451b5158f5651e4517104805e3d582dd142de3e22f45033989f7d13cce722c88c262518e3636e8a3e44744c3372946d12ccbaa3838c12263449f0a98161117cc128fe40c32e680c1114cc123838baa7cb444b2ea82850edc5a60ed9dad111cd0e79385e2775420b35f820a8db4373246892a146420b3b08371020ccaa16485620828082445862d10dd56a0ee947d0c9c326166432f0cb9caa72084be66343b73158c5a0ed846110bc05e5a443670d98595108c48a1209ced022cd9e022441b01795b5105c4167b39bfd105c41611ea3f26e34417652847666b440b6e3847a6ff43f36ec994a12f9b8d0f5c45e1168c56004841d0f0c45a117802689f43b7009851d0d9c3666a5857a6a3436715f88310d1dc2a7068b366b5432f0cb99be12c9ced0cbc4ba12d99ad0c9c8aa160857e6aa40db28880d9049c0a604940db0168c9e0369f4a884425b3359781049c25a049424b334a005079cba62e1418730696cd037c0de061404b0798842092804a17480121028c6a8bc846505dceae05d87a60c9838a3eb916e0cad36e615432706398550bcc2a61c383250b5c01a22987260b5862a92c81e67f584dd0b5c30e0b59cb2005875614584dd0b6d5661a3951d0aec72a1c99e950acc8420928d8a07984ce024428f4c283be4f340df0c388b2229804a0378842092a2f231e8b5d0a1ce5e3ab9e8d092cc02148423b300a3b108cc05e3078c225fd422f017980d08ad81a0389535084de323514187) (ReplayFast.packedGroup 6 0x5b1406b0f180690d4c87e03f80650cfcb0e4fe8632814431b50f82a6351a10e5f4431321b80050c3dda602c42fb2b88ae62809e150bdce5e83642830a98c16397828280242f33fd890e40a9fb10b7c89a019402f00b8f610b6e4ca5cd42bb38382b90b5c00a8e842c7190891e05d42bb79e837e07342b3355832d0abc9ce2cf429f0a782ad0a8c3ee0f88225085c3020c483b100ac9360c34013004802a085428f0fb8c660f88c8a3908225064c952064428b017889e21d97a5064d19a064a5390a1c00a1d142730028f69048c2fa04842471ee8501036c4ba0364237269836108ac00a7a442270028739087c00a1cd42170e582d1084c00a1cf420719ea25d07fc00a11341ef1438d3e3a941bb07b837680e418b0d688760e4417700289b1059c00a17140fb03e8551056c30a0ad868a877413f0fb83ea17a928104be0ae7e9412339887b610c8765046ce621eea0d903fc29a0b2a2ca02c40ef03b932903dce6205640ef0ef80e70ee9305027c3c651940933d4816501ac3be4f240333679549002c05e00c806a0248e8621598123cf800660588ae39797a2589835a3af839210b800a51583ba54b809e05f8a8e0a697ee8618f9a79c9e3235196d20b7409f3978b1630582a65fba1863e68fa279c8a127908f1e5fe84e236f81ee2ba8225002c03201a80926048f3e6058e5e215800622b97a20d696260e4842e3c392a24a6800a2d697fe305809e54b92223108d469409e324e0917a05e80e5027ce860624093170981101ac06a3a18ed600c8f5a03d945603f809e02497020a883c603b9381027c032027806a03d80fe5fb8ed63a18f5a3b19456238804a351962636c8e6204e818e7ca817e30988fe69440ff00c8b7503dc0323b5806a3a18f5a027999222e97a242380aa5ff406b215803203d8006027822e6058eae01a94560f193828ba8b7613c9f925fb97fa351842e589890e07f8f2501ac03203d981608b92a24a688560018c220278ed60029e2e6bf87121cb88ca01a8d467ec917a79496ce04e9625027c09e00c952e3a18032062409f00c885603d8006027803209c409f002803203f811a3b58032002945608b897202788bd046c27203d8c2254b945608b8d466058c3a0d5897204489120bd9eda3998eae5ff97e65fb917a45f8b162e990d621290d229997fa27c8b0a16240ff00c823503dcf4208b40ef084813d01ac30201a40e73e7924e0e240ab493a2c9027ce720b19e2a0c286861cb84d501ace722b3878a779911d010d6da01040333d1885600c88a63d48f4626b89a6002885603b80aa00680b201a98925f5a37a8b2845e7a2829a459948278a90e60438d468d3a0c21ed95dd01ac01a02c8f463a78f563d48e5e01a97d24b38ac21d296b6027947e0ee80e655a409f4b3985a04380f604490265768d56278983e55a89ca349890674f406b397801a02c8e9e8de809e38384b2117850a05d82a648a916a06f946650f874a430806a03f8756903969502acf4626980aa4eb92d64b683be0f1956e6bf948102acf5226980aa4ea92ce4b483be55a9afe05940ab03b88a63d58f4626b800a215809e04680b23098dba0ae80aa2919ba502ad11a2c8812e048a01e02a8205046e37a3978b3212c845e14282a648a915a45a94664c1943e79c909a29d874a7f9946e133940d027c09e02c8e0e12c81ce0a68119069c3c652041670f1947d046de2e78a8d4624482d903bc8a63d58f523d1897a215988e62297ce59083fe308835a03b801a02c8b16615936e456916a79c8a123ea9e3261aa186351a2ea0a69e2a13640ef3d592c64b289a625e93a60ef85226bf854d039c1be03e833d027cc260b2840602740df30d9689024c21e515404b83c9455010d42a1e89439002c0923d280420179812002804201280920a288563d0852600140930128322010800a024805e0378f3e03980ee78f836a254919a855811a37187a9046d62636c85de04e8cda1c484e503bc0ee0ee824503bd62636c813a336871208580e21f787ba47991e254a94a2540818e8068e7a8fa894a0c6858e0a140e7002804201280de3cf88bd037c09201788563d680063c388ae76282728ba980e60587ba3978d465b485fd012c04201781ba01280423d2805e6048f4221580063a1853a10f404b010805e06e8042002805e0128f3e08a81662318c22215962611495325fc8356152404b010800a01788563d680063b58f0a3be8f0e22b8ac20599f9e905834e0d2836e1c982c22e4830677b896a0694043002885626989ae3d18f523d5801a0018e9e02c88a630580420c882a603b817606f8db201296460398119012c01a02c82a622982d6037804a01f82f105dcc663228e421d040ef01083222158f4600188a6002801a02c8f5201784da1428991010c00a00680b23058b162158f4600188a63d58f52010a2ea7d9946e51e947e520943e383a37a121835a4568a1251940432158f4600188a6002801a02c8f563d4805e03b9f9e01040ef3d48f460a34043)))) (q (q (q (ReplayFast.packedGroup 6 0xb80d20668a6e0548a4e3168c6a054846e0aa813211c835e784834d04cc5ce11840d336c800a26c8efe034891e24a81b604c81b106dc00a26c80d224a891e3bfa11a0a140d30028f063bf8ef63d389b206d81b218a82260a89b7e008800a26c846e00ba0fa50d9eee35584721db80d106dcefe26c86ae1b286e28469069067c9961088345060c02e2278005057c15e29340171b886ae1b29d4a0058f528dd413700e802d005c02e1ab81321b880ae1b2807a04188260058b9e04da05600ec6ae00e416b1ab88920df40af1ab86e21b2829202b82d104dc13600b413f15a857267e4137041a1ca29b40af02ba2d600886ae00786e21b282920c186ce01140af00886ae00786e21b282920c1804604c9d4a3b280ae04d8b4a0088b92301943605a810504dc6e21ab86ca7528d0204da37502bc022007882a776830602b41371ab81321b886ca7528c2e8469d65030c26a0988a6244c824e09a826262e9b966a18a5e2c180c244b85b616f96d26e49ba20e68aa655440c30308a5d00cc03255a403f8c997b5007c05e00f8136007919e0608136002925a0fb8f3e3d092aa4a9a3f62268e1273783be0c291e249d866604f418304d919e0f191cd007c03e04d925a3cf801e90b8f42268403f04d805e496800a0fa83ee00f91e2001889a21b92aa4a0836a21e403f04d805e00f84364a9403f04d805e4968f4a0b792a9007c00a0f8803e00783ee0b881821b0419b14a802d060cc8a3198e523d28e4d04dc00a04d89aa00b83ea0f8a3c614a413704d83ea0fb883e4a24137047802e0fa83e20fb886a04d81826e0853e8f187f5060c136047802e21a83ea0fb883e0f887fe1884137047802e21a83ea0f883ee7129b5a1ad9c51047c05e5c0802e3d4837e2279739035c0220faa0b9034c45a2358585004c64680b810e004809a52f846a315a369009e02e191800a006892601440130088026004409b13da47613a409700b800622788763d496ed023c1823678db20679a65016c3020b08341008c096008403b2248005008cc7e3188db686a802226e800a6bd8059008c05e02592d2026800a321808e3188096390802231f8da600e92a200b9d4274e8f463a7a4f269f805a156841e18e9cc100ed2a2318809631f8da60028c860238e42008803a00b9d421479d3a71d854269f819a3d18e9d026c0960239ffe4b240970178f524a8408f3d5805e4a8405b00b8c7e00e810629b8096147405314b802d000c2ca00280020239ca1000c00a0269cae0809c821cc9cb61c69c7e0c880020348052099a1ce01640536a6832272980d62a0998e8958112043805272a40d3002809a72b9c821cc9cb61c6846e09ca2663159caa0cb8e8a124826604480ea6f89ca61198a82286911e60940030809cca094998e72981b6287907241d910e3e097920009caa11ba265026c07a7f5800a0b2a28a728873272d871a71f807a068a1ce053800a63f809a72b8db28748f0635d409b0808322016a256099811272a9ca62868a82608405b7209a9a663805a026811e89984ca11b9be20d980d21d4a39d047d98e7209caa0cb8e8a2194037002819e00b807a068815214a87320b2808e7289cb632c871a71f8de670f9cae35882b600da1aa053823e04d9fd60c8a45a07f8f5221e8f4a3cf8c2a31082660479f9e26041ff002819e01e82ca00b81a2054852a91687320239ca272d8cb21c69c7e3799c3e72b8d6205381367f58322017813a3d58f460479ca609e8a82895810e5c19ca9047c9b60029c8270f9a9a08098fe1ab8c3e2c28266663805a047846e0ac411f02683da0348f723de8fe65e390e240c8cea1f89d7e19c8326141410764b802d019c476707402f01796263d5802e047964611482de57d402f590802e07f8106351805e5898f46592805e0198ac2589821e5319eb2585421f24482b9041cd460198ac238381062ef93fd041c0660418ac244e8d3a2289efa4fd41ff0198b322b08e0e308887e8b29fa60a6916a48a80660418ac243088a23ad9e2e52c96022b080663838baa4308b3a0418b16398915e28390ce30e94c500bc02e59096162b080667a2a2ca0a69e2a4ff402f0179626091891a455800a2858686175822a7c78ac23b585fa26c956276a821e10a801a00b81fe194442b8e1a1b214742470179f06589421308482462c7829a10a8d1a82c8335019c44e019801a17c40674d2a19e01984533d185f1019df3a0c08ac23b5805e5899eb2432806621f82de57b444f01780b2589444315785327189c6e3a29c5110fda9e6a88e8a6ab430b39e830a53f8792257805e4a991e210dc3be038919d10cc05e4a6441367f9bb62a19bad102d9f268784aa68a440724b82d50ffd1322d543fb3328fb1025c5b216b8095076caf675d8dca2e08ab9070c1da070433f7628be20cf43af0a6835279e97d50e7d25655b4397130940d0e4c3921f3879a542439353787b653c437f3d180650ddc00a26241331b281321b840f303c9f610dbc40a66b43632428912) (ReplayFast.packedGroup 6 0x5674003002803226c8002176a1c100cc07e190864609a8262107a32e3158c5a06881c6376400300289b23cd80320008dde1788f5658783fa01340333d5800a26c8f3658783fa00c8dde178804f0138c56898810e13d404f3748c5a898810e7644033002802e01f8b0a31081a22f98bea07181962e6810e01c83421c6884e04c400336c800a00b89b2005897a08080322e68b9627f8ada8cb834280a8072894a25683d80765758002316844210f844674b81fa708403301f8b0a07181a1007cd5639280be02b82d9005c02e00c80160aa834e01386427e7846e116834a0bfa02201d800a105801e3d48db1007c0c2007807a01985726e79b4e1239955030c56a03099ba11d9975030c4a611e9c0d007c022031801e1239b9e04f85460309b55007c0226d38572151801e0309b35031c0226558572151801e64f80c30fa9ce101dc27e2aa4067007856a64684a6694401f64299ee12399f9005c032002804e190846e005862a18d801e35582067bb8b9a030a27201980768fc994a11d996501dc46e00b8076129848e67b85728c69b4d01dc46e00b807615985728c6995501dd90a11d990d019c46e00b836e04f80760199911030c26a8c3407711b802e04f806667e847a684406700b85668c69b9d007c04e26a801600c800a190846e00b80660078076031849612b83f26e49b3e0f9821603099fa04f854264d83b66d540c309380c286e9a85031d94666b8536159856a65f991279d993501dc01e019804e26a801600c800a11b802e65384be12a8492652993a0f9821601d99560ed993e150990a093826a6478b0286e40770028032652804e190846e00b8572151990a64fa26a17e83c1007c06601389aa00c80160d3a022002864211b802e0f891321c6801e085a1521df8d5a3d48f4603184be124995e01d9969031c77e031849666c99a61d68d45031dbfe700889e0d88d45019c01618a8032002804e190846e00b8066871841e3168cd603180d21239d0a73b85721519a4e82a9c55034d9d666f8572151991682a9981031dc1e70c85721519a1682a9bd5019c04e190846e01982aa116406700c9f9d007c71a81883d5005c01e00c800a11b802e02180660fc83f60059cee12999bd005c46e02180160b640830d3801a249401f019801e00c802e0318082005c0320d3800a91ea1527bb8d86005811d031c46e00b91326739d6a2968081019c46e5878d55007c032002804e0198032013864211b802e021801e14d856a03184a664d9e7671540c76759e76660401f008801e01389aa00c834e01e81be11b80860939b9a6f09a8a0e69f9e0e4406711b802e02180be03185421599b626549b9a0ed848e6d2403301382560448262002864211b89aa00c825a0198db21098f4e888802e03480fe15980e903fc46e00b80fe1249a8267b9b460e685423569b367ac823903fc38267e40eb12a847e68440d303484aa26140d36d084926e340670968065031c46e6989a06693853611d840a0ed9a15019c46e36c84263d38f06783a22201980c66819a4e11d9a15019dcee0199bb1031c02e15085666d898be082403301389aa095811209b8262002864211b802e3d58f523d1801a310a2f635580b22f88c0a03480be5e081f22b980ea00c846e35580c66a8839a74440eb69c838274b40d3044846e3d5804e26a826e095a2f6098802e35680d25c180ea0639a6d03ad7060e6818e67740d30088f560068f52013826e04480d20a3846e26a82568bd8d5a3108bea2f88f46098800a190802e04280ea696816e0d89ee60568d4503acf5611b804e26a826e095a2f60448d5a3d480d23108be20069fda02c8f46098800a190802e0be80ea17ea26e00f88765c192c212a841103ac10a07a9891034c46e00b816a0b6408311b88920b6404f11b802e00289b20349132021862a1078c5a3358cca01384a204480ea0208126217815e03f819a710854672a419b00b819a1519be21248235066dc3a1249bcd03fdc9203f9cbd057c15e1208422122855e742415f0579c3212d9c0d057c55e14c9bd1049c15e0144083128846e00b897a09981260148276176819a12d84826859c2e6a49c320209c35066c19a1249be26fc8572683419b72f9caa15c9a3d03fc4926fc40eb00880fe034846e021862a1078cca01384a233583e200289b200b8f563d1902625d80ea30f82662c2805209d88260af8d461ed950618196b103ac02211b80d2021913218a841e3378dea00289b23d180fe0f8902625d80b2332804e12882967b98c5e3158f563a08f5204480ea00b8c422f78be22f98c0a06683420678b9a07180c7227988a60f985a031986d066c0220f89dda0a5871a0ce884e2e880d60be8a0503fc0d211b808618a841e332804e12881123358c5a00289b200b891a24c837207c80528c28f563d49e2a04c83265ac968203f96b504cc89e21d97d1013c0d211b808618a841e31581320139f9e0f5413300280d211b808618a841e26c8c5624a82aa11940d300289b2)) (q (ReplayFast.packedGroup 6 0x4740070c0800660398163d697a23978c2a0da9e3e78694328b68ec23108d4623281aa2bc801604780f65ff8b2220383a229997fa179a00e2ad401750c83028b6836a4a6800a0c782967d99e2e029806e035801621e814a1c686567eb400700b80023d49eb204c97d24dd97ce001817a4239e2e02c829a0584033002805e54b802e0008f524ca956a227803100dc00a017800e54b802e0008f5221d932a55a80330239549003c00e3d18f3e3d0980e0f380320479e2e423829a8b2817d00cceb64a68302028915a45a903a4309be65ff8c2683f80321728d460e19691003c00e0c4811d003c3020038f4a3d58342605929a0f3801a00d829a0e988ca00b887e308835a0b9817a5a4838a2b386a9003c30200398166238f5262483520d0400f003887600b400f00380260f2980e5a48e5e011c18a00b400f0138ebe30d835a1fb8d4623e9e3245e917e7b78d3a4399ea60f78806200867619c8052603929a3d68b5a05f8b1630590d60518d6e003841a011896600d400f3058baa4a781227d59f423858d22003829e0ab97ed014cd4600b8f52016849a4b3802a5ad404f0d68ed621f8f5a00b80264238d460a384ee00d40470c081020d080f20ad81ba7ab8015010c7b61ec947900fc2a612c402300881e100ac02200a40370089afd00cc02207d402700884f9007c02206f401b0089025005c0220114013006800202c8012190803200780260a9803e00598723d5986a12c8035005cf56005403f0078032004864200b889e00f8e863d2a23248e403f00b889e00c801600dcf5261b401700680b20008012190803200780260a9801619180363729842577988e34989ea61740375a596b25648d2627a969d009c396520401f00580121908032377801a02c800200b801e227803e0098f5251f4027191802e2278f5235595da60f8026033803609899d900fcf4a60f947e61b985a0a99175007cf5600580121908032377864600680b200280023559d323d4801e69a826a0989d2a6718a26518983e1279839007c00a1918d5674c801a000837a6c9a1ae86f801e73d99c612f93dd00dc38269d401f6c99cf686b833286f99c5005c0121908032191801a002800200b9d8a3d48f5605a8db237780b200b811e005801e51f946e097940e2278dca74d401f36c82a600795da5ad988a616986e1f7818e3729a5672c9b0d007c89e12c986a5ac98563728d9e74d40170059482624988e7c0801d00cc012191801a3d5833e8ba80020e780123d4801a3d586468ba80b2000802e486840200c953e0ee946100ccc16349803251f889e11240330a987de0bd8991009d88a349983d004c01a02c800a000802e26c8f563d488ca0048c16009803222780163ab8d467ec917a7949e1e1179d9651e82f20ee893e55940330098f523d58002005802600289b23d48f56000802e576947e62287de0ee8e5e55a837624f818a0c6402700289b22328f523d58002009802d004c00a26c8f523d5801a02c8002004802e00e8182025942a5d0974a248891a0108281004c00a26c88ca3d48f5600680b2000802e00480278d08166246803200d89925219412009944500dc03650f922e51e403722782a60ee84b255940332759482623801f7a297d5004cf523d5801a02c800200480175208d46624988e0a98119004c01a02c800a26c88ca3d48f56000802e35180122278eae7ec917a794845e0ca401351f988a2eb80120ee917e55a9faa0dd97d1004c2ee7a98f8e43987ba08440030058646004800a26c80020078f460438031007e3060054003008801680a82fe3d48db280b801a5879e3a03c810e191801e00b801200289b224e88ca083a4ea025806218a81c24a5804609e87ea055814e30f852a30180023aa85f6132805200f81320138035014c1720a6802e21d835a00d838a3e6903a2018532013dd3674b9aa667080da74840273978189004cf5200982c60088016043834a0bf80f27e7a022191a4ea80b801203e94be002840e77680461c6a0f639b81ee144884d009c0227ac8016043820e80b829a191a4ea00b800a587801a3d1a30626c812a03ca02a36c80b2232801203e94be0ba82fe776871a01181962bc8b0a30f82be014884e05c9fd63aa8dde3058026013a1060199542612969a60c982a0d58795019d85a07989ca8768a9261e404f55c96be61d986262598460d581d9009c89e0c981625ac401f005a306005810e19186ae93a801200280163d4810e191a02e1ab809a26c85ce36c8025005cf5200680163d1802e05d800a0aa8db23d5816a00781825ce401f18a828e00740337d98975005c8ca005802e3d5801a3d180b2576889e5758e0e07395dd007c0220058642191801e00680b200c826a098834e0ad8046053815208f9f9e3108f5626a8f4685a80b657583ae5764033191801600b95da227808a571401f0078262020401f191808600b80320d381120069e2a0d08f56007403319086460218106005801a1b382e214782923168c7a39486ca) (ReplayFast.packedGroup 5 0x8c97a260497ee5fe835a3ad8a12456936d007c00a06440133d18011006cf32909400300080e1005c2220058f4652040173c6800f005805e004800e0f1800651540170ef800f00380120e9805e00580120889816009856e1ab801a35197ee0ee952e8ba97fa3088eae30d8e860028a6a00796927e481d25e8835a21f9e3202e88fa45e86767b79e524358682201936e857818662b8142077401f0ee952e8ba97fa3ab82f2886805610697e645ea42e2c3811634e97fe0729121006c01a5ff8c2690b8945006ceae5fb83ba54ba2ea78f96d25fe97a210b835a2408795005c0123d283ce10c805e60597ee3ab801625c801a5ff952e0088d467e79e2a044829a5f9a1da790916600740236058eae5fb9eda45e9e52007d36e00b400f00483a60088c2a0049d8a08b80e2009805e54b98165f9802a8ba8c363978bb25fe89f600380e254ba2ea5fe81724a68c2a762800a36e8e3a7f497ee2bca2d60078c1e271824a2329d6e759908a8eb97a100ac22e0388c2a762952e60597e68ba8c363978bb25fe89f600a800f05f8b16003842e179803278f831e35182220bb890e43391863ca403301197a1003df925b497a235180de003945500ae2ea4a68c2a762800a38e8a8e090a2d60b3a0820079d6604185fe16a84d200b402704d811d008cf5a004c02200480263d493a9009c3be0018091008c02e00e811e004802200a8032009937500cc02617e8d467ac802e00493ae4ca8eae797917a794936e4e4402b004802a4c1937600d932a00c9f1e351836a00493ae00b889e3b5800a00f87ba02c8c260759cf2367939100dc012039402b004800a00b889e3b5804d008c02200a806a00480ed00ac02200480264eb932a241802a00ccf564e9402b00b889e3b581ce0d4922e37f830d009c3be001402300b803a047897a009800e00840270098d4600b80124eb88fa7ec917a794a3564e4402300b803a0478026351835a227802224f849a069402300b87ee2278012002802a2108022491402b00b803a04782d6002889e0098f5635183c64f7948201088fa73940271fb802e2278ed6004800a009892e059a1e694f9e827f08f56008803200a840616e8036013c08e027403700b889e4c193a64d09e8a02c83fe446841500cd2464d5402313f9c5e2408219001c05e00d80320018f4666497a1001c3020018f4a3d598164a683ce5e89e3e78694328b68d46232969239980160a583420069f6601b83a600897fa06b97ed005c2de))) (q (ReplayFast.packedGroup 3 0xc8d4630987ba3989f2a00440030038f420ee80160008031006c05e006401300483d1006c01254b400b0048f3e0179812004801e3d0800a006822e3d0817e7a28015006cf42002817e00780aa00d400b0e38006004801e0178f3e1fb801a4e0a2ea002802d006c03a0048c26007805e3d0802a005822e5fb8bb60068d4601282ee04b83c637f93822d49e968ba89c60a697fa28b8f920cd403b00a80ca005401b25783165d483b200683a9007c01e004805e5e840373d08033004822d00ac05e00497e5006cbf6006402700483cd008c0120e9400b002805e04e828a36c9906) (ReplayFast.packedGroup 1 0x280020e38005000c0020ef8019002c0020f18015000c0220038f3e0038026000801a00280060058f4210e9d8a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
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
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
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
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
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
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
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
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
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
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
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
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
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
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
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
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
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
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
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
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  intro h14 h16 h56 h78 h86 h92 h102 h108 h112 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u64 := (R u128 (m.sepC 63 (by decide)) 128)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25531 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 23 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z906,(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),Z906,Z906⟩,⟨Z1489,(zp true [31,41,59] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk109.2.1.2.1.1,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z181,(zb 48 5 (by decide)),Z181,Z181⟩,⟨Z1065,(zp true [14,26,31] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1587,(R (zp false [27,29] [40] 0 0 (by decide)) u92 92),Z1587,Z1587⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z353,(zp true [19,26] [16] 1 0 (by decide)),Z353,Z353⟩,⟨Z1201,(R (R (zp true [21,26,37] [] 0 0 (by decide)) u86 86) u102 102),Z1201,Z1201⟩,⟨bk107.1.1.2.2.2.2,(zp false [5,17,30] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,11,37] [] 0 0 (by decide)) u102 102),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1329,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1329,Z1329⟩,⟨(R u112 Z2080 112),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R u128 (zu 61 1 [63,57,29] (by decide)) 128)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 28 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z960,(zp true [11,28,59] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1514,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1514,Z1514⟩,⟨(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),(zp false [20,23,51] [] 0 0 (by decide)),(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 8 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1103,(zp true [14,35,61] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1609,(zp false [3,17,23] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨Z2669,(zp false [30,33,57] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨(R u16 Z373 16),(zp true [22,41] [16] 1 0 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1235,(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1235,Z1235⟩,⟨Z1870,(zp false [5,23,53] [] 0 0 (by decide)),Z1870,Z1870⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R Z1357 u92 92),(zp true [25,59,61] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2178,(zp false [17,18,29] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u128 (R u112 (zu 63 1 [62,59,47] (by decide)) 112) 128)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 35 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z994,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z994,Z994⟩,⟨(R u14 Z1531 14),(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z263,(zb 62 3 (by decide)),Z263,Z263⟩,⟨Z1152,(zp true [19,22,25] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R u16 Z1628 16),(zp false [3,20,51] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,bk113.2.2.2.1.1⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [28,31] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1279,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1279,Z1279⟩,⟨Z1955,(zp false [6,17,18] [] 0 0 (by decide)),Z1955,Z1955⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R Z1408 u92 92),(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [17,24,29] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 41 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1016,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z1016,Z1016⟩,⟨(R (R Z1570 u78 78) u86 86),(zp false [18,20] [40] 1 0 (by decide)),(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨bk113.1.2.2.1.2.1,(zp false [23,53,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z329,(zp true [7,61] [32] 0 1 (by decide)),Z329,Z329⟩,⟨Z1182,(zp true [19,35,59] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,29,53] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨Z499,(zp true [41,61] [32] 0 1 (by decide)),Z499,Z499⟩,⟨Z1312,(zp true [22,59,62] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2026,(zp false [9,17,29] [] 0 0 (by decide)),Z2026,Z2026⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(zp true [11,14,26] [] 0 0 (by decide)),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1425,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1425,Z1425⟩,⟨bk45.2.1.1.1.1,(zp false [17,30,51] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 25 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z929,(zp true [11,22,61] [] 0 0 (by decide)),Z929,Z929⟩,⟨Z1493,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1493,Z1493⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z185,(zb 51 5 (by decide)),Z185,Z185⟩,⟨Z1088,(zp true [14,26,62] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨Z1591,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z1591,Z1591⟩,⟨bk113.2.1.1.2.2.2,(zp false [29,30,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z359,(R (zp true [21,25] [16] 1 0 (by decide)) u86 86),Z359,Z359⟩,⟨Z1209,(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),Z1209,Z1209⟩,⟨Z1843,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z1843,Z1843⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,11,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1339,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1339,Z1339⟩,⟨(R (R Z2098 u102 102) u120 120),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,(zu 61 1 [57,53,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z979,(zp true [11,31,41] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1518,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),Z1518,Z1518⟩,⟨(R u49 Z2505 49),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(m.conC 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1107,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1107,Z1107⟩,⟨Z1614,(zp false [3,17,51] [] 0 0 (by decide)),Z1614,Z1614⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120)⟩,⟨⟨Z383,(zp true [22,62] [16] 1 0 (by decide)),Z383,Z383⟩,⟨(R (R Z1250 u86 86) u120 120),(zp true [22,25,26] [] 0 0 (by decide)),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R Z1884 u108 108),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R Z1884 u108 108),(R Z1884 u108 108)⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z618,(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),Z618,Z618⟩,⟨Z1362,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1362,Z1362⟩,⟨(R Z2202 u108 108),(zp false [17,20,23] [] 0 0 (by decide)),(R Z2202 u108 108),(R Z2202 u108 108)⟩,(R u128 (R u112 (zu 63 1 [61,47,31] (by decide)) 112) 128)⟩⟩,⟨⟨⟨Z87,(zb 37 2 (by decide)),Z87,Z87⟩,⟨Z998,(zp true [14,19,22] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u14 Z1536 14),(R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨Z2522,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zp true [7,11] [32] 0 1 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1158,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1158,Z1158⟩,⟨(R u16 Z1637 16),(zp false [3,23,30] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,bk113.2.1.2.2.2.1⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [28,61] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1287,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1287,Z1287⟩,⟨Z1965,(zp false [6,18,51] [] 0 0 (by decide)),Z1965,Z1965⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u64 64)⟩,⟨⟨(R u16 Z729 16),(R (R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1412,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1412,Z1412⟩,⟨bk107.1.2.2.1.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 42 2 (by decide)),Z162,Z162⟩,⟨Z1022,(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),Z1022,Z1022⟩,⟨Z1574,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1574,Z1574⟩,⟨bk113.1.2.2.2.1,(zp false [24,29,30] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z334,(zp true [11,31] [32] 0 1 (by decide)),Z334,Z334⟩,⟨Z1186,(zp true [19,41,59] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1754,(zp false [3,33,51] [] 0 0 (by decide)),Z1754,Z1754⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1316,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1316,Z1316⟩,⟨Z2035,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),Z2035,Z2035⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,19,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1429,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1429,Z1429⟩,⟨bk45.1.2.1.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 26 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z933,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z933,Z933⟩,⟨Z1501,(R (R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1501,Z1501⟩,⟨(R u45 (R u14 Z2339 14) 45),(zp false [18,29,53] [] 0 0 (by decide)),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z189,(zb 56 0 (by decide)),Z189,Z189⟩,⟨(R Z1093 u86 86),(zp true [14,28,59] [] 0 0 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1601,(zp false [3,9,18] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨Z2637,(zp false [29,33,53] [] 0 0 (by decide)),Z2637,Z2637⟩⟩,⟨⟨(R u16 Z364 16),(R (R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u86 86) u120 120),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1222,(R (zp true [21,28,62] [] 0 0 (by decide)) u86 86),Z1222,Z1222⟩,⟨Z1853,(zp false [5,20,29] [] 0 0 (by decide)),Z1853,Z1853⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨Z565,(zp true [7,14,28] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1343,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1343,Z1343⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,29,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 31 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z985,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z985,Z985⟩,⟨(R u14 Z1522 14),(R (zp true [37,59,61] [] 0 0 (by decide)) u102 102),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,29,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 7 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1111,(zp true [14,41,61] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1618,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z1618,Z1618⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z391,(R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u120 120),Z391,Z391⟩,⟨Z1254,(zp true [22,25,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z1889 u108 108),(zp false [5,29,51] [] 0 0 (by decide)),(R Z1889 u108 108),(R Z1889 u108 108)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,25,59] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1384,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1384,Z1384⟩,⟨bk43.1.2.2.2.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 38 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1002,(zp true [14,19,31] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1541,(zp false [5,23] [40] 1 0 (by decide)),Z1541,Z1541⟩,⟨bk49.1.2.1.2.1,(zp false [23,29,33] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(zp true [7,31] [32] 0 1 (by decide)),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1173,(zp true [19,25,59] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1653,(zp false [3,23,57] [] 0 0 (by decide)),Z1653,Z1653⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨(R u14 Z471 14),(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1304,(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),Z1304,Z1304⟩,⟨Z1999,(zp false [6,29,51] [] 0 0 (by decide)),Z1999,Z1999⟩,(R u128 (zu 59 1 [57,63,51] (by decide)) 128)⟩,⟨⟨Z764,(zp true [7,41,59] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1417,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1417,Z1417⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 44 1 (by decide)),Z166,Z166⟩,⟨Z1031,(zp true [14,25,28] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1578,(zp false [20,39] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.2.1.2.1,(zp false [24,30,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z341,(zp true [14,31] [16] 1 0 (by decide)),Z341,Z341⟩,⟨Z1192,(zp true [19,59,61] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R Z1779 u102 102),(zp false [5,9,23] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120)⟩,⟨⟨(R Z510 u78 78),(zp true [61,62] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1320,(zp true [25,28,31] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨(R Z2044 u111 111),(zp false [9,20,29] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1434,(zp true [28,61,62] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨bk109.1.2.2.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 27 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z944,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z944,Z944⟩,⟨Z1507,(zp true [35,38,61] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [18,51,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z193,(m.conC 2 (by decide)),Z193,Z193⟩,⟨Z1099,(zp true [14,31,59] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1605,(zp false [3,9,29] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨Z2652,(zp false [29,51,54] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z369,(zp true [22,28] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R Z1226 u56 56),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u102 102),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1861,(zp false [5,20,54] [] 0 0 (by decide)),Z1861,Z1861⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨(R u16 Z582 16),(zp true [7,14,61] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1353,(zp true [25,41,61] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨Z2155,(zp false [9,54,57] [] 0 0 (by decide)),Z2155,Z2155⟩,(R u128 (zu 62 1 [63,58,54] (by decide)) 128)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 33 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z990,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z990,Z990⟩,⟨Z1526,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1526,Z1526⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z247,(zb 62 0 (by decide)),Z247,Z247⟩,⟨Z1115,(zp true [14,59,61] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1623,(zp false [3,18,51] [] 0 0 (by decide)),Z1623,Z1623⟩,bk113.2.2.1.2.1⟩,⟨⟨(R Z400 u80 80),(zp true [25,61] [32] 0 1 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1266,(zp true [22,26,59] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨(R Z1939 u102 102),(zp false [5,51,53] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,26,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1400,(zp true [26,31,59] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,23,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 41 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1006,(zp true [14,19,62] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1558,(zp false [9,20] [40] 1 0 (by decide)),Z1558,Z1558⟩,⟨bk49.1.2.2.2.2.2,(zp false [23,29,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z315,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z315,Z315⟩,⟨Z1178,(zp true [19,31,38] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R (R Z1672 u80 80) u92 92),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,(R (R (R (zl 53 1 [52,55,61,37,21] (by decide)) u86 86) u102 102) u120 120)⟩,⟨⟨(R u14 Z478 14),(R (R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u102 102) u120 120),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1308,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1308,Z1308⟩,⟨Z2018,(zp false [9,17,20] [] 0 0 (by decide)),Z2018,Z2018⟩,bk45.2.2.2.1.2.2⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [7,59,61] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1421,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z1421,Z1421⟩,⟨bk43.2.1.1.2.2.2,(zp false [17,29,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 48 0 (by decide)),Z175,Z175⟩,⟨Z1038,(zp true [14,25,59] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1583,(zp false [20,57] [40] 1 0 (by decide)),Z1583,Z1583⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z347,(R (R (zp true [14,55] [32] 0 0 (by decide)) u56 56) u120 120),Z347,Z347⟩,⟨Z1196,(R (zp true [21,25,41] [] 0 0 (by decide)) u86 86),Z1196,Z1196⟩,⟨Z1784,(zp false [5,17,20] [] 0 0 (by decide)),Z1784,Z1784⟩,bk113.2.2.2.2.1.1⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [7,11,22] [] 0 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1324,(zp true [25,28,62] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2049,(zp false [9,23,53] [] 0 0 (by decide)),Z2049,Z2049⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩,⟨⟨Z883,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z883,Z883⟩,⟨Z1467,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),Z1467,Z1467⟩,⟨bk109.1.2.2.1.1,(zp false [18,23,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 24 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z907,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z907,Z907⟩,⟨Z1490,(zp true [31,41,61] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R (R u109 Z2328 109) u111 111),(R (zp false [18,27,33] [] 0 0 (by decide)) u92 92),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z182,(zb 51 0 (by decide)),Z182,Z182⟩,⟨Z1068,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1068,Z1068⟩,⟨Z1588,(zp false [29,53] [40] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.2.1.2.1.1,(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z354,(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u120 120),Z354,Z354⟩,⟨Z1202,(R (R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1202,Z1202⟩,⟨Z1833,(zp false [5,17,51] [] 0 0 (by decide)),Z1833,Z1833⟩,(zu 57 0 [56,59,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1330,(zp true [25,31,59] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2082,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z2082,Z2082⟩,(R u128 (zu 61 1 [63,53,45] (by decide)) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 28 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,(zp true [11,28,61] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1515,(zp true [35,59,61] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk49.1.1.1.1.2.2,(zp false [20,23,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 59 3 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1104,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1104,Z1104⟩,⟨Z1610,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1610,Z1610⟩,(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨Z376,(R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u120 120),Z376,Z376⟩,⟨Z1244,(R (R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1244,Z1244⟩,⟨Z1876,(zp false [5,23,54] [] 0 0 (by decide)),Z1876,Z1876⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (zp true [7,21,25] [] 0 0 (by decide)) u86 86),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1359 u92 92),(zp true [25,59,62] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2180,(zp false [17,18,30] [] 0 0 (by decide)),Z2180,Z2180⟩,(R u128 (R u112 (zu 63 1 [62,47,31] (by decide)) 112) 128)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 35 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z995,(zp true [11,59,61] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1532,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1532,Z1532⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R u14 Z264 14),(zb 62 4 (by decide)),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1154,(zp true [19,22,26] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R u16 Z1631 16),(zp false [3,23,24] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z429,(zp true [28,31] [32] 0 1 (by decide)),Z429,Z429⟩,⟨Z1281,(zp true [22,28,59] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z1959,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),Z1959,Z1959⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R u14 Z688 14),(zp true [7,31,59] [] 0 0 (by decide)),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1409 u92 92),(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2225 43),(zp false [17,24,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 7 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 41 5 (by decide)),Z141,Z141⟩,⟨Z1018,(R (R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1018,Z1018⟩,⟨(R (R Z1571 u78 78) u86 86),(zp false [18,23] [40] 1 0 (by decide)),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z330,(zp true [11,25] [32] 0 1 (by decide)),Z330,Z330⟩,⟨Z1183,(R (R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1183,Z1183⟩,⟨Z1731,(zp false [3,29,54] [] 0 0 (by decide)),Z1731,Z1731⟩,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨Z500,(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),Z500,Z500⟩,⟨Z1313,(zp true [22,61,62] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2028,(zp false [9,17,53] [] 0 0 (by decide)),Z2028,Z2028⟩,bk109.2.2.2.2.1⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(zp true [11,14,31] [] 0 0 (by decide)),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1426,(zp true [28,41,59] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk45.1.2.2.1.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 25 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z930 u86 86),(zp true [11,22,62] [] 0 0 (by decide)),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1494,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1494,Z1494⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z186,(zb 53 1 (by decide)),Z186,Z186⟩,⟨(R Z1089 u86 86),(zp true [14,28,31] [] 0 0 (by decide)),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1592,(zp false [3,5,51] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.2.1.1.1.2.1,(zp false [29,30,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z360,(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),Z360,Z360⟩,⟨Z1212,(R (R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1212,Z1212⟩,⟨Z1847,(zp false [5,18,51] [] 0 0 (by decide)),Z1847,Z1847⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,14,21] [] 0 0 (by decide)) u86 86),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1340,(zp true [25,35,59] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,29,30] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 31 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z980,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z980,Z980⟩,⟨Z1519,(R (R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1519,Z1519⟩,⟨bk113.1.1.1.2.1,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1108,(zp true [14,38,61] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1615,(zp false [3,17,53] [] 0 0 (by decide)),Z1615,Z1615⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨Z385,(zp true [22,62] [32] 0 1 (by decide)),Z385,Z385⟩,⟨(R (R Z1251 u86 86) u120 120),(zp true [22,25,28] [] 0 0 (by decide)),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R Z1885 u108 108),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1365,(zp true [26,28,59] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R Z2203 u108 108),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R Z2203 u108 108),(R Z2203 u108 108)⟩,(R u128 (R u112 (zu 63 1 [59,47,31] (by decide)) 112) 128)⟩⟩,⟨⟨⟨Z88,(zb 37 3 (by decide)),Z88,Z88⟩,⟨Z999,(zp true [14,19,25] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1537,(zp true [59,61,62] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [7,26] [16] 1 0 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1160,(zp true [19,22,62] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R u16 Z1639 16),(zp false [3,23,33] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,(zu 53 0 [52,61,37] (by decide))⟩,⟨⟨Z455,(R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u120 120),Z455,Z455⟩,⟨Z1292,(R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1292,Z1292⟩,⟨Z1967,(zp false [6,20,29] [] 0 0 (by decide)),Z1967,Z1967⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨(R u16 Z730 16),(R (zp true [7,37,62] [] 0 0 (by decide)) u102 102),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1414,(zp true [26,59,61] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 42 3 (by decide)),Z163,Z163⟩,⟨Z1025,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1025,Z1025⟩,⟨Z1575,(zp false [20,29] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.2.2.1.2.2,(zp false [24,29,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z335,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),Z335,Z335⟩,⟨Z1187,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1187,Z1187⟩,⟨Z1755,(zp false [3,51,53] [] 0 0 (by decide)),Z1755,Z1755⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120)⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1317,(zp true [25,26,59] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2038,(zp false [9,18,29] [] 0 0 (by decide)),Z2038,Z2038⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1431,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1431,Z1431⟩,⟨bk45.2.1.1.2.2.2,(zp false [18,20,51] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 26 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z934 u86 86),(zp true [11,25,59] [] 0 0 (by decide)),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1503,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),Z1503,Z1503⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp false [18,29,54] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩⟩,⟨⟨Z190,(zb 57 0 (by decide)),Z190,Z190⟩,⟨Z1096,(zp true [14,28,62] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1602,(zp false [3,9,20] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨Z2648,(zp false [29,33,54] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z365,(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),Z365,Z365⟩,⟨(R Z1223 u56 56),(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1856,(zp false [5,20,30] [] 0 0 (by decide)),Z1856,Z1856⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨(R u16 Z576 16),(zp true [7,14,31] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1350,(zp true [25,38,59] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,29,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 11 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z986,(R (R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z986,Z986⟩,⟨Z1523,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1523,Z1523⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 61 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1112,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1112,Z1112⟩,⟨Z1620,(zp false [3,18,29] [] 0 0 (by decide)),Z1620,Z1620⟩,bk49.2.2.1.2.1⟩,⟨⟨Z392,(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u120 120),Z392,Z392⟩,⟨Z1255,(zp true [22,26,28] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z1890,(zp false [5,29,53] [] 0 0 (by decide)),Z1890,Z1890⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,25,61] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1385,(zp true [26,31,38] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.1.2.2.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 38 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1003,(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),Z1003,Z1003⟩,⟨Z1546,(zp false [5,53] [40] 1 0 (by decide)),Z1546,Z1546⟩,⟨bk49.1.2.2.2.1,(zp false [23,29,39] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (zp true [7,55] [16] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1175,(zp true [19,26,62] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨(R u128 Z1655 128),(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),(R u128 Z1655 128),(R u128 Z1655 128)⟩,(R (R (zl 53 1 [52,55,49,61,37] (by decide)) u102 102) u120 120)⟩,⟨⟨(R u14 Z472 14),(zp true [31,59] [16] 1 0 (by decide)),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1305,(R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1305,Z1305⟩,⟨Z2006,(zp false [6,29,53] [] 0 0 (by decide)),Z2006,Z2006⟩,(R (R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92) u108 108)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1418,(zp true [28,31,61] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨Z167,(zb 44 4 (by decide)),Z167,Z167⟩,⟨Z1034,(zp true [14,25,31] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1579,(zp false [20,51] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨Z2574,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z2574,Z2574⟩⟩,⟨⟨Z343,(zp true [14,31] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1193,(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1193,Z1193⟩,⟨(R Z1780 u102 102),(zp false [5,9,29] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,bk49.2.2.2.1.1⟩,⟨⟨(R Z511 u78 78),(zp true [7,11,14] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1321,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1321,Z1321⟩,⟨(R Z2046 u111 111),(zp false [9,20,53] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,21,25] [] 0 0 (by decide)) u86 86),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1435,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1435,Z1435⟩,⟨bk109.2.1.1.1.1,(zp false [18,23,30] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 27 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z957,(zp true [11,26,59] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1509,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1509,Z1509⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [18,51,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z194,(zb 59 0 (by decide)),Z194,Z194⟩,⟨Z1100,(zp true [14,31,61] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1606,(zp false [3,9,53] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R Z2653 u56 56),(zp false [29,53,54] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u16 Z370 16),(zp true [22,35] [32] 0 1 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1227 u56 56),(R (R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1862,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),Z1862,Z1862⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z589,(zp true [7,14,62] [] 0 0 (by decide)),Z589,Z589⟩,⟨(R Z1354 u92 92),(R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2175,(zp false [17,18,20] [] 0 0 (by decide)),Z2175,Z2175⟩,(R u128 (zu 62 1 [63,54,30] (by decide)) 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 33 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z991,(zp true [11,41,59] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u14 Z1527 14),(zp true [38,59,61] [] 0 0 (by decide)),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨bk113.1.1.2.1.1,(zp false [20,53,57] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R u14 Z256 14),(m.conC 6 (by decide)),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1148,(zp true [14,59,62] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1624,(zp false [3,18,53] [] 0 0 (by decide)),Z1624,Z1624⟩,bk113.2.2.1.1.2.2⟩,⟨⟨(R Z403 u80 80),(zp true [26,31] [16] 1 0 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1267,(zp true [22,26,61] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z1949,(zp false [5,51,54] [] 0 0 (by decide)),Z1949,Z1949⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1403,(zp true [26,31,62] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk43.1.2.2.1.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 41 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1007,(R (zp true [14,21,25] [] 0 0 (by decide)) u86 86),Z1007,Z1007⟩,⟨(R (R Z1566 u78 78) u86 86),(zp false [17,20] [40] 1 0 (by decide)),(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,⟨bk49.1.2.2.2.2.1,(zp false [23,29,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z318,(zp true [7,59] [16] 1 0 (by decide)),Z318,Z318⟩,⟨Z1179,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1179,Z1179⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,(R (R (zl 53 1 [52,49,61,37,21] (by decide)) u86 86) u102 102)⟩,⟨⟨Z488,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z488,Z488⟩,⟨Z1309,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1309,Z1309⟩,⟨Z2020,(zp false [9,17,23] [] 0 0 (by decide)),Z2020,Z2020⟩,bk45.2.2.2.1.1⟩,⟨⟨(R Z776 u111 111),(zp true [7,59,62] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1422,(R (R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1422,Z1422⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨Z178,(zb 48 2 (by decide)),Z178,Z178⟩,⟨(R Z1040 u92 92),(zp true [14,25,61] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1584,(zp false [23,24] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z349,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),Z349,Z349⟩,⟨Z1197,(R (R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1197,Z1197⟩,⟨bk43.1.1.2.1.2.2,(zp false [5,17,23] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.2.2.2.1.2.1⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,11,25] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1325,(zp true [25,31,35] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2050,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2050,Z2050⟩,(R u128 (zu 61 1 [60,63,53] (by decide)) 128)⟩,⟨⟨Z894,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z894,Z894⟩,⟨Z1468,(R (zp true [31,37,61] [] 0 0 (by decide)) u102 102),Z1468,Z1468⟩,⟨bk109.1.2.1.2.2.1,(zp false [18,23,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 24 3 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z923,(zp true [11,22,26] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1491,(zp true [31,41,62] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨Z2329,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2329,Z2329⟩⟩,⟨⟨Z183,(zb 51 1 (by decide)),Z183,Z183⟩,⟨Z1082,(zp true [14,26,59] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1589,(zp false [3,5,17] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.2.1.1.2.1,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z356,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),Z356,Z356⟩,⟨Z1203,(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),Z1203,Z1203⟩,⟨Z1837,(zp false [5,17,53] [] 0 0 (by decide)),Z1837,Z1837⟩,(zu 57 0 [56,61,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,11,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1333,(zp true [25,31,61] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨(R u112 Z2084 112),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R u128 (zu 61 1 [63,53,29] (by decide)) 128)⟩⟩,⟨⟨⟨Z35,(zb 28 5 (by decide)),Z35,Z35⟩,⟨Z970,(zp true [11,28,62] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1516,(zp true [35,61,62] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk49.1.1.1.1.2.1,(zp false [20,24,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 59 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1105,(R (R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1105,Z1105⟩,⟨Z1611,(zp false [3,17,29] [] 0 0 (by decide)),Z1611,Z1611⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120)⟩,⟨⟨Z380,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),Z380,Z380⟩,⟨(R Z1248 u86 86),(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z1879,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z1879,Z1879⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1360,(zp true [25,61,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2199,(zp false [17,18,51] [] 0 0 (by decide)),Z2199,Z2199⟩,(R u128 (R u112 (zu 63 1 [61,59,47] (by decide)) 112) 128)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 37 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z996,(zp true [11,59,62] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u14 Z1533 14),(R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [23,27,33] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R u14 Z265 14),(zb 62 5 (by decide)),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1155,(zp true [19,22,28] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R u16 Z1633 16),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R u16 Z1633 16),(R u16 Z1633 16)⟩,bk113.2.2.1.2.2.1⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1283,(zp true [22,28,61] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨Z1962,(zp false [6,17,51] [] 0 0 (by decide)),Z1962,Z1962⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R u14 Z696 14),(zp true [7,31,62] [] 0 0 (by decide)),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R Z1410 u92 92),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 8 2 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 42 0 (by decide)),Z159,Z159⟩,⟨Z1019,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1019,Z1019⟩,⟨Z1572,(zp false [20,23] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z331,(zp true [11,26] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1184,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1184,Z1184⟩,⟨Z1742,(zp false [3,30,51] [] 0 0 (by decide)),Z1742,Z1742⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z501,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),Z501,Z501⟩,⟨Z1314,(zp true [25,26,28] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2029,(zp false [9,17,57] [] 0 0 (by decide)),Z2029,Z2029⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1427,(zp true [28,41,62] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk45.1.2.2.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 26 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z931 u86 86),(zp true [11,25,31] [] 0 0 (by decide)),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1497,(zp true [31,59,61] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk45.2.1.2.1.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z187,(m.conC 3 (by decide)),Z187,Z187⟩,⟨(R Z1090 u86 86),(zp true [14,28,38] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1599,(zp false [3,5,53] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨Z2628,(zp false [29,30,54] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [21,28] [16] 1 0 (by decide)) u86 86),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1215,(R (zp true [21,28,59] [] 0 0 (by decide)) u86 86),Z1215,Z1215⟩,⟨Z1849,(zp false [5,20,23] [] 0 0 (by decide)),Z1849,Z1849⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,14,25] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1341,(R (R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1341,Z1341⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [9,29,33] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 31 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z983,(zp true [11,31,59] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1520,(R (R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1520,Z1520⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 61 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1109,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1109,Z1109⟩,⟨Z1616,(zp false [3,18,23] [] 0 0 (by decide)),Z1616,Z1616⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨Z386,(zp true [25,31] [16] 1 0 (by decide)),Z386,Z386⟩,⟨(R Z1252 u120 120),(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z1887 u108 108),(zp false [5,29,30] [] 0 0 (by decide)),(R Z1887 u108 108),(R Z1887 u108 108)⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(zp true [7,22,62] [] 0 0 (by decide)),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1371,(zp true [26,28,61] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R Z2204 u108 108),(zp false [17,20,29] [] 0 0 (by decide)),(R Z2204 u108 108),(R Z2204 u108 108)⟩,(R u128 (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) 128)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 37 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1000,(zp true [14,19,26] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R u14 Z1538 14),(zp false [3,20] [40] 1 0 (by decide)),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨bk49.1.2.2.1.1,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(zp true [7,28] [32] 0 1 (by decide)),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1164,(zp true [19,25,35] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R u16 Z1642 16),(zp false [3,23,51] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,(zu 53 0 [49,61,37] (by decide))⟩,⟨⟨Z459,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),Z459,Z459⟩,⟨Z1293,(zp true [22,35,61] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z1968,(zp false [6,23,29] [] 0 0 (by decide)),Z1968,Z1968⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1415,(zp true [26,59,62] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 42 4 (by decide)),Z164,Z164⟩,⟨Z1027,(zp true [14,22,59] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1576,(zp false [20,30] [40] 1 0 (by decide)),Z1576,Z1576⟩,⟨bk113.2.1.1.1.1,(zp false [24,29,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z336,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),Z336,Z336⟩,⟨Z1189,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1189,Z1189⟩,⟨Z1772,(zp false [3,51,54] [] 0 0 (by decide)),Z1772,Z1772⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1318,(zp true [25,26,61] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2041,(zp false [9,20,23] [] 0 0 (by decide)),Z2041,Z2041⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,19,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1432,(zp true [28,59,61] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨(R u45 Z2312 45),(zp false [18,23,24] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 26 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z936,(zp true [11,25,61] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1504,(R (zp true [35,37,61] [] 0 0 (by decide)) u102 102),Z1504,Z1504⟩,⟨(R u112 bk109.2.2.1.1.2 112),(zp false [18,29,57] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩⟩,⟨⟨Z191,(zb 57 3 (by decide)),Z191,Z191⟩,⟨Z1097,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1097,Z1097⟩,⟨Z1603,(zp false [3,9,23] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨(R Z2650 u56 56),(zp false [29,39,54] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z366,(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),Z366,Z366⟩,⟨(R Z1224 u56 56),(R (R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1858,(zp false [5,20,51] [] 0 0 (by decide)),Z1858,Z1858⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1351,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1351,Z1351⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,29,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 33 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z988,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z988,Z988⟩,⟨Z1524,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1524,Z1524⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,29,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 61 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1113,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1113,Z1113⟩,⟨Z1621,(zp false [3,18,30] [] 0 0 (by decide)),Z1621,Z1621⟩,bk49.2.1.2.2.2.1⟩,⟨⟨Z395,(zp true [25,59] [16] 1 0 (by decide)),Z395,Z395⟩,⟨Z1257,(zp true [22,26,41] [] 0 0 (by decide)),Z1257,Z1257⟩,⟨bk45.1.1.2.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,bk107.2.2.2.2.1.2⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,25,62] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1386,(zp true [26,31,41] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 38 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1004,(zp true [14,19,38] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1549,(zp false [6,20] [40] 1 0 (by decide)),Z1549,Z1549⟩,⟨bk49.1.2.2.1.2.2,(zp false [23,29,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z300,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),Z300,Z300⟩,⟨Z1176,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1176,Z1176⟩,⟨(R u128 Z1660 128),(zp false [3,24,29] [] 0 0 (by decide)),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u86 86) u120 120)⟩,⟨⟨Z475,(zp true [31,61] [16] 1 0 (by decide)),Z475,Z475⟩,⟨Z1306,(zp true [22,38,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2008,(zp false [6,29,54] [] 0 0 (by decide)),Z2008,Z2008⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1419,(zp true [28,31,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.2.1.2.2.1.1,(zp false [17,29,30] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨Z172,(m.conC 4 (by decide)),Z172,Z172⟩,⟨(R Z1036 u92 92),(zp true [14,25,41] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1581,(zp false [20,53] [40] 1 0 (by decide)),Z1581,Z1581⟩,⟨Z2575,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z344,(R (R (zp true [14,55] [16] 0 0 (by decide)) u56 56) u120 120),Z344,Z344⟩,⟨Z1194,(R (zp true [21,25,26] [] 0 0 (by decide)) u86 86),Z1194,Z1194⟩,⟨Z1781,(zp false [5,9,53] [] 0 0 (by decide)),Z1781,Z1781⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨Z512,(zp true [7,11,19] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1322,(zp true [25,28,59] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨(R Z2047 u111 111),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1439,(zp true [31,35,59] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨bk109.1.2.2.1.2,(zp false [18,23,33] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 28 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z958,(zp true [11,26,61] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1510,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1510,Z1510⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 59 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1101,(zp true [14,31,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1607,(zp false [3,17,18] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨(R Z2654 u56 56),(zp false [29,53,57] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1232,(R (R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1232,Z1232⟩,⟨Z1867,(zp false [5,23,29] [] 0 0 (by decide)),Z1867,Z1867⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z593,(zp true [7,19,26] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R Z1355 u92 92),(R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2176,(zp false [17,18,23] [] 0 0 (by decide)),Z2176,Z2176⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 35 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z992,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z992,Z992⟩,⟨Z1528,(zp true [38,61,62] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk113.1.2.1.1.1,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u14 Z261 14),(zb 62 1 (by decide)),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1149,(zp true [14,61,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1625,(zp false [3,18,57] [] 0 0 (by decide)),Z1625,Z1625⟩,bk113.2.2.1.1.2.1⟩,⟨⟨(R Z404 u80 80),(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1276,(zp true [22,26,62] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z1950,(zp false [5,53,54] [] 0 0 (by decide)),Z1950,Z1950⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(zp true [7,28,59] [] 0 0 (by decide)),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1404,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1404,Z1404⟩,⟨bk43.1.2.2.1.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zb 3 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 41 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1008,(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),Z1008,Z1008⟩,⟨(R Z1568 u78 78),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨bk49.1.2.1.1.2.2,(zp false [23,30,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z320,(zp true [7,59] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1180,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1180,Z1180⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,(R (R (R (zl 53 1 [55,49,61,37,21] (by decide)) u86 86) u102 102) u120 120)⟩,⟨⟨Z489,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),Z489,Z489⟩,⟨Z1310,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1310,Z1310⟩,⟨Z2021,(zp false [9,17,24] [] 0 0 (by decide)),Z2021,Z2021⟩,bk45.2.2.2.2.2.1⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(zp true [7,61,62] [] 0 0 (by decide)),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1423,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),Z1423,Z1423⟩,⟨bk43.2.2.1.1.1,(zp false [17,29,54] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z179,(zb 48 3 (by decide)),Z179,Z179⟩,⟨(R Z1041 u92 92),(zp true [14,25,62] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1585,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z1585,Z1585⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z350,(zp true [14,62] [16] 0 0 (by decide)),Z350,Z350⟩,⟨Z1198,(R (zp true [21,25,59] [] 0 0 (by decide)) u86 86),Z1198,Z1198⟩,⟨bk43.1.1.2.2.1.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [7,11,26] [] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1326,(R (zp true [25,31,37] [] 0 0 (by decide)) u102 102),Z1326,Z1326⟩,⟨Z2053,(zp false [9,24,29] [] 0 0 (by decide)),Z2053,Z2053⟩,(R u128 (zu 61 1 [60,63,29] (by decide)) 128)⟩,⟨⟨Z904,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z904,Z904⟩,⟨Z1471,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1471,Z1471⟩,⟨bk109.1.2.1.2.1,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 25 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z924,Z924⟩,⟨Z1492,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1492,Z1492⟩,⟨bk45.2.1.2.2.1,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z184,(zb 51 4 (by decide)),Z184,Z184⟩,⟨Z1083,(zp true [14,26,61] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1590,(zp false [3,5,18] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [27,54,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u16 Z358 16),(zp true [19,62] [16] 1 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1206,(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),Z1206,Z1206⟩,⟨Z1840,(zp false [5,18,23] [] 0 0 (by decide)),Z1840,Z1840⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,11,61] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1338,(zp true [25,31,62] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨(R u112 Z2093 112),(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),(R u112 Z2093 112),(R u112 Z2093 112)⟩,(R u128 (zu 61 1 [63,45,29] (by decide)) 128)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 29 3 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z971,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z971,Z971⟩,⟨Z1517,(R (R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1517,Z1517⟩,⟨bk49.1.1.2.1.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 59 5 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1106,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1106,Z1106⟩,⟨Z1612,(zp false [3,17,30] [] 0 0 (by decide)),Z1612,Z1612⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u120 120)⟩,⟨⟨Z382,(zp true [22,59] [32] 0 1 (by decide)),Z382,Z382⟩,⟨(R (R Z1249 u86 86) u120 120),(R (zp true [21,59,62] [] 0 0 (by decide)) u86 86),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z1882,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z1882,Z1882⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (zp true [7,21,59] [] 0 0 (by decide)) u86 86),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1361,(zp true [26,28,31] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2201,(zp false [17,18,53] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u128 (zu 63 1 [61,59,31] (by decide)) 128)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 37 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z997,(zp true [11,61,62] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R u14 Z1535 14),(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u113 Z2521 113),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u14 Z267 14),(zp true [7,11] [16] 1 0 (by decide)),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1156,(zp true [19,22,31] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1636,(zp false [3,23,29] [] 0 0 (by decide)),Z1636,Z1636⟩,bk113.2.1.2.2.2.2⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1286,(zp true [22,28,62] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨Z1964,(zp false [6,18,29] [] 0 0 (by decide)),Z1964,Z1964⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨Z724,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z724,Z724⟩,⟨(R Z1411 u92 92),(R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 42 1 (by decide)),Z161,Z161⟩,⟨Z1021,(R (zp true [14,21,61] [] 0 0 (by decide)) u86 86),Z1021,Z1021⟩,⟨Z1573,(zp false [20,24] [40] 1 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z332,(zp true [11,31] [16] 1 0 (by decide)),Z332,Z332⟩,⟨Z1185,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1185,Z1185⟩,⟨Z1749,(zp false [3,33,39] [] 0 0 (by decide)),Z1749,Z1749⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z505,(R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120),Z505,Z505⟩,⟨Z1315,(zp true [25,26,31] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2032,(zp false [9,18,23] [] 0 0 (by decide)),Z2032,Z2032⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(zp true [11,14,59] [] 0 0 (by decide)),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1428,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1428,Z1428⟩,⟨bk45.1.2.1.2.2.1,(zp false [18,20,23] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 26 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z932 u86 86),(zp true [11,25,35] [] 0 0 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1500,(zp true [31,59,62] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨(R u45 (R u14 Z2338 14) 45),(zp false [18,29,51] [] 0 0 (by decide)),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z188,(m.conC 9 (by decide)),Z188,Z188⟩,⟨(R Z1091 u86 86),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1600,(zp false [3,6,17] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨Z2636,(zp false [29,30,57] [] 0 0 (by decide)),Z2636,Z2636⟩⟩,⟨⟨Z363,(R (R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u86 86) u120 120),Z363,Z363⟩,⟨Z1218,(R (zp true [21,28,61] [] 0 0 (by decide)) u86 86),Z1218,Z1218⟩,⟨Z1850,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z1850,Z1850⟩,(zu 57 0 [61,49,25] (by decide))⟩,⟨⟨Z559,(zp true [7,14,26] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1342,(R (zp true [25,37,59] [] 0 0 (by decide)) u102 102),Z1342,Z1342⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [9,29,51] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 31 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z984,(zp true [11,31,61] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1521,(R (R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1521,Z1521⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,29,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 61 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1110,(zp true [14,41,59] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1617,(zp false [3,18,24] [] 0 0 (by decide)),Z1617,Z1617⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z389,(zp true [25,41] [32] 0 1 (by decide)),Z389,Z389⟩,⟨(R (R Z1253 u86 86) u120 120),(zp true [22,25,59] [] 0 0 (by decide)),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R Z1888 u108 108),(zp false [5,29,33] [] 0 0 (by decide)),(R Z1888 u108 108),(R Z1888 u108 108)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1383,(zp true [26,28,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R Z2205 u108 108),(zp false [17,20,30] [] 0 0 (by decide)),(R Z2205 u108 108),(R Z2205 u108 108)⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 38 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1001,(zp true [14,19,28] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R u14 Z1539 14),(zp false [5,20] [40] 1 0 (by decide)),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨bk49.1.2.1.2.2.1,(zp false [23,29,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(zp true [7,31] [16] 1 0 (by decide)),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1167,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1167,Z1167⟩,⟨(R Z1647 u64 64),(zp false [3,23,53] [] 0 0 (by decide)),(R Z1647 u64 64),(R Z1647 u64 64)⟩,(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨(R u14 Z466 14),(R (R (zp true [31,55] [32] 0 0 (by decide)) u56 56) u120 120),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1301,(R (R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1301,Z1301⟩,⟨Z1969,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z1969,Z1969⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z750,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z750,Z750⟩,⟨Z1416,(zp true [26,61,62] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 44 0 (by decide)),Z165,Z165⟩,⟨Z1028,(zp true [14,25,26] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1577,(zp false [20,33] [40] 1 0 (by decide)),Z1577,Z1577⟩,⟨bk113.1.2.2.2.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z340,(zp true [11,61] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1190,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1190,Z1190⟩,⟨(R Z1778 u102 102),(zp false [5,6,53] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120)⟩,⟨⟨Z509,(zp true [61,62] [16] 1 0 (by decide)),Z509,Z509⟩,⟨Z1319,(zp true [25,26,62] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨(R Z2043 u111 111),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1433,(zp true [28,59,62] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 27 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z941,(zp true [11,26,31] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1506,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1506,Z1506⟩,⟨bk109.2.1.2.2.2.1,(zp false [18,33,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨Z192,(zb 57 5 (by decide)),Z192,Z192⟩,⟨Z1098,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1098,Z1098⟩,⟨Z1604,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),Z1604,Z1604⟩,⟨(R Z2651 u56 56),(zp false [29,51,53] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u16 Z367 16),(zp true [22,25] [32] 0 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1225 u56 56),(R (R (R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u86 86) u102 102) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1859,(zp false [5,20,53] [] 0 0 (by decide)),Z1859,Z1859⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨Z579,(zp true [7,14,59] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1352,(zp true [25,41,59] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,51,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z989,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z989,Z989⟩,⟨(R u14 Z1525 14),(R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨bk113.1.1.2.2.1,(zp false [20,29,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z244,(zb 61 5 (by decide)),Z244,Z244⟩,⟨Z1114,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1114,Z1114⟩,⟨Z1622,(zp false [3,18,33] [] 0 0 (by decide)),Z1622,Z1622⟩,bk49.2.1.2.2.1⟩,⟨⟨Z398,(zp true [25,59] [32] 0 1 (by decide)),Z398,Z398⟩,⟨Z1258,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1258,Z1258⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk107.2.2.2.1.2.2⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1397,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1397,Z1397⟩,⟨bk43.2.1.1.1.1,(zp false [17,23,29] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 38 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1005,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1005,Z1005⟩,⟨Z1552,(zp false [6,29] [40] 0 0 (by decide)),Z1552,Z1552⟩,⟨bk49.1.2.2.1.2.1,(zp false [23,29,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z310,(R (R (zp true [7,55] [32] 0 0 (by decide)) u56 56) u120 120),Z310,Z310⟩,⟨Z1177,(zp true [19,28,62] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨(R u128 Z1666 128),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u128 Z1666 128),(R u128 Z1666 128)⟩,(R (R (R (zl 53 1 [52,55,49,37,21] (by decide)) u86 86) u102 102) u120 120)⟩,⟨⟨(R u14 Z477 14),(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1307,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1307,Z1307⟩,⟨Z2017,(zp false [6,29,57] [] 0 0 (by decide)),Z2017,Z2017⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1420,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1420,Z1420⟩,⟨bk43.2.1.2.1.1,(zp false [17,29,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨Z173,(m.conC 10 (by decide)),Z173,Z173⟩,⟨(R Z1037 u92 92),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1582,(zp false [20,54] [40] 1 0 (by decide)),Z1582,Z1582⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z346,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),Z346,Z346⟩,⟨Z1195,(R (zp true [21,25,28] [] 0 0 (by decide)) u86 86),Z1195,Z1195⟩,⟨(R Z1782 u102 102),(zp false [5,17,18] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,bk113.2.2.2.1.2.2⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,11,21] [] 0 0 (by decide)) u86 86),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1323,(zp true [25,28,61] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨(R Z2048 u111 111),(zp false [9,23,29] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1466,(R (R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1466,Z1466⟩,⟨bk109.1.2.1.2.2.2,(zp false [18,23,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 28 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z959,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z959,Z959⟩,⟨Z1513,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1513,Z1513⟩,⟨(R u128 (R u112 Z2475 112) 128),(zp false [20,23,29] [] 0 0 (by decide)),(R u128 (R u112 Z2475 112) 128),(R u128 (R u112 Z2475 112) 128)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 59 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1102,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1102,Z1102⟩,⟨Z1608,(zp false [3,17,20] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨Z2663,(zp false [30,33,51] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z372,(zp true [22,38] [32] 0 1 (by decide)),Z372,Z372⟩,⟨Z1233,(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),Z1233,Z1233⟩,⟨Z1869,(zp false [5,23,51] [] 0 0 (by decide)),Z1869,Z1869⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R (R Z613 u80 80) u108 108),(zp true [7,19,35] [] 0 0 (by decide)),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1356 u92 92),(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2177,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2177,Z2177⟩,(R u128 (R u112 (zu 63 1 [62,61,47] (by decide)) 112) 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 35 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z993,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z993,Z993⟩,⟨(R u14 Z1529 14),(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨bk113.1.1.2.2.2.2,(zp false [23,24,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R u14 Z262 14),(zb 62 2 (by decide)),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1151,(R (R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1151,Z1151⟩,⟨Z1626,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z1626,Z1626⟩,bk113.2.2.1.1.1⟩,⟨⟨(R Z405 u80 80),(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1278,(zp true [22,28,41] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z1953,(zp false [5,53,57] [] 0 0 (by decide)),Z1953,Z1953⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (zp true [7,31,37] [] 0 0 (by decide)) u102 102),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R Z1407 u92 92),(R (R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 41 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1009,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1009,Z1009⟩,⟨(R (R Z1569 u78 78) u86 86),(zp false [17,51] [40] 1 0 (by decide)),(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨bk113.1.2.2.1.1,(zp false [23,51,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z328,(zp true [7,61] [16] 1 0 (by decide)),Z328,Z328⟩,⟨Z1181,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1181,Z1181⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,29,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z495,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),Z495,Z495⟩,⟨Z1311,(zp true [22,59,61] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z2022,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2022,Z2022⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1424,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1424,Z1424⟩,⟨bk45.1.2.2.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z180,(zb 48 4 (by decide)),Z180,Z180⟩,⟨Z1044,(zp true [14,26,28] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1586,(zp false [23,29] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨bk113.2.1.2.2.1,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z351,(zp true [14,62] [32] 0 0 (by decide)),Z351,Z351⟩,⟨Z1199,(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),Z1199,Z1199⟩,⟨bk107.1.1.2.1.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,11,28] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1327,(zp true [25,31,41] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2062,(zp false [9,24,57] [] 0 0 (by decide)),Z2062,Z2062⟩,(R u128 (zu 61 1 [63,57,53] (by decide)) 128)⟩,⟨⟨Z905,(R (R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z905,Z905⟩,⟨Z1477,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1477,Z1477⟩,⟨bk109.1.2.1.1.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 23 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
