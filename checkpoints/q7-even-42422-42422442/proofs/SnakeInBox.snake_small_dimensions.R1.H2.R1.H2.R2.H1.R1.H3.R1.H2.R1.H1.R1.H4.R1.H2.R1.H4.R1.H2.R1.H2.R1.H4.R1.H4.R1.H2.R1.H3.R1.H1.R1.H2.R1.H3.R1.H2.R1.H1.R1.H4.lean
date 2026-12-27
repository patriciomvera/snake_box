import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s41508 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956300009) (lf 1062965521677123622) (lf 57349)) (node (lf 97318121824421) (lf 3539321) (lf 8707800059272789360708) (lf 97318121824421)) (node (lf 97926681079912863791333380) (lf 92368640737310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1134999473395974184) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 17248952545) (lf 7674584199774221926408) (lf 110511187370119)) (node (lf 61027123585067) (lf 756688302966595608) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893214411) (lf 954865385248292922) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803303) (lf 1135012670757371968) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14026940559) (lf 3162411) (lf 140753863868436) (lf 14026940559)) (node (lf 93696104703966975552176150) (lf 102266124582947) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085573321) (lf 954857689203769368) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127393965) (lf 8855301946572114755638) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1843353) (lf 3293521) (lf 1153019372953288752) (lf 1843353)) (node (lf 94905178124557991190806554) (lf 900825489529700416) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288969) (lf 112161729380382) (lf 6510288969) (lf 6510288969)) (node (lf 9445818463007429755056) (lf 8265096218100487585864) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1597575) (lf 8389615731) (lf 116010288382000) (lf 1597575)) (node (lf 101716705222793) (lf 10939924510) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302181895) (lf 819747500822282280) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 7600959370658021179432) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 3260675) (lf 8560117987306438590472) (lf 5033287691)) (node (lf 97318390276241) (lf 927831143637172248) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912724082885) (lf 1008916277358231624) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579048063144) (lf 1080980470345105492) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 115460667523219) (lf 3408183) (lf 8560118002699601379364) (lf 115460667523219)) (node (lf 9076653869361651925142) (lf 123158389948512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855446076609906966672) (lf 8264961083723387158552) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192090831) (lf 9298239977124063477814) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1315106069458231330) (lf 3440993) (lf 9003074054247129382960) (lf 1315106069458231330)) (node (lf 1564735) (lf 954873085252239432) (lf 1564735) (lf 1564735)) (node (lf 9150593986187708924056) (lf 1080963973643681822) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 68727597867093) (lf 9150593983432754987092) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 13221568645) (lf 68727329366077) (lf 950367285863284792) (lf 13221568645)) (node (lf 102815948431499) (lf 105562780467235) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259970569) (lf 112161729937484) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 112161729380398) (lf 7449944167) (lf 7449944167))) (node (node (lf 1417361) (lf 3162383) (lf 9002947931467330224136) (lf 1417361)) (node (lf 11289920815357227327522) (lf 107214866432030) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 100949364644899552838074382) (lf 1080980468466057300) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 918836583665713198) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893319) (lf 3326269) (lf 7010555472807673069606) (lf 10268893319)) (node (lf 11511308769138242404392) (lf 109964249595950) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 102762089264516544363790356) (lf 9150449835259330035736) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722499121) (lf 8265096210403906191418) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88859811120682653817520134) (lf 3359083) (lf 8560172056890246201400) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 1008919579315667022) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 1008916274136809502) (lf 6510321741) (lf 6510321741)) (node (lf 16712114389) (lf 936823495659749384) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 11208351879) (lf 17248936127) (lf 950373883335802942) (lf 11208351879)) (node (lf 15906218149) (lf 116561319952468) (lf 15906218149) (lf 15906218149)) (node (lf 128107668971721) (lf 136349106503726) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 864793394579767354) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431691) (lf 3408159) (lf 936838887815544852) (lf 113809185431691)) (node (lf 16376070322) (lf 107213658374184) (lf 16376070322) (lf 16376070322)) (node (lf 53331750412365) (lf 6862945483724127797272) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429788191944845590604) (lf 1135017065582231598) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 101715094462601) (lf 3211591) (lf 1153049059096592422) (lf 101715094462601)) (node (lf 16711622825) (lf 1135014320695902262) (lf 16711622825) (lf 16711622825)) (node (lf 1777875) (lf 9150593950447406153752) (lf 1777875) (lf 1777875)) (node (lf 141303419363505) (lf 9298077853035035983936) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31339370061863) (lf 3539313) (lf 1098986069003108412) (lf 31339370061863)) (node (lf 141300197695665) (lf 1135043458626453624) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821457) (lf 1135043453861691422) (lf 17248821457) (lf 17248821457)) (node (lf 2023667) (lf 116010288283668) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 155655) (lf 136905641238713) (lf 950360687853895722) (lf 155655)) (node (lf 101716705222823) (lf 3391869) (lf 1153049061109858372) (lf 101716705222823)) (node (lf 117111478853765) (lf 102264245534750) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 9150404808059149271080) (lf 1925283) (lf 1925283))) (node (node (lf 110512261111941) (lf 141304224751841) (lf 6567788562548890320904) (lf 110512261111941)) (node (lf 61026049777679) (lf 94568939978776) (lf 61026049777679) (lf 61026049777679)) (node (lf 8634004080183119200394) (lf 1135009370343440442) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915945) (lf 1080973873275338824) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14026940553) (lf 3326251) (lf 6789149506826970382372) (lf 14026940553)) (node (lf 105015777091751) (lf 105564659515427) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573265) (lf 1135001674298916888) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298240007368015970476) (lf 7600959378354602573878) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12953264273) (lf 3473749) (lf 8707691961886615994416) (lf 12953264273)) (node (lf 138001260109995) (lf 954868685058244672) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973286937) (lf 136350985551902) (lf 5973286937) (lf 5973286937)) (node (lf 111830139851395719213236274) (lf 9150666034429723279432) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1335443) (lf 8255266875) (lf 950373882396278832) (lf 1335443)) (node (lf 6789194545579406164104) (lf 107213659177000) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512007) (lf 918826692624613416) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 8265060171711282511912) (lf 15906709733) (lf 15906709733))) (node (node (lf 1400971) (lf 3326211) (lf 140746615652360) (lf 1400971)) (node (lf 106114751733905) (lf 954870333587488792) (lf 106114751733905) (lf 106114751733905)) (node (lf 15906480331) (lf 927853683088670796) (lf 15906480331) (lf 15906480331)) (node (lf 9150666052578913616040) (lf 1117015864433901664) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1243039678253408274) (lf 3211577) (lf 8560145024297365651492) (lf 1243039678253408274)) (node (lf 1515577) (lf 136350985551907) (lf 1515577) (lf 1515577)) (node (lf 696403) (lf 7084387477402337886232) (lf 696403) (lf 696403)) (node (lf 16040943823) (lf 9298023806540972556346) (lf 16040943823) (lf 16040943823))) (node (node (lf 125905692598437) (lf 3539297) (lf 1062947375842558002) (lf 125905692598437)) (node (lf 35738356211759) (lf 1080973874818842696) (lf 35738356211759) (lf 35738356211759)) (node (lf 761883) (lf 954865381221548062) (lf 761883) (lf 761883)) (node (lf 13724918087124272316500) (lf 9298240000213807661152) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1105927) (lf 14020088513050138345532) (lf 1098994319904112696) (lf 1105927)) (node (lf 1053936882281627786) (lf 109962102702152) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527523827993837576) (lf 131952939237488) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927719) (lf 136350985551918) (lf 7449927719) (lf 7449927719))) (node (node (lf 1679493) (lf 3195157) (lf 6789149494732342476814) (lf 1679493)) (node (lf 12550856883) (lf 113262784528414) (lf 12550856883) (lf 12550856883)) (node (lf 114912858267791) (lf 1117015862554853472) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 1116994970222805038) (lf 16846250155) (lf 16846250155))) (node (node (lf 819738705199775878) (lf 3440961) (lf 6789203551122010554406) (lf 819738705199775878)) (node (lf 12416639145) (lf 131954482479150) (lf 12416639145) (lf 12416639145)) (node (lf 134154915848402) (lf 7822320290746845429784) (lf 134154915848402) (lf 134154915848402)) (node (lf 111225344864161882050265136) (lf 9298167921729048674362) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 127004935774343) (lf 3260781) (lf 9002947957855609290808) (lf 127004935774343)) (node (lf 35738222010417) (lf 1080980471888609364) (lf 35738222010417) (lf 35738222010417)) (node (lf 8389369933) (lf 954875276826345502) (lf 8389369933) (lf 8389369933)) (node (lf 16443547861) (lf 116008006352910) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 7305658333200028598407) (lf 140754267586798) (lf 140751649931332) (lf 7305658333200028598407)) (node (lf 26941189349391) (lf 131951059927075) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443769540) (lf 900819990696493110) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642341) (lf 954865387127341114) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 927820697673220230) (lf 3522847) (lf 936846584397053972) (lf 927820697673220230)) (node (lf 34638441930803) (lf 837761900606865448) (lf 34638441930803) (lf 34638441930803)) (node (lf 62128917192783) (lf 7600815246673852039192) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639757) (lf 1117015860944044078) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 119309428007049) (lf 3539273) (lf 8707664936990316838954) (lf 119309428007049)) (node (lf 9150449853405433495704) (lf 918841538850160698) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1728711) (lf 819747494782369822) (lf 1728711) (lf 1728711)) (node (lf 132507057856689) (lf 8855446067257749012544) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 57728185999399) (lf 3195253) (lf 1099005860212703292) (lf 57728185999399)) (node (lf 1597507) (lf 83572547764248) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 864785697729937448) (lf 876647) (lf 876647)) (node (lf 16577781943) (lf 114354779979796) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1106053) (lf 136904835801273) (lf 950373881993625642) (lf 1106053)) (node (lf 128105521160359) (lf 3539325) (lf 8781695128555888640080) (lf 128105521160359)) (node (lf 7822338331541218279556) (lf 113259361976350) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 8264979106917989695528) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6198790635083801870468) (lf 141303956250817) (lf 7231889363602151653384) (lf 6198790635083801870468)) (node (lf 62125695688745) (lf 878301993096364056) (lf 62125695688745) (lf 62125695688745)) (node (lf 59928820162629) (lf 954868683783176256) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388457) (lf 1008918478260535372) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456905) (lf 3309873) (lf 765702100633337892) (lf 11879456905)) (node (lf 135802102669479) (lf 109962706837576) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353741) (lf 954846689523777560) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929839) (lf 7822338321638029361206) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 352291) (lf 3424599) (lf 855780690384879664) (lf 352291)) (node (lf 137451504287914) (lf 1080969471201902627) (lf 137451504287914) (lf 137451504287914)) (node (lf 16711885013) (lf 105557411610654) (lf 16711885013) (lf 16711885013)) (node (lf 16577880243) (lf 8265096220299510841420) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409359877) (lf 16980598971) (lf 950360688390766642) (lf 1409359877)) (node (lf 8560118009301034123400) (lf 13087408174) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1646665) (lf 1080956279210246184) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 9150539916047970631720) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 3514795) (lf 7674728314962298044424) (lf 13624500363)) (node (lf 864788446778294416) (lf 1116999920173121560) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15906480325) (lf 1117004867438575692) (lf 15906480325) (lf 15906480325)) (node (lf 7315742795) (lf 1135043457082949752) (lf 7315742795) (lf 7315742795))) (node (node (lf 1237015) (lf 3359035) (lf 1153052357497307172) (lf 1237015)) (node (lf 31339772715033) (lf 138550009159804) (lf 31339772715033) (lf 31339772715033)) (node (lf 1745107) (lf 7822257240352062128152) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 8855337977568157040698) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15369347237) (lf 3309923) (lf 1153025970157371442) (lf 15369347237)) (node (lf 34638576148511) (lf 1135017070347386952) (lf 34638576148511) (lf 34638576148511)) (node (lf 614427) (lf 918839882200645662) (lf 614427) (lf 614427)) (node (lf 16712114419) (lf 950352988990685192) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 4764803079) (lf 1153060609606975724) (lf 116012436029500) (lf 4764803079)) (node (lf 11879686315) (lf 112161125957708) (lf 11879686315) (lf 11879686315)) (node (lf 128106595147973) (lf 102264245534766) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 900819992575541302) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750411) (lf 3326229) (lf 7010555459613533536270) (lf 25840603750411)) (node (lf 16308986035) (lf 131952334995486) (lf 16308986035) (lf 16308986035)) (node (lf 131405532684431) (lf 1135043455203901560) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930667) (lf 1080969471201902638) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 31337759285257) (lf 3547567) (lf 8560118003799113007142) (lf 31337759285257)) (node (lf 136902151184567) (lf 878304194132918326) (lf 136902151184567) (lf 136902151184567)) (node (lf 974937) (lf 7822338305145354944536) (lf 974937) (lf 974937)) (node (lf 132507192107241) (lf 7822320312737077985344) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1035920284480454790) (lf 3244399) (lf 9003074058645175894072) (lf 1035920284480454790)) (node (lf 1441187619047702576) (lf 1080987063388209219) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 1008922871206674462) (lf 1843297) (lf 1843297)) (node (lf 8121147495) (lf 116008006680590) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 9740061028098481635332) (lf 137455464202430) (lf 1099005866588143720) (lf 9740061028098481635332)) (node (lf 61026184060967) (lf 136350381768824) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769480) (lf 1008906381753581622) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642281) (lf 1135009372222488634) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731956873) (lf 3260709) (lf 17180360724) (lf 9731956873)) (node (lf 31339772698647) (lf 1135014319756378152) (lf 31339772698647) (lf 31339772698647)) (node (lf 62128917192777) (lf 9150341748868272947224) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823949) (lf 7379535399074901999670) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3959676955) (lf 3440973) (lf 1062942977796046890) (lf 3959676955)) (node (lf 33539064487979) (lf 1080966172666970147) (lf 33539064487979) (lf 33539064487979)) (node (lf 1630359) (lf 1008898681950502942) (lf 1630359) (lf 1630359)) (node (lf 141303419314353) (lf 7600977402648716738632) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 57727649128485) (lf 3342709) (lf 140753461166140) (lf 57727649128485)) (node (lf 1614019) (lf 900803498022076440) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 954857690277511208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528306077753) (lf 134154579509268) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1597573) (lf 9187586568371679461560) (lf 1098994318964588586) (lf 1597573)) (node (lf 128104984289445) (lf 83572547674136) (lf 1153052362060709992) (lf 128104984289445)) (node (lf 1630279) (lf 136349106503710) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 8855301938875533361192) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399558) (lf 3195139) (lf 1153018270757289992) (lf 7379454317793767399558)) (node (lf 11216124835161333678120) (lf 918817891967852568) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12249124497688531386436) (lf 1135012668878323776) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136905372803241) (lf 1008919577772163150) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1204243) (lf 3227955) (lf 1153018272636338212) (lf 1204243)) (node (lf 105015642742935) (lf 116561320181844) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178546321) (lf 7084369463003828371480) (lf 132505178546321) (lf 132505178546321)) (node (lf 13503521126143666995246) (lf 9150512902146787754038) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1400995) (lf 3440987) (lf 1153025970023153712) (lf 1400995)) (node (lf 1423205656265465914) (lf 918844286085726280) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101272217) (lf 864791188308672542) (lf 15101272217) (lf 15101272217)) (node (lf 68727597867123) (lf 8855446073854818779212) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 4630683653) (lf 16846315707) (lf 1044951123972915250) (lf 4630683653)) (node (lf 10994736881380318601250) (lf 102264245534755) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 57729259986953) (lf 100067102031926) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 100067101294638) (lf 16443547813) (lf 16443547813))) (node (node (lf 1679499) (lf 3211529) (lf 1153029265873731592) (lf 1679499)) (node (lf 1080969475564830864) (lf 13087637534) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 100949364644900102929465414) (lf 1080977169931173966) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 109412288176133265261412394) (lf 1008906378532012078) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2080563219) (lf 3178813) (lf 7231889380094826070054) (lf 2080563219)) (node (lf 66524816023593) (lf 102265520603182) (lf 66524816023593) (lf 66524816023593)) (node (lf 1744981) (lf 7379562404179991855128) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 8265060181606887161914) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 56628540203047) (lf 3228009) (lf 140749836877880) (lf 56628540203047)) (node (lf 12953575611) (lf 1008918479804039244) (lf 12953575611) (lf 12953575611)) (node (lf 2056403) (lf 1116998268757737502) (lf 2056403) (lf 2056403)) (node (lf 139104933028069) (lf 116007604027400) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 10134560903) (lf 140754468897004) (lf 134154579509308) (lf 10134560903)) (node (lf 15906218155) (lf 113262785069134) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035269) (lf 113259361976366) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1008906383632629814) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 3473689) (lf 1153022669206519822) (lf 43433863667727)) (node (lf 16443138213) (lf 138551552344094) (lf 16443138213) (lf 16443138213)) (node (lf 1071971074416623758) (lf 1080947480969068568) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 68726792429645) (lf 927851479636181038) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10330573028832560988168) (lf 3260741) (lf 1044926379994873894) (lf 10330573028832560988168)) (node (lf 12953526441) (lf 954870335600754742) (lf 12953526441) (lf 12953526441)) (node (lf 974919) (lf 8855392002071987912728) (lf 974919) (lf 974919)) (node (lf 141303419363561) (lf 9298059838636526469184) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 26940786663461) (lf 3441009) (lf 1044939574134423612) (lf 26940786663461)) (node (lf 12953575601) (lf 1135030264486920288) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457348688) (lf 1117015860944044062) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712130803) (lf 1098994317085540366) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 9740205152083657170948) (lf 17249050817) (lf 7674485120582419595272) (lf 9740205152083657170948)) (node (lf 34637770743847) (lf 138549405024380) (lf 34637770743847) (lf 34637770743847)) (node (lf 7181279307) (lf 864793392700719162) (lf 7181279307) (lf 7181279307)) (node (lf 108807456308923179341512744) (lf 954868685662224448) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956873) (lf 3211559) (lf 1098992666072973332) (lf 9731956873)) (node (lf 34638307581975) (lf 13087637550) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912858317001) (lf 864785696656195608) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057627309) (lf 8855274924974350483510) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10551960982613777367054) (lf 3440975) (lf 1153025969620500522) (lf 10551960982613777367054)) (node (lf 67624059232299) (lf 1116999922454822970) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510288981) (lf 100067101294622) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464107210014896) (lf 8265069196502723313736) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 31339370061833) (lf 3424633) (lf 8560226103384309628990) (lf 31339370061833)) (node (lf 46734412161093) (lf 1008889889079164952) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1135001675372658728) (lf 1876163) (lf 1876163)) (node (lf 113643491687329514818043960) (lf 950360687585460262) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))))) (node (node (node (node (node (lf 90117) (lf 136905775456441) (lf 1098994318696153126) (lf 90117)) (node (lf 101716168335525) (lf 3187075) (lf 9002947964452679057476) (lf 101716168335525)) (node (lf 97926681115941660810297348) (lf 11543904286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 6863008542915004121128) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111943) (lf 17248952513) (lf 8560027915313891016712) (lf 110512261111943)) (node (lf 61026049810447) (lf 756694357796782104) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772262603) (lf 1008908580776837178) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 918844286689706056) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114910844559503) (lf 3195179) (lf 6272640672762163413028) (lf 114910844559503)) (node (lf 93696104730989123407757334) (lf 102266125443130) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595529) (lf 1008900884732313624) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368016167116) (lf 9150449851752004452406) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1581201) (lf 3375445) (lf 828759092486406192) (lf 1581201)) (node (lf 105015911276715) (lf 900827140743299136) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967257) (lf 116559775957022) (lf 8120967257) (lf 8120967257)) (node (lf 1990771) (lf 9298113886230101524552) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1204363) (lf 8389615723) (lf 950363986791481392) (lf 1204363)) (node (lf 128105521225897) (lf 9664225310) (lf 128105521225897) (lf 128105521225897)) (node (lf 98531217785703672605851654) (lf 837761899331797032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 8265042157312772997160) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885902347) (lf 3285391) (lf 8707691939896383438856) (lf 2885902347)) (node (lf 132503030833321) (lf 927848735823216664) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027432139) (lf 1080973871396290632) (lf 14027432139) (lf 14027432139)) (node (lf 8855486620552901755048) (lf 1117009267364134996) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46730922074131) (lf 3424567) (lf 1153022670682914852) (lf 46730922074131)) (node (lf 9076626847213796245654) (lf 131952939393136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609906933904) (lf 8855256894083166552088) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194343) (lf 7379562422871689527354) (lf 16175194343) (lf 16175194343))) (node (node (lf 10773348921001831055364) (lf 3473761) (lf 1153051258790969392) (lf 10773348921001831055364)) (node (lf 35738356244535) (lf 1008916280780783688) (lf 35738356244535) (lf 35738356244535)) (node (lf 761939) (lf 864793387331960862) (lf 761939) (lf 761939)) (node (lf 66528306045013) (lf 9298167936022699835476) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 1351813) (lf 14020088513050675347548) (lf 950373882933149752) (lf 1351813)) (node (lf 129205167038635) (lf 105564056191040) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874249) (lf 113261241565262) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 116559775957038) (lf 7986815079) (lf 7986815079))) (node (node (lf 1679505) (lf 3244303) (lf 1153035862943596552) (lf 1679505)) (node (lf 11289920813158002606098) (lf 107215269134366) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405666967755) (lf 1117009265485086804) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846282987) (lf 954865381221548078) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282175639) (lf 3350935) (lf 8560081975002093977638) (lf 12282175639)) (node (lf 11511308765289750265880) (lf 112163272884270) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 102762974726248130400632852) (lf 9298023787849274884120) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129454063665) (lf 8855392020763685584954) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88859811120685952352403462) (lf 3178861) (lf 8707746009480191049784) (lf 88859811120685952352403462)) (node (lf 35738356260921) (lf 1117005970372755534) (lf 35738356260921) (lf 35738356260921)) (node (lf 8389402717) (lf 1080973869248479262) (lf 8389402717) (lf 8389402717)) (node (lf 139104664461525) (lf 1062965519663857672) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13355835527) (lf 16846348479) (lf 950373883738456132) (lf 13355835527)) (node (lf 1062946280693907620) (lf 123156242235488) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311039013001) (lf 138548129792046) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642343) (lf 900822191598796858) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113809185431687) (lf 3440927) (lf 936839987327189012) (lf 113809185431687)) (node (lf 16376021156) (lf 819747494782369827) (lf 16376021156) (lf 16376021156)) (node (lf 62127843434573) (lf 7084306412609045069848) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429788193594314358860) (lf 954875276826345518) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 12416393353) (lf 3375433) (lf 7010555475006696325162) (lf 12416393353)) (node (lf 16711622809) (lf 900822190994817082) (lf 16711622809) (lf 16711622809)) (node (lf 1777863) (lf 9298167903037351002136) (lf 1777863) (lf 1777863)) (node (lf 132507191877809) (lf 8265069192104676802624) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 26940786663433) (lf 3359091) (lf 140750642249788) (lf 26940786663433)) (node (lf 17248559289) (lf 83572547633176) (lf 17248559289) (lf 17248559289)) (node (lf 140752589619408) (lf 94569274654760) (lf 140752589619408) (lf 140752589619408)) (node (lf 16577880247) (lf 116010422517780) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 548871) (lf 136905641107641) (lf 116009885728810) (lf 548871)) (node (lf 97318121824393) (lf 3416479) (lf 1153051260133146692) (lf 97318121824393)) (node (lf 125908377247941) (lf 105562780467230) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 7084387486198430908456) (lf 1990851) (lf 1990851))) (node (node (lf 110511187435657) (lf 141304224686305) (lf 7674593206973476683784) (lf 110511187435657)) (node (lf 61027123585039) (lf 107213927677976) (lf 61027123585039) (lf 61027123585039)) (node (lf 1679437) (lf 900825488254632000) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 1117002670294368328) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1450129) (lf 3178801) (lf 8560036937906308562980) (lf 1450129)) (node (lf 105015777091735) (lf 105564660326464) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178595473) (lf 837753097467314200) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298226494919463764140) (lf 8265042165009354391606) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 123158188458128) (lf 3490133) (lf 8781478938181588418608) (lf 123158188458128)) (node (lf 104466155454634) (lf 954870336271843392) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120901657) (lf 138550008840222) (lf 8120901657) (lf 8120901657)) (node (lf 16577896691) (lf 9298239987019668127816) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597587) (lf 2072827) (lf 1062965522348212272) (lf 1597587)) (node (lf 8560118009301034123428) (lf 11544060048) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503843527) (lf 927833891879370792) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 8855355982071061905448) (lf 16443580645) (lf 16443580645))) (node (node (lf 1663115) (lf 3350935) (lf 7674701293364533772296) (lf 1663115)) (node (lf 132504104607913) (lf 1008895936929988632) (lf 132504104607913) (lf 132504104607913)) (node (lf 130306155323589) (lf 954875280852942924) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 1135030262943416416) (lf 1925227) (lf 1925227))) (node (node (lf 10182981044251920580612) (lf 3227961) (lf 1153025969217847332) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 136350985904248) (lf 35737953558569) (lf 35737953558569)) (node (lf 680003) (lf 7379535382582227583000) (lf 680003) (lf 680003)) (node (lf 16040911055) (lf 7527172404258653405242) (lf 16040911055) (lf 16040911055))) (node (node (lf 11342749829) (lf 3162467) (lf 140749434224690) (lf 11342749829)) (node (lf 35738356211743) (lf 1117002666804314147) (lf 35738356211743) (lf 35738356211743)) (node (lf 680011) (lf 1008908577555300382) (lf 680011) (lf 680011)) (node (lf 13724936101522781798484) (lf 9298276029010826690656) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1006706695) (lf 14020088509751603462204) (lf 140749837066296) (lf 1006706695)) (node (lf 8633913990596238000266) (lf 109960827043907) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877768) (lf 136350985748600) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986798631) (lf 138550008840238) (lf 7986798631) (lf 7986798631))) (node (node (lf 1679533) (lf 3227925) (lf 7010510423617259749390) (lf 1679533)) (node (lf 12282388627) (lf 116561319460894) (lf 12282388627) (lf 12282388627)) (node (lf 131405666967695) (lf 1135030261064368224) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 1135009369000722478) (lf 15772246187) (lf 15772246187))) (node (node (lf 1253401) (lf 3473729) (lf 8560090982201348735014) (lf 1253401)) (node (lf 12416639129) (lf 136352529055790) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070630109380) (lf 8265042148516679974936) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13577312605488510795824) (lf 9298239979323086733370) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 127005875298439) (lf 3309933) (lf 1153035866164822072) (lf 127005875298439)) (node (lf 11806208975238779568176) (lf 1117009268907638868) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 794719) (lf 1008918473160097822) (lf 794719) (lf 794719)) (node (lf 9298276040563618513108) (lf 950352989393338382) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1122313) (lf 140754267586750) (lf 1098994321514725456) (lf 1122313)) (node (lf 61026184060971) (lf 131952335257712) (lf 61026184060971) (lf 61026184060971)) (node (lf 7969930299079227113608) (lf 918834389206007862) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129454227497) (lf 1008908582655885370) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 113259362508938) (lf 3178789) (lf 936849882931986452) (lf 113259362508938)) (node (lf 31339772796967) (lf 878304193193394216) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395977) (lf 7822176175558769311768) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 1135030259721961518) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 972878684850667656) (lf 3162443) (lf 8781478934883053535274) (lf 972878684850667656)) (node (lf 1531963) (lf 927848738104918074) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 900812289282998302) (lf 2023635) (lf 2023635)) (node (lf 141303419347153) (lf 9150593972437638709312) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 57727112241161) (lf 3228021) (lf 140753058463804) (lf 57727112241161)) (node (lf 565315) (lf 819738704729260056) (lf 565315) (lf 565315)) (node (lf 942183) (lf 900814494748966952) (lf 942183) (lf 942183)) (node (lf 2039929) (lf 116012436029460) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1138821) (lf 9445854497302812360920) (lf 1044951123436044330) (lf 1138821)) (node (lf 128104447402121) (lf 3383707) (lf 1153049061915164752) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 116557896908830) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 8855274917277769089064) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 9482761497348356702400) (lf 7674611221371986198536) (lf 7379382255801213173892)) (node (lf 62126769446959) (lf 837759151089598488) (lf 62126769446959) (lf 62126769446959)) (node (lf 59929625468997) (lf 1008911879311720512) (lf 59929625468997) (lf 59929625468997)) (node (lf 136904835899593) (lf 1080976072298594380) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940553) (lf 3326257) (lf 6789194542823244169252) (lf 14026940553)) (node (lf 105015642841255) (lf 109964250415176) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556881) (lf 1008889885857529880) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856897071) (lf 8265060179407863906358) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 417827) (lf 3490135) (lf 936845484885508144) (lf 417827)) (node (lf 1126004372998078634) (lf 1080971125838446656) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564368537) (lf 109955994992670) (lf 14564368537) (lf 14564368537)) (node (lf 16846315699) (lf 8855392030659290234956) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2483101701) (lf 2056435) (lf 116010422599730) (lf 2483101701)) (node (lf 8560118009301034107016) (lf 100066498052150) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259987013) (lf 1116985076229275688) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 8855446054063609479208) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187979) (lf 3547567) (lf 8707745983091911983112) (lf 1187979)) (node (lf 1080969475564863656) (lf 1135014318682636312) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1062963875027697860) (lf 1135019265948090444) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315742763) (lf 837769590141796398) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080579607) (lf 3391803) (lf 1153055656032239652) (lf 2080579607)) (node (lf 66524279136297) (lf 138551552737404) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728707) (lf 8264979098121896673304) (lf 1728707) (lf 1728707)) (node (lf 62129856946257) (lf 9150485882748046737466) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8412490009117514285188) (lf 3342691) (lf 1153049059901898802) (lf 8412490009117514285188)) (node (lf 34638576082975) (lf 927853686511222860) (lf 34638576082975) (lf 34638576082975)) (node (lf 1007643) (lf 954868679756480542) (lf 1007643) (lf 1007643)) (node (lf 139104664576213) (lf 950356287525617672) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2617368583) (lf 140754468946164) (lf 127557509644348) (lf 2617368583)) (node (lf 130304007577771) (lf 112159850332227) (lf 130304007577771) (lf 130304007577771)) (node (lf 110514274869385) (lf 105562780467246) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 918834391085056054) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794827) (lf 3375385) (lf 1153018271159943182) (lf 43432789794827)) (node (lf 8929061901273685835922) (lf 131954482479134) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071971074416656582) (lf 94568200781848) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 68726792478797) (lf 1116998268757737518) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10330428896601853558792) (lf 3178821) (lf 8781478932684030279718) (lf 10330428896601853558792)) (node (lf 101717107875993) (lf 900827140072210486) (lf 101717107875993) (lf 101717107875993)) (node (lf 729111) (lf 8265060162915189489688) (lf 729111) (lf 729111)) (node (lf 141303419363565) (lf 8265042170506912530496) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 8486322021408760414342) (lf 3285391) (lf 1153051259327840312) (lf 8486322021408760414342)) (node (lf 1441187619047669808) (lf 1080987068958376032) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 1080980466318344222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8121147447) (lf 950367283044712462) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 9740205152082650513412) (lf 17249050873) (lf 140753058463827) (lf 9740205152082650513412)) (node (lf 34637904994319) (lf 136349106503747) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443753096) (lf 1080963975791640630) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 900825490133680192) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187983) (lf 3309861) (lf 1044949469739221012) (lf 1187983)) (node (lf 65424767508519) (lf 11543101475) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396644407632502292552) (lf 94568200912920) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507057823917) (lf 7527109351664846848054) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10551960965571011592206) (lf 3457357) (lf 140748897353770) (lf 10551960965571011592206)) (node (lf 33539064487963) (lf 1080966176089964602) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023575) (lf 1080956277062172702) (lf 2023575) (lf 2023575)) (node (lf 132506789224625) (lf 7822338331533634011208) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 31338833158153) (lf 3252619) (lf 140753863868476) (lf 31338833158153)) (node (lf 1630403) (lf 918817896531591192) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1008900885806055464) (lf 1892581) (lf 1892581)) (node (lf 13872496543863466164312) (lf 950352990869733412) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1138823) (lf 9445854497302006923448) (lf 140751649718314) (lf 1138823)) (node (lf 101716168319113) (lf 89620399390744) (lf 1153055660595642472) (lf 101716168319113)) (node (lf 5302198343) (lf 138548129792030) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 9150449844055423057960) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399556) (lf 3219847) (lf 7674647250169005228040) (lf 7379454317793767399556)) (node (lf 1369155862660497448) (lf 918823944382414872) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 12249124504285802504266) (lf 918844284810657864) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132506789159081) (lf 1080977171810222158) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1543675923) (lf 3277107) (lf 801730897652367396) (lf 1543675923)) (node (lf 135802505322663) (lf 123156845821987) (lf 135802505322663) (lf 135802505322663)) (node (lf 8855446076609906966728) (lf 7379517368183718068248) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 110620845065368920025317422) (lf 8855446061760190873654) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1466531) (lf 3318163) (lf 7674728336952530599984) (lf 1466531)) (node (lf 1423205656265465914) (lf 918844288233209928) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16711885001) (lf 900819985864507422) (lf 16711885001) (lf 16711885001)) (node (lf 66528306159701) (lf 9150593979034708475980) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 4630814725) (lf 16846250171) (lf 1062965522482430002) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 102265521307706) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57729796874309) (lf 102266125287482) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 102266124582958) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758734475) (lf 3227913) (lf 8560226073697495678984) (lf 13758734475)) (node (lf 8855301943827363070096) (lf 13086605342) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 100948774286038799349235726) (lf 1117005966950203470) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 1135007169977434158) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563207) (lf 3195197) (lf 8560054953404329705510) (lf 2080563207)) (node (lf 66524816023577) (lf 107214866432046) (lf 66524816023577) (lf 66524816023577)) (node (lf 64327672045589) (lf 7527136356769936703512) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129856716849) (lf 8855355991966666555450) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88858040197222780681601030) (lf 3260777) (lf 8707718987882426777656) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 1080976073842098252) (lf 12953575607) (lf 12953575607)) (node (lf 2056395) (lf 1135012667535654942) (lf 2056395) (lf 2056395)) (node (lf 139104933028053) (lf 950367282642059272) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 11208302727) (lf 17249034479) (lf 17180549180) (lf 11208302727)) (node (lf 11879686309) (lf 116557896908835) (lf 11879686309) (lf 11879686309)) (node (lf 114912455598217) (lf 116557896908846) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 1080963977670688822) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961448981879698046982) (lf 3490073) (lf 140747018305550) (lf 9961448981879698046982)) (node (lf 16443187365) (lf 94569275613224) (lf 16443187365) (lf 16443187365)) (node (lf 1071970524325265550) (lf 774711505085333528) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 110016824881924623630630988) (lf 954873077803057198) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10330573028832560971784) (lf 3293509) (lf 140748628918310) (lf 10330573028832560971784)) (node (lf 12953526425) (lf 1116999922186387510) (lf 12953526425) (lf 12953526425)) (node (lf 581655) (lf 9150539907251877609496) (lf 581655) (lf 581655)) (node (lf 132507192074449) (lf 7822338327135587500096) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 31338833174565) (lf 3457393) (lf 1062953972912341052) (lf 31338833174565)) (node (lf 141300197744817) (lf 1117024662070427760) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457315920) (lf 1135030259721961502) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2040055) (lf 140747018493966) (lf 2040055) (lf 2040055)))) (node (node (node (lf 92918464454791) (lf 17249018097) (lf 936823494652624904) (lf 92918464454791)) (node (lf 25841409253391) (lf 138548129792067) (lf 25841409253391) (lf 25841409253391)) (node (lf 5167996939) (lf 900822189719748666) (lf 5167996939) (lf 5167996939)) (node (lf 108807751456828358694338600) (lf 1008911881190768704) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 97316511015049) (lf 3227943) (lf 140751447654420) (lf 97316511015049)) (node (lf 93694038668630720082395158) (lf 100067101294627) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085573325) (lf 900814493675225112) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127590605) (lf 9150422830154240180278) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86441664369572064459407374) (lf 3457359) (lf 1153049059365027882) (lf 86441664369572064459407374)) (node (lf 34638576115755) (lf 1135009369000722467) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 102266124582942) (lf 5973385289) (lf 5973385289)) (node (lf 8892402629997261095088) (lf 8855365006862502707272) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 57728186064937) (lf 3449251) (lf 9003074061943710777406) (lf 57728186064937)) (node (lf 42336097181701) (lf 1080947483117223960) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876131) (lf 837761893560336424) (lf 1876131) (lf 1876131)) (node (lf 13872496543862660726840) (lf 116009617293350) (lf 13872496543862660726840) (lf 13872496543862660726840)))))) (node (node (node (node (node (lf 155653) (lf 141303956283625) (lf 950356289807319082) (lf 155653)) (node (lf 92919941079177) (lf 3219847) (lf 1153035866970128452) (lf 92919941079177)) (node (lf 97926681115943859833552900) (lf 9664053278) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 7084369471799921393704) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325701) (lf 17248821441) (lf 1153011673687425032) (lf 92919001325701)) (node (lf 34637770711055) (lf 756688304778575896) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772278987) (lf 1080966174814896186) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404841) (lf 954873083708735560) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1187977) (lf 3244331) (lf 6494001601647080685604) (lf 1187977)) (node (lf 105015777091763) (lf 102266124656698) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858284177) (lf 1080958478770372632) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007368016167084) (lf 9298023804341949300790) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1843345) (lf 3391829) (lf 7231952435987167510576) (lf 1843345)) (node (lf 138001528610995) (lf 918841539252813888) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288921) (lf 123156845821982) (lf 6510288921) (lf 6510288921)) (node (lf 7852679219) (lf 9150593976835685220424) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1335435) (lf 8389615675) (lf 950367285326413872) (lf 1335435)) (node (lf 128104984289417) (lf 13087408158) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893181639) (lf 864783497096069160) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 9298059825442386935848) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3293443) (lf 1153022668803866632) (lf 5033517067)) (node (lf 132504104607917) (lf 954846689523687448) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886871749) (lf 1117002668415320136) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150634525732254580904) (lf 1135023665873649748) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46730922074117) (lf 3506487) (lf 882795691481989156) (lf 46730922074117)) (node (lf 9076653869361651826838) (lf 131952938975299) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855446076609772716176) (lf 9150404799263056248856) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192058063) (lf 8855301948771138011194) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1315106069256880132) (lf 3490145) (lf 1153055656837546032) (lf 1315106069256880132)) (node (lf 35738356244527) (lf 1080973869248479267) (lf 35738356244527) (lf 35738356244527)) (node (lf 761931) (lf 900822184887795742) (lf 761931) (lf 761931)) (node (lf 68727329300565) (lf 9298276022413756923988) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1613957) (lf 14020088513050675347516) (lf 1044951124375568440) (lf 1613957)) (node (lf 837764100167843978) (lf 105562780491840) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135754527527676485877828) (lf 116559776448596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 123156845821998) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758734481) (lf 3293455) (lf 1153051256106614792) (lf 13758734481)) (node (lf 11289920815357025861650) (lf 109964249595934) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858300559) (lf 1135023663994601556) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 1008908577555300398) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282159251) (lf 3375425) (lf 8707655927592038826022) (lf 12282159251)) (node (lf 11511308769138242289688) (lf 116561319460910) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1098997070630109380) (lf 7527172385566955733016) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13577312605488510992464) (lf 8855446063959214129210) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 100616656707719) (lf 3195245) (lf 1153029269094957112) (lf 100616656707719)) (node (lf 35738356260913) (lf 1135020368882270286) (lf 35738356260913) (lf 35738356260913)) (node (lf 6241820749) (lf 1117002666804314142) (lf 6241820749) (lf 6241820749)) (node (lf 16980549861) (lf 1098994316682887176) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11208417415) (lf 16846282943) (lf 1062965523690389572) (lf 11208417415)) (node (lf 26941189349415) (lf 123154966773827) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035209) (lf 837769595913191478) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454243913) (lf 918836590108311610) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 79174434898054) (lf 3473695) (lf 936845484885409812) (lf 79174434898054)) (node (lf 16376070308) (lf 819747502097350696) (lf 16376070308) (lf 16376070308)) (node (lf 53331750412361) (lf 7379454317788934766616) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091627) (lf 1008918473160097838) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14563877001) (lf 3424585) (lf 1153018273038991402) (lf 14563877001)) (node (lf 136902151184553) (lf 900827140340645946) (lf 136902151184553) (lf 136902151184553)) (node (lf 2023641) (lf 9298239960631389061144) (lf 2023641) (lf 2023641)) (node (lf 141303419347177) (lf 8855392024062220468288) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 57727649128487) (lf 3424627) (lf 140751447654460) (lf 57727649128487)) (node (lf 17248559281) (lf 756688309945958424) (lf 17248559281) (lf 17248559281)) (node (lf 843877) (lf 819749701456150568) (lf 843877) (lf 843877)) (node (lf 2023655) (lf 116010825220116) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 155659) (lf 141303956185305) (lf 950363986388828202) (lf 155659)) (node (lf 128104984289447) (lf 3441021) (lf 1153055658179723332) (lf 128104984289447)) (node (lf 117111747289221) (lf 109960827043870) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 7527109343968265453608) (lf 1990819) (lf 1990819))) (node (node (lf 110512261177481) (lf 141304224686273) (lf 8560036922513145774088) (lf 110512261177481)) (node (lf 1450033) (lf 107212584632344) (lf 1450033) (lf 1450033)) (node (lf 44535388921925) (lf 918839886764146752) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803301) (lf 1135017068803883080) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1712273) (lf 3211569) (lf 1153012775078117412) (lf 1712273)) (node (lf 135802505339063) (lf 105564659540032) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 900803493190025240) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007367613317292) (lf 9150485880549023481910) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 303139) (lf 3539285) (lf 9002839867066505691184) (lf 303139)) (node (lf 137451705688242) (lf 1008911880586788928) (lf 137451705688242) (lf 137451705688242)) (node (lf 15101272277) (lf 100059182383134) (lf 15101272277) (lf 15101272277)) (node (lf 16846332147) (lf 9298276015816687157320) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 7158066364012550996100) (lf 16980599027) (lf 1098994319367241776) (lf 7158066364012550996100)) (node (lf 8560081976655523119240) (lf 13087637648) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893165191) (lf 954855489643642920) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 8855364989270316662824) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3416479) (lf 8707718961494147710984) (lf 11476787339)) (node (lf 132503030800529) (lf 1008913529116033048) (lf 132503030800529) (lf 132503030800529)) (node (lf 14027432133) (lf 1008918476381487180) (lf 14027432133) (lf 14027432133)) (node (lf 7449976939) (lf 1117024660526923888) (lf 7449976939) (lf 7449976939))) (node (node (lf 1243039678052057092) (lf 3277113) (lf 1153049058962374692) (lf 1243039678052057092)) (node (lf 35737953558553) (lf 136350985551939) (lf 35737953558553) (lf 35737953558553)) (node (lf 942163) (lf 7527109335172172431384) (lf 942163) (lf 942163)) (node (lf 1080995317913796814) (lf 7600959380553625829434) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 15369314469) (lf 3228003) (lf 8560145031993947045938) (lf 15369314469)) (node (lf 35738356146207) (lf 1117002666804314179) (lf 35738356146207) (lf 35738356146207)) (node (lf 679963) (lf 1116994970222805022) (lf 679963) (lf 679963)) (node (lf 13724936103172250566740) (lf 116009886015530) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 1543577607) (lf 139105067245805) (lf 140751649833016) (lf 1543577607)) (node (lf 1053944578863022218) (lf 109964250185800) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485861384) (lf 138550009004156) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6912794663) (lf 837769597792239670) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891648376964) (lf 3277077) (lf 1153012773601722382) (lf 918828891648376964)) (node (lf 16308953267) (lf 123156241842206) (lf 16308953267) (lf 16308953267)) (node (lf 113813078204559) (lf 1117024658647875696) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224444023324234301610) (lf 900825483422728238) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13745439023113) (lf 3506497) (lf 828753594928267302) (lf 13745439023113)) (node (lf 16711622839) (lf 138551552344110) (lf 16711622839) (lf 16711622839)) (node (lf 134154714497220) (lf 9150485864056349065240) (lf 134154714497220) (lf 134154714497220)) (node (lf 13577312605488242360368) (lf 7527172407557188288576) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 819747502366670982) (lf 3342701) (lf 8707908139066776682552) (lf 819747502366670982)) (node (lf 11806208975238779568176) (lf 1135023667417153620) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778319) (lf 1080976068271767582) (lf 778319) (lf 778319)) (node (lf 2023543) (lf 950356287928270862) (lf 2023543) (lf 2023543)))) (node (node (node (lf 40133852209157) (lf 140754267521214) (lf 140751650029648) (lf 40133852209157)) (node (lf 34637904994343) (lf 131951059927107) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560226109437932765320) (lf 927841588460765238) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500738633) (lf 1080966176693944378) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113259362508934) (lf 3195173) (lf 107756703416340) (lf 113259362508934)) (node (lf 65424767508531) (lf 1080971124227833896) (lf 65424767508531) (lf 65424767508531)) (node (lf 62127843418185) (lf 8264898033328603856920) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307900154029) (lf 1135039055815114798) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080595987) (lf 3375437) (lf 1153022671085568042) (lf 2080595987)) (node (lf 34638710399027) (lf 954870335869190202) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 918826688060915742) (lf 1728663) (lf 1728663)) (node (lf 141303419347121) (lf 9298167925027583557696) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 31339370061861) (lf 3277173) (lf 1099008059235991612) (lf 31339370061861)) (node (lf 581699) (lf 837753103238774808) (lf 581699) (lf 581699)) (node (lf 843843) (lf 918828893258481704) (lf 843843) (lf 843843)) (node (lf 66528440393833) (lf 127557509644308) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 1204357) (lf 9445854497302812360888) (lf 1062965521945559082) (lf 1204357)) (node (lf 101716705222821) (lf 10939924547) (lf 1153051260938453072) (lf 101716705222821)) (node (lf 8412670170696942895236) (lf 123154966773790) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 7379562412976084877352) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454313395251101828) (lf 3162371) (lf 7674638242969750470664) (lf 7379454313395251101828)) (node (lf 62126769446953) (lf 878304192119652376) (lf 62126769446953) (lf 62126769446953)) (node (lf 100344827939109294114947140) (lf 1080969473349779520) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899561) (lf 1117004869317623884) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114910844559497) (lf 3162419) (lf 7010555471708161441828) (lf 114910844559497)) (node (lf 100617327796375) (lf 112163273670732) (lf 100617327796375) (lf 100617327796375)) (node (lf 132506252353737) (lf 1080947480969199640) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856700463) (lf 8855355989767643299894) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1351843) (lf 3359067) (lf 140749300006960) (lf 1351843)) (node (lf 68723839311931) (lf 1116999922857476160) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272265) (lf 123151745138718) (lf 15101272265) (lf 15101272265)) (node (lf 9224480056519836713138) (lf 9150539935839179931724) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630585349) (lf 2056427) (lf 950367285460631602) (lf 4630585349)) (node (lf 1400875) (lf 100065222352950) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1134999474738790440) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 9298167911833444024360) (lf 15906676901) (lf 15906676901))) (node (node (lf 11611021451) (lf 3383707) (lf 8781532959386884407304) (lf 11611021451)) (node (lf 1080961228892078224) (lf 107213658325022) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1695823) (lf 954876380364570702) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 864791188308672558) (lf 7449960491) (lf 7449960491))) (node (node (lf 1677910023) (lf 3506491) (lf 765703200144965670) (lf 1677910023)) (node (lf 66524279136281) (lf 100066497314862) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990867) (lf 8855274908481676066840) (lf 1990867) (lf 1990867)) (node (lf 62129856946225) (lf 9298059835337991585850) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1368103) (lf 3178857) (lf 1153051258925187122) (lf 1368103)) (node (lf 34638307647519) (lf 954875282128011340) (lf 34638307647519) (lf 34638307647519)) (node (lf 104576584825608356753915930) (lf 1008911876090232862) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549875) (lf 950357387037261832) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 4765048839) (lf 140754468946156) (lf 129756532932668) (lf 4765048839)) (node (lf 11611234469) (lf 112163273441356) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614601) (lf 109960827043886) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 927841590339813430) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603750407) (lf 3408153) (lf 7010564466812788293646) (lf 25840603750407)) (node (lf 12416606373) (lf 136352529055774) (lf 12416606373) (lf 12416606373)) (node (lf 936862535504150670) (lf 900803493189894168) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727060930661) (lf 1135012667535654958) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10330573011789929414664) (lf 3195205) (lf 1153022670817132582) (lf 10330573011789929414664)) (node (lf 136901614297257) (lf 918834390481076278) (lf 136901614297257) (lf 136901614297257)) (node (lf 974931) (lf 8855355973274968883224) (lf 974931) (lf 974931)) (node (lf 132507192107217) (lf 8855337980866691924032) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1035927981061849222) (lf 3342703) (lf 1153052358839484472) (lf 1035927981061849222)) (node (lf 106115691389105) (lf 1117015863829921888) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 1135023662652096542) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 7986896951) (lf 1044951121556996110) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 79791760605869319544422404) (lf 17249050865) (lf 1099008065611399276) (lf 79791760605869319544422404)) (node (lf 61027123601455) (lf 136352529252472) (lf 61027123601455) (lf 61027123601455)) (node (lf 1663051) (lf 1116992772810670134) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 918839888643194944) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11879456911) (lf 3326245) (lf 1062963868517138452) (lf 11879456911)) (node (lf 34638307680295) (lf 11544059950) (lf 34638307680295) (lf 34638307680295)) (node (lf 12396716473473078771784) (lf 819749700382408728) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104396091597) (lf 7822257256844736544822) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10551960982613777399830) (lf 3490125) (lf 8560145027595900534826) (lf 10551960982613777399830)) (node (lf 67624059232307) (lf 1080966172667043898) (lf 67624059232307) (lf 67624059232307)) (node (lf 1108004269683425430) (lf 1116985074618007582) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 141303419117745) (lf 8855355999663247949896) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 57728185999397) (lf 3375481) (lf 8560172060188781084734) (lf 57728185999397)) (node (lf 1663171) (lf 927825095786348568) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1080958479844114472) (lf 1925349) (lf 1925349)) (node (lf 13872496543863466164280) (lf 950352991003951142) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 1204359) (lf 9445854496202495295672) (lf 950357389721616432) (lf 1204359)) (node (lf 128105521160357) (lf 83572547936280) (lf 1153055660864077932) (lf 128105521160357)) (node (lf 6912811079) (lf 94569275457576) (lf 6912811079) (lf 6912811079)) (node (lf 7852630117) (lf 9298023796645367906344) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3227907) (lf 8560090965708674318344) (lf 1138699)) (node (lf 1369155863667154984) (lf 918817891968114712) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 12249124504285601153092) (lf 927851484065415240) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136904835670185) (lf 1117005968829251662) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1812111379) (lf 3309875) (lf 7010564478907416199204) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 123156846370912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8265082710607389065360) (lf 7527091320773662916632) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13503516619794991923246) (lf 9150593966940080570422) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1351717) (lf 3375457) (lf 1153035865627951152) (lf 1351717)) (node (lf 173731159187514) (lf 927851485340483656) (lf 173731159187514) (lf 173731159187514)) (node (lf 14564270233) (lf 954863182198259742) (lf 14564270233) (lf 14564270233)) (node (lf 68727329415253) (lf 9298167931624653324364) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1122437) (lf 2072701) (lf 1098994319501459506) (lf 1122437)) (node (lf 10994736881380117200906) (lf 102264245608506) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535120437257) (lf 105564660170816) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 105564659515438) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1187973) (lf 3293449) (lf 8707800026287440527368) (lf 1187973)) (node (lf 1466419) (lf 100066497314846) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1135020365459718222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 864793387331960878) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691241495) (lf 3244349) (lf 1153014974235623462) (lf 3691241495)) (node (lf 66524279021593) (lf 107215269134382) (lf 66524279021593) (lf 66524279021593)) (node (lf 64327135043605) (lf 7822284261949826400280) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 7822347331036307374138) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88859811120685952419553314) (lf 3309929) (lf 1153025970560024632) (lf 88859811120685952419553314)) (node (lf 12819325111) (lf 1117004870861127756) (lf 12819325111) (lf 12819325111)) (node (lf 16778936522) (lf 918844280247222302) (lf 16778936522) (lf 16778936522)) (node (lf 16980582645) (lf 936823494854443016) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 13355786375) (lf 17249034431) (lf 17181597756) (lf 13355786375)) (node (lf 130304007577765) (lf 116559172468820) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906181) (lf 123154966773806) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 1116992774689718326) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961593105863866925062) (lf 3522841) (lf 1153025967741452302) (lf 9961593105863866925062)) (node (lf 12349489316) (lf 107213927809064) (lf 12349489316) (lf 12349489316)) (node (lf 1712209) (lf 756688303369289752) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314408036) (lf 1080973869248479278) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10268893321) (lf 3342661) (lf 8560172046994641551398) (lf 10268893321)) (node (lf 16711688377) (lf 1135007169977434147) (lf 16711688377) (lf 16711688377)) (node (lf 974871) (lf 9298113859841822457880) (lf 974871) (lf 974871)) (node (lf 132507192074417) (lf 8265060184905422045248) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 22542605918217) (lf 3482023) (lf 140750239547452) (lf 22542605918217)) (node (lf 17248559295) (lf 1135039058432458864) (lf 17248559295) (lf 17248559295)) (node (lf 15101272273) (lf 1117024657037197342) (lf 15101272273) (lf 15101272273)) (node (lf 16712130791) (lf 140751649488910) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 110510650499207) (lf 17249018081) (lf 6125057697579801018376) (lf 110510650499207)) (node (lf 61026049810471) (lf 138551552508028) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302214667) (lf 918836588229263418) (lf 5302214667) (lf 5302214667)) (node (lf 108807751488355205487591464) (lf 1080969475228827712) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 114908697059465) (lf 3309863) (lf 140753058463764) (lf 114908697059465)) (node (lf 93696104730989123407855654) (lf 100067102187574) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178595533) (lf 918828892184739864) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127590573) (lf 7379562420672666271798) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253521) (lf 3490127) (lf 9003074050948594499626) (lf 1253521)) (node (lf 94905178124558541550665754) (lf 1135009369000796218) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 105564659515422) (lf 8120901717) (lf 8120901717)) (node (lf 9445818464107209818288) (lf 9150512912042392404040) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 57727649128457) (lf 3473785) (lf 1153051259730493502) (lf 57727649128457)) (node (lf 55531042086981) (lf 1116976280136253464) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 918826688060964904) (lf 1925351) (lf 1925351)) (node (lf 13872496542763149099064) (lf 950367284655325222) (lf 13872496542763149099064) (lf 13872496542763149099064)))))) (node (node (node (node (node (lf 90119) (lf 141303956283577) (lf 950357389318963242) (lf 90119)) (node (lf 128104447402149) (lf 3375485) (lf 9003056050843736145988) (lf 128104447402149)) (node (lf 117111747322053) (lf 100065222246430) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 8264961092519480180776) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 141304224751857) (lf 6494001586253917896712) (lf 110511187370117)) (node (lf 61027123585063) (lf 878294296514854936) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893197963) (lf 1116994971833925690) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 1008916279237279816) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879456905) (lf 3309867) (lf 6567788577942053109796) (lf 11879456905)) (node (lf 101717107957927) (lf 107214867365946) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353743) (lf 1116987275789402136) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855504637150434525356) (lf 7527172402059630149686) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1843393) (lf 3424597) (lf 8560118009296671146032) (lf 1843393)) (node (lf 138001528610987) (lf 927848738507571264) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 131952938975262) (lf 8120901705) (lf 8120901705)) (node (lf 7986896947) (lf 9298167929425630068808) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1597579) (lf 8255332411) (lf 936845485086998576) (lf 1597579)) (node (lf 128105521160329) (lf 92368640958504) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503794375) (lf 900812294115098664) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 7822338313941447966760) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171595) (lf 3318163) (lf 936823494652952584) (lf 1171595)) (node (lf 132503030833297) (lf 954846689523949592) (lf 132503030833297) (lf 132503030833297)) (node (lf 13758980293) (lf 1135017066924834888) (lf 13758980293) (lf 13758980293)) (node (lf 9150666052579047833768) (lf 1080987067414872160) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1243006692703223812) (lf 3178809) (lf 140748494700580) (lf 1243006692703223812)) (node (lf 9076653868811560468630) (lf 131954482970736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728595) (lf 9297978751853001097240) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 9150449853951027707962) (lf 16175194319) (lf 16175194319))) (node (node (lf 11611218085) (lf 3514795) (lf 1044932977064640562) (lf 11611218085)) (node (lf 35738356244511) (lf 1080973869248479299) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 918836583665713182) (lf 1007709) (lf 1007709)) (node (lf 13724936103172250681444) (lf 9150666047623862812768) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 13221798021) (lf 14020088513050675216444) (lf 1062965522885083192) (lf 13221798021)) (node (lf 1053944578930204834) (lf 107215269789760) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135164195684672269221896) (lf 123156846215264) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 131952938975278) (lf 7047274535) (lf 7047274535))) (node (node (lf 1417349) (lf 3178773) (lf 1153055654153191432) (lf 1417349)) (node (lf 92487031319406406267060242) (lf 112163272884254) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 131405666967751) (lf 1080987065535823968) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943787) (lf 1080966172666970158) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159239) (lf 3408193) (lf 1153018272770555942) (lf 12282159239)) (node (lf 12953526455) (lf 123158389325870) (lf 12953526455) (lf 12953526455)) (node (lf 118761551708356) (lf 7600959361861928157208) (lf 118761551708356) (lf 118761551708356)) (node (lf 13577312605488510992432) (lf 9150593969139103825978) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 127005875314855) (lf 3244397) (lf 8560226100085774745656) (lf 127005875314855)) (node (lf 35738356228145) (lf 1008922877850550356) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369941) (lf 1135017065582231582) (lf 8389369941) (lf 8389369941)) (node (lf 16980549845) (lf 140751649439752) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13356032135) (lf 16577847487) (lf 1098994320709419076) (lf 13356032135)) (node (lf 34637904994347) (lf 123158389719136) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107668906121) (lf 864791193677463606) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500755017) (lf 927843789363068986) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 927820697673220230) (lf 3490079) (lf 140749299908628) (lf 927820697673220230)) (node (lf 1499191) (lf 878301994170105896) (lf 1499191) (lf 1499191)) (node (lf 62127843434569) (lf 7527028270378879615000) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 1008922871206674478) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14564139161) (lf 3457353) (lf 8560090984400371990570) (lf 14564139161)) (node (lf 136901614182553) (lf 918836589504331834) (lf 136901614182553) (lf 136901614182553)) (node (lf 1777815) (lf 94569274605598) (lf 1777815) (lf 1777815)) (node (lf 132507057856721) (lf 9298113881832055013440) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31338833174537) (lf 3178869) (lf 1062977062656868412) (lf 31338833174537)) (node (lf 1153027620231119024) (lf 94568201715736) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 876645) (lf 837764099965665320) (lf 876645) (lf 876645)) (node (lf 2023607) (lf 14160461844) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303956185273) (lf 950367284923760682) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 3506557) (lf 8707908152260916215888) (lf 101716168335497)) (node (lf 8412670172896167502018) (lf 112159850332190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 7822257249148155150376) (lf 1597603) (lf 1597603))) (node (node (lf 110512261243017) (lf 141303956250849) (lf 1153012773199069192) (lf 110512261243017)) (node (lf 35737416622121) (lf 819744752580083736) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928551710789) (lf 927847086018904128) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388489) (lf 927853684967718988) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14027202705) (lf 3244337) (lf 6567806592340562624548) (lf 14027202705)) (node (lf 101717107859607) (lf 107215270019136) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912724066449) (lf 918817891967942680) (lf 114912724066449) (lf 114912724066449)) (node (lf 1957999) (lf 9298059833138968330294) (lf 1957999) (lf 1957999))) (node (node (lf 319523) (lf 3359063) (lf 1153022671488221232) (lf 319523)) (node (lf 137451705688234) (lf 1008913531800387648) (lf 137451705688234) (lf 137451705688234)) (node (lf 14564368585) (lf 102258474074142) (lf 14564368585) (lf 14564368585)) (node (lf 16443662515) (lf 7822347340931912024140) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1089541) (lf 16980599019) (lf 140751649767472) (lf 1089541)) (node (lf 8560118005452542083208) (lf 9664225326) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486430125394151096454) (lf 1008898685172187176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 8265096200508301541416) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3449251) (lf 1153025967338799112) (lf 13624270987)) (node (lf 132504104607889) (lf 1080971123154092056) (lf 132504104607889) (lf 132504104607889)) (node (lf 15906513101) (lf 1080976070419546188) (lf 15906513101) (lf 15906513101)) (node (lf 8255283307) (lf 1135039059036438640) (lf 8255283307) (lf 8255283307))) (node (node (lf 1243039678253408260) (lf 3309881) (lf 1153051257985663012) (lf 1243039678253408260)) (node (lf 66524816023607) (lf 136352529481848) (lf 66524816023607) (lf 66524816023607)) (node (lf 679955) (lf 7600896311467144855576) (lf 679955) (lf 679955)) (node (lf 1974385) (lf 8265042167208377647162) (lf 1974385) (lf 1974385))) (node (node (lf 11611185285) (lf 3260771) (lf 8707718984583891894322) (lf 11611185285)) (node (lf 34638576148527) (lf 1117002671837872200) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007691) (lf 900825483422728222) (lf 1007691) (lf 1007691)) (node (lf 139104933028083) (lf 950350789967396872) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 2617319431) (lf 141304224719085) (lf 116011630624828) (lf 2617319431)) (node (lf 97318390292645) (lf 112159850332195) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 100065222246446) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 864791195556511798) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3293461) (lf 1153014972625010702) (lf 1171471)) (node (lf 12550824083) (lf 123158389325854) (lf 12550824083) (lf 12550824083)) (node (lf 131405532717199) (lf 1135039057157390448) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 1008911876090232878) (lf 1941613) (lf 1941613))) (node (node (lf 31337759301653) (lf 3522881) (lf 7231952430489609371686) (lf 31337759301653)) (node (lf 106115288719529) (lf 837769597188259894) (lf 106115288719529) (lf 106115288719529)) (node (lf 729159) (lf 9298059816646293913624) (lf 729159) (lf 729159)) (node (lf 13577312604388730732592) (lf 7600959383852160712768) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1035927981128999074) (lf 3162479) (lf 1153049060304551992) (lf 1035927981128999074)) (node (lf 1441187619047702584) (lf 1080987063388209187) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 954876376337989662) (lf 778271) (lf 778271)) (node (lf 8121147507) (lf 950360685974847502) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 40134926082057) (lf 140753999085758) (lf 1062977069569114216) (lf 40134926082057)) (node (lf 26941189316623) (lf 131954482741360) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262138234951729288) (lf 954863186225037366) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 1116994973712973882) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113259295359110) (lf 3227941) (lf 114354578489364) (lf 113259295359110)) (node (lf 34638441930791) (lf 1116999921246863400) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192781) (lf 8855193843688383250456) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091621) (lf 7084387493895012302902) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080595979) (lf 3391821) (lf 1044928579018129450) (lf 2080595979)) (node (lf 34638710399019) (lf 1008913531397734458) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023623) (lf 954855485616750622) (lf 2023623) (lf 2023623)) (node (lf 132507057660081) (lf 9298239982621621616704) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 26940786647049) (lf 3309941) (lf 140753326932028) (lf 26940786647049)) (node (lf 614467) (lf 864774701003046936) (lf 614467) (lf 614467)) (node (lf 942187) (lf 927836092513239080) (lf 942187) (lf 942187)) (node (lf 66528440393785) (lf 129756532932628) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 1335429) (lf 9445854497302812229816) (lf 1071972721200316458) (lf 1335429)) (node (lf 97318121808009) (lf 136352529055779) (lf 1153051262549065832) (lf 97318121808009)) (node (lf 8412670172895966150788) (lf 131951059927070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 8265006128515753967656) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793297612932) (lf 3187075) (lf 8560081958509419560968) (lf 7379454317793297612932)) (node (lf 1369129474381430824) (lf 900827138058944536) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12249052440094493458500) (lf 1116998270368809024) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136905372803273) (lf 1135019267827138636) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14027202705) (lf 3195187) (lf 8560081973902582349860) (lf 14027202705)) (node (lf 135801968418983) (lf 116559776604244) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085524113) (lf 6863008534118911098904) (lf 123709085524113) (lf 123709085524113)) (node (lf 13503521126143666995278) (lf 9298077847537477845046) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1368227) (lf 3391835) (lf 8707718983484380266544) (lf 1368227)) (node (lf 173727132655674) (lf 1135014321366990912) (lf 173727132655674) (lf 173727132655674)) (node (lf 16711950553) (lf 837769590141796382) (lf 16711950553) (lf 16711950553)) (node (lf 2007157) (lf 9298113888429124780108) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 2056379) (lf 950373882530496562) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 107214598701110) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729796874311) (lf 11543904302) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 9298239969427482083368) (lf 16443547845) (lf 16443547845))) (node (node (lf 1417355) (lf 3178761) (lf 9002893888271801679880) (lf 1417355)) (node (lf 1080969475564863632) (lf 11544059934) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 61028331806735) (lf 1008919575893114958) (lf 61028331806735) (lf 61028331806735)) (node (lf 7181262891) (lf 954863182198259758) (lf 7181262891) (lf 7181262891))) (node (node (lf 3691192343) (lf 3522875) (lf 7010528451209908797478) (lf 3691192343)) (node (lf 35737953443865) (lf 107214597963822) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728659) (lf 9297996766251510611992) (lf 1728659) (lf 1728659)) (node (lf 62129856913489) (lf 7822338323837052616762) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30239724216359) (lf 3211625) (lf 855785088431390776) (lf 30239724216359)) (node (lf 106115691405495) (lf 954875284275494988) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728715) (lf 1080969471201902622) (lf 1728715) (lf 1728715)) (node (lf 16443662549) (lf 950360685572194312) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 9597689991) (lf 139105000128748) (lf 130856044576828) (lf 9597689991)) (node (lf 130303739125925) (lf 113259361976387) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 112159850332206) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 954863188104085558) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789794823) (lf 3424537) (lf 7010591488410552565774) (lf 43432789794823)) (node (lf 16443187379) (lf 138549404860446) (lf 16443187379) (lf 16443187379)) (node (lf 1071971074416656526) (lf 1008889885857398808) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727060930637) (lf 918844280247222318) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10330573028832560988180) (lf 3227973) (lf 855775192826740774) (lf 10330573028832560988180)) (node (lf 136901614297241) (lf 918841538581725238) (lf 136901614297241) (lf 136901614297241)) (node (lf 679959) (lf 8265096191712208519192) (lf 679959) (lf 679959)) (node (lf 132507192107185) (lf 9150485886046581620800) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1384489) (lf 3375473) (lf 1153055657374416952) (lf 1384489)) (node (lf 12953575609) (lf 1117015865977405536) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348696) (lf 1080987063388209182) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 7986798647) (lf 1062965520066510862) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 9740205152083657170950) (lf 17249050849) (lf 140753327775852) (lf 9740205152083657170950)) (node (lf 61026184060943) (lf 138548129792035) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302231115) (lf 1135007171320184886) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820840) (lf 927847087897952320) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14026940559) (lf 3162407) (lf 1071971067906097172) (lf 14026940559)) (node (lf 30239992635415) (lf 11543273518) (lf 30239992635415) (lf 30239992635415)) (node (lf 12396716473473078755400) (lf 837764098891923480) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091565) (lf 8264979114614571089974) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10551960982613777399822) (lf 3359055) (lf 8707718980185845383210) (lf 10551960982613777399822)) (node (lf 33539064422427) (lf 1080971125435793466) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 11543101470) (lf 1777753) (lf 1777753)) (node (lf 9445818464107210014928) (lf 9150503904843137646664) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 57727112224777) (lf 3408249) (lf 8707746012778725933118) (lf 57727112224777)) (node (lf 1613893) (lf 954846693550620696) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1116987276863143976) (lf 1990885) (lf 1990885)) (node (lf 13872496543863466033208) (lf 950357389050527782) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1335431) (lf 2056315) (lf 950360688256548912) (lf 1335431)) (node (lf 128104447385737) (lf 107212585435160) (lf 128104447385737) (lf 128104447385737)) (node (lf 6912860231) (lf 92368640786472) (lf 6912860231) (lf 6912860231)) (node (lf 7315693637) (lf 7527172394363048755240) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 3252619) (lf 7674674271766769500168) (lf 2885804043)) (node (lf 106114751766697) (lf 918841536568459288) (lf 106114751766697) (lf 106114751766697)) (node (lf 12249124504285802504260) (lf 954873081829687368) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 9150666052579048063176) (lf 1008922876307046484) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3422724115) (lf 3359031) (lf 7674674287159932289060) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 123156845822019) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855378520966094717072) (lf 7822239225953552613400) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194347) (lf 9298167919530025418806) (lf 16175194347) (lf 16175194347))) (node (node (lf 1315073083908046852) (lf 3408225) (lf 1153049059767681072) (lf 1315073083908046852)) (node (lf 173731159212093) (lf 927851487487967304) (lf 173731159212093) (lf 173731159212093)) (node (lf 16711884953) (lf 1008906378532012062) (lf 16711884953) (lf 16711884953)) (node (lf 68727597867109) (lf 9150593980134220103758) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 11074084997) (lf 68727732084797) (lf 116010825252920) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 107214867136570) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745221) (lf 109962706681928) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 109962706092078) (lf 1892455) (lf 1892455))) (node (node (lf 11611021445) (lf 3326217) (lf 8781587002582412951560) (lf 11611021445)) (node (lf 11289668611578869858322) (lf 107214597963806) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 100949364644900102929432590) (lf 1008922874427998292) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 900822184887795758) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268893331) (lf 3277117) (lf 6789194543922755797030) (lf 10268893331)) (node (lf 11511056563710617518104) (lf 109955995164718) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 102762974726248130400632900) (lf 8855301930079440338968) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695729) (lf 8265069188806141919290) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88859811084653856798556166) (lf 3342697) (lf 7674728341350577111096) (lf 88859811084653856798556166)) (node (lf 105565935583414) (lf 1135019269370642508) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510321749) (lf 927851479636181022) (lf 6510321749) (lf 6510321749)) (node (lf 16712114405) (lf 950373879711924232) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 10134610055) (lf 17249001663) (lf 17180647484) (lf 10134610055)) (node (lf 15906250925) (lf 116557896908867) (lf 15906250925) (lf 15906250925)) (node (lf 128106595131529) (lf 131951059927086) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1135007173199233078) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81605370723245044522893318) (lf 3359007) (lf 90163980304404) (lf 81605370723245044522893318)) (node (lf 134152768077988) (lf 92369915854888) (lf 134152768077988) (lf 134152768077988)) (node (lf 44535523156041) (lf 6715371531134182948888) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429734148749317144652) (lf 1117002666804314158) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12416393367) (lf 3162439) (lf 1153035864956862502) (lf 12416393367)) (node (lf 12416524441) (lf 1135007169977540662) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038938879508502) (lf 8855446045267516456984) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419363537) (lf 8855355995265201438784) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 57727112241189) (lf 3506545) (lf 1062957271447273532) (lf 57727112241189)) (node (lf 12953526449) (lf 1135039060579942512) (lf 12953526449) (lf 12953526449)) (node (lf 17248821465) (lf 1135039055815114782) (lf 17248821465) (lf 17248821465)) (node (lf 16712130743) (lf 116009885581332) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 92919001325703) (lf 17249018049) (lf 6493992579054663139336) (lf 92919001325703)) (node (lf 34637770743823) (lf 107212584501272) (lf 34637770743823) (lf 34637770743823)) (node (lf 99740291179273090748661770) (lf 927843787484020794) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205353373736) (lf 1116998272247857216) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11879456911) (lf 3326247) (lf 140753326931988) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 100067101401142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858316945) (lf 927836091439497240) (lf 114912858316945) (lf 114912858316945)) (node (lf 130307497500845) (lf 8265006136212335362102) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1581209) (lf 3539279) (lf 1153051258388316202) (lf 1581209)) (node (lf 94905178124558541550600218) (lf 1135014320964337722) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 109962706092062) (lf 5973385241) (lf 5973385241)) (node (lf 9445818464106941382832) (lf 9298086864632337252424) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 57728185999369) (lf 3506553) (lf 8560226106682844512324) (lf 57728185999369)) (node (lf 46734412128261) (lf 1134990678645768216) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 1008898681950552104) (lf 1990887) (lf 1990887)) (node (lf 136905775554793) (lf 1044951123167608870) (lf 136905775554793) (lf 136905775554793)))))))
set_option maxRecDepth 524288 in
private def p41508 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ce845825b032a129421990bb04324ada219c25b2542427c17790ab214e063c32381e9086620f442090bd218618d41ed876d0e0a1aac35d86c1217e424c13e92af20f2027c94688f91136240c11d443384b64a8484f81e90c8e1fc430b907b119e19ec2188f190f5a279c44b88f704b64a8484f87f10c2e41ec0f48647119e19ec2188f190f5a27b445189590cee0bcc17892bd087e10cc858443f87e2011c31d8412886741ec2188f1904b64a8484f81e90fe2185c3cb8fc11f7a3efc1f583f7007210fc21984050abe263c4c888b5115e26744bc854d257e35cc85e84930ba63a9486188891d3d35ce4e7872f0c8e3f0431a87070d561aec36090bf212635cc946871d08ee12ea95fc25b1d454af683d848b257a42c41f5803908094af612d92a1213e0bbc85592bd096242f295ec7312577430c958c861217d3c6629c853d216226ee1f880470c761052467c25b2542427c3f8861720f626dc44d89c513d21eb43d385390a7a17bc85883f1008e18ec20b848b09621b8485e46db87064922252d08b031e41ec12d92a1213e233c0eb82192176185c3f88647094a14e429e90b107e2011c31d8417082a122c218867b214e26d44db89bb112e226c45188f7138a24b42398053218641e495f872f0eda1d8485e90bf10821ab436d44a5a116233c10c90bb0c8e096c950909f0fe2185c0eb92b121361e5c83d81951f7e4aec85883f1008e18ec95e86770cf61cbc2188415082615242b185650b22163425283411252226c4f487ad107a430c1f28892894b1cbc85383f1211642ec323909f0fe2185c3cb818f0782430c1e18893215620f442e88610f5a215c85f865f13ce129491c889709a60b3447b8f190e2a06f295ec18f136a26dc44b889b11ee2324239800125794aee46782192176191c12d92a1213e1fc430b81d7031e41ec01c92bb0e5e19dc4da89b7112e226c47b88c908e64af6004812ca57741ec01c83f707d6233c10c90bb0c8e096c950909f0fe2185c0eb818f2576225c47b81bd08e6014c83c92bf1252226c4aa89e908064af43d652bfa13e0d041e092aea57b096c41e92bd217a210485352bd8c6a1c1435d86c11ae54aee1f5861712a626d44f384050cee1eb424586d7107a4afa467d07b04b64a8484f929f21620fac31180390a7a4aec85d87f10c8e07a495e87ad107a233c47b889712a626d4202867709161cbc36b92bf8e1242f2467d09f03d2191c0c7847300a641e4467872f0cee26ec451892d06820f0407f82b0919f03fc15a48a7914e233a95ec1e90c8e27a444d8929136e0d0433b83c10e5e0aca95dc25b2573065495bc62f256b010c0d952b394062402958c18f20f6096c950909f023e1e1417582c3122a225c4a989e725624a7c85883eb0c4600e429e87a908061fac3f884312176430c3b886a6a563096c950909f05d6063c3c2907b023e0b0c48b889b11f2245444b89b5124e075c10c90bb0c2e1fc43238473068219dc02983c10e5e41e4957c0ff056d4ab647c8a05122d4aae00482c2a5530744953c01b04914a962c78548a54727cc4ab52a1842a065494f90b12542004c017907b05aa0b6c84d90c1214e064c08f87850a7a04b44638897122a0b141b58371048a424a950c215253e42c40ca81b305aa0b6c2fa86130c6a41ec84d90c1214e42f408f853d03261e1442087ab13ce225c48a82c506d60dc41239092a53f0654023863b03654a7613e90bf253a1d84861529d84f242ac12d809f20f203d494dc3d9056d4a664f988eea52f188401b81a4a52b1b2c058824a935b227c4d685f0a52741e485f80ad25231b1c124528f9202280c4e1470d8c8219da384c7090bea1c32946c19100a609ec0df528b9426237a076c55f11c627ec4c840eb81d6006c0765287a5164a1c27684df19714a2e9438ca309c63272944c339065e0cec66f4d1986660cf468c5219a4321fc48ea5287995232bc2738c9aa50b013c32381bea5070fac01d840508024a0c21d853d20f54a0e860843b216d4a0605885bca4ff1e3c31587caa4fb1aec1fa84a90c221cac244527b815a1b04126527987a649de4fc89fb129142d62ef85dd10d216ec269509186e238ea354c6a91ad637143388dc29bbb27744b34d75a116425413290929ae735cc13e90bf087642d26b9d09308764242354c6a91aea19bc6b946a98ce619d46ee46a78d5217cc35352758eea0ae2841c1e503b2420a939c4fb09021352938c45d08a215d2937c6c70e5949b63028246a4d71b241245269872220ec41c861088e7191c0e0446d88e6158c23646c38d8a1b0c2de52678b3a05aa932c99f0cff282c4c2467d8cfe179433e52639416267a930c477092d497e0ca8197045d25f62ba886390c616f2458c8b112f949762ca850124ae496e43085e2a4b3109424084f909a9495e2809255884a1362929c4250a021352928c83710d9493e28685e2a49b20c442b524b890212ca924c6c70499491e2e7858b02660cec0bc8159248b237c50988d2a487092436486cb0b79490635986dca47f190435a871aa47b1ca4074523b8c561a7a91cc6e9246f1bec30852358dd61bf430852338ade1594047846ea463162c19a87f6a45f0eac914522d86be05aa915c5cb0af216fc2eb5229827a05d2913d0bf217a1cd484a52258b0a174a911c0ab0b7948860c8828106de08e290fc18d0345) (ReplayFast.packedGroup 6 0x1e3c860400b80164ac248ac6350e09002e00588a38256080c845818f05b6430483d8785023e0b12005c12b0406422c1cd9095032a002c137827120f242fc05686c7034e0922005c00b05b64302005c12b0406422c48b889b11f2063c0eb821d2176191c0df805320f202b4005891b114626bc48a88971272065430b87850be21aac1248257214e42f4976c84107394bae0ca82488e1b20f438290c30e5e1d4c3b290bf21761fc4386449380860fc425884170e161f1c24949eb93d64ba64f989c693d327a450289b6a5cf4b1438552d78a7214f485892d387e212c420b48ad87d6188c29e840489270fc420b92a5087d04ae24990c10256427c96988ad20f6124c8608047216214f4853802f002604ac84f81af05aa426c0c9811f025a231c44b8915058a0dc496b909291bb280c48a48b382b222cc46e48ada186124c860812b213e22b4969c785256122b6095909f115a4ac616a909a915b4b4c24990c1214e42f4420861d20f60e6c84a8193057a047c4568897122a0b141b690ab25ce18bc31d90bb21621cfc1f592bf25614b9e853907b023e064c15e88ad112e245416283712126065412a81b293df1eac09688a713dd22b624990c1214e4b4c85e88410c3a41ec4e189e70f5614e429e90b107e218ec20b848b11594b4e83d812b213e429c24990c1032a18d40d9825705aa424c969909b03220dc43c2811f058a4adc972c91913e6241295fc6ad0c821b742f889c3140626aa406c65503a61a840328067101a20042ba4fc1a1861ad49584fbd87e2105a456c3f10926430485390bd108218741cd9095032a3efc37086e30d561cbc39f92272176193c30886a10fb214ee419879486f3193c351437792b2274c4f6412ba0f6429c02192bf04c2124c86090bd108206c430e825521261acc0c892d31f823ef409585390a7a14ec85883f1082e122c06286e11386225c48092b704760dbc1bb8379014a027c2da8997115a23840bb8c0482570e6c84a90a70792010c95f82610926430485e88410362187412a90930d66064496992e503f6078485d908b25ce1b744e189c7112e227c48088cb13d608ec3d68003001a0cf409552e78caa124c86090a7217a210430e86b30322065439786a10fd61eb44f38897120208ec04f92e120f14b9624990c1214e42f4420861d0d660e6c84a92e50e5e1cfc91390bb0c9e1a843f587ad13d6227c49e839ea5cb1b7414c92e3a5be271295fc39b212a429c1e48493218206540d9862f0c6a42ec85e873f03f621046fa8de91bf222343c04493a14e124c12a92bea5c301840e852df940a243296ed0bf20f202b492452db839e4b6632a90baa57f124c31c839b212a06540d982db05b2004c83d909f21360f240c992d7072e24e444b92bf122a422c17584a4a5af06541b58244892718e40ca92b525a6424c0c8839b212a429c24992b712020b6c44b909f12724b561e483968927424c1b88492a5a7424c1cd90951aea09a4969806120f14b4e849839b212a06546ba826b03a2196485f49cd91562732968ca0311ed4b3e32788050d414b363a990c291f7227c47d49b38be222ac4d952cb8d6608e2964c86121854b1e38192c58d7a4b0e35f85bca58323dc501890a8397184401681cb0c2200b43f492bd828e0c9295bc2390d66098485e52a191f23c66502890288670dc4853439b84b610cc1008195256a41ec31c90c104b610cc100929f0c5e11b478c92a1213e42ec3f886130be64aa484992c1216200e41f58195039e0744024806120f2027c1cd929d21560c4c84d811f0f0a003c3d492b711290e6e173907b0c72430412d843304024a7c317846d1e324a8484f90bb0fe2184c960839b21560c4c95e52a98402065495f81b30be617d495452c18402096c0ca81910326424c84d92bf036617cc2fa81cf0592091a95fc011002607442fe8248a53b0dbc853439b84b610cc100929f21624a7486092a1213e065402181b30c5e18d485d90bd0fe20e6c85352bda1361e1425287a9122a4ade50189e6873741ec29e8623213e0f0c42087ad13d6227c49e839aa53b41ec12d92a1213e0b6484d90a7023e0db417483c3057e35ce48a88cf912e24e41cb48b58d820922219c433214d129608f82be88e709e46b99092886712948558433218211cc1b6849288e7096c25288cf212610cc860929d2116096c950909f094a42ac1778433218218e40c7907b032a004c05681b320f2075c10c82d900a642ec84d8473023e22d2957c8a312354a760ca824524d60b641c64d73850e0a14949492784921b1c85f48cf84b64a8484f84a52156422c1778433218218e40c7907b032a09e41b780430366075c10c82d92176426c323811f037a22d695682be894b010c21990c1094a429c85e88b521261acc31c908b031e41ec12d92a1213e06540d981d704320b6485d909b0c8e047c1758371057e245c48c889b113e23e448281bd253a08f245ac433218218e4845825b2542427c0ca80430366075c10c82d92176426c17580a920f6426c08f8647031e3efc12482450c0e1b2c363836b217e0afc48b889b11f206f42398289009241e401681210ae2134c07748af922a280c49344a5a11610cc86090c30c72063c12d92a1213e0f6c3b6884f0e0a1aac35d86c1217e424c324827d255e41e404f80530476240c44d88f903860bac249c2d92135)) (q (ReplayFast.packedGroup 6 0x2c840818d0db626e4938824d21264a742ff878f03aa073c86080610c4a41e41ac809f0342429c4758a031202226c1b783bf21554a764dc819b060e49c412690930db60b4c00e81cd03aa391c108863f0cb223ac85d90bf14061ce435a89cf0e3149c60cd85fd0c0a075400e82d2a44342fc8558d758d6a488214cce47078a23b496f829893730c1c44bc19b112d1b6e0cd86db112f006c01181d50bfe0b4a36dc19b0db6075400e806105a641e43028269112d1b6e2fe8659049a42fc135909284db42540cd908b137209bc6ba827104da41e485f90ab015a1b6a4dcc9b9140623ac723c00b2102391c16b90c0a137002c8409091806e41ea723c18d0c4a06824dcd08b0336002c840818d05ae41ec85390c11372391c849892706de42ac8618861217e192435a92fa9f8342c402292d69c8f002c840818d214e00dc0cf88ef13e6271c3128fc10d8e1b048488e469f8302a41264e47a17a42fc91389f18d5a1b724dcc00b2102063484a907b006e067c47789f3127a422c1b589271156424a493c90111ee08e411b85e9000e06fa455c36b070642ac1e28396913f23bc4f9893d072d226e0c68236912f0934849481d8b1e15d23ffc62b0d451e9e3a886a2886719540cb800b210206347df81a5033e184c31086250c4e075c85e90c121621e3c1f886110dce1a8435187ff24e20c5403281d28737063430d81a48257019c0e9400b8256069c853800b2126207435990bd0c6a1ad485f86ab0bde179c0958433040e42ec101909f073642541e4889721560dbc9668705218620f44278399218225043f887a7115627c244bc00b21263f0440ec12b0866081c85d889b0c8242fc853889725e5205640a85651039226e853812b0866081c85d8203213e075c1cd90950792227c16c90c10c2e1fc444b90ab0626226c96490bf0e720a6433b8917921e228e4f989b8913710cc0059093073642540ca889a912f002c849839b212a099c94e8896913f0e6c84a800b2126426c1b8889704ce227c8554897825606b41cd90950866080c84f83c9040e42ec00590930322075c11c8901112e242c49c829907321cbc39c873f107a42fc85e86bb0e09227e00590930736425413592ba913709ac13490bf20f21964386c06103a910ce38682d521364bc42198905113e2464386800b073635d4493836b114510ce845812b0e1a087485d864700160e6c6ba909303ae10cc44d836b124d226e0c88239046e17bc003800d037e4ab4162470d80160e6c6ba908b2126064409581d7213e4aac386909b05d606f447c889b1206245c853837125de17bc11c470da556427c005839b1aea422c84981910256075c72390ab05de06f447c889b12061c3494e92b68e1b04ac0eb800b21260644845839b1aea4aac84f8e4721560bbc0de88f91136240c47b8897136a24e484a83c7046218bc16c929d214e430411c92cb0732179c355870d2179391e1cd909f212a391c955800b073635d484590930256075c85382d921824ac485e86b310824be497d52b182560e6c118862f25621aec3a892f10e0a21944308852a5634aac095839b213e002c6ba908b2126075c84a90bf0d6a4bd495892fb832223dc48081bf000e08ea97ac39b1c8e4252975c3c905314aae09581a7025606ac85392f5073617a484f800b1aea424c0c8909507924aac11c929d215638f41dd8e38a5570e6c84f92f5025608c4317908b0c9242fc2f585e90bca002c6ba90930322075c481889b11f206ec00392ab21360b6483d90c125d64a7497952f9912e24e41cf52f7a57642aa97ad09f2116192485f82ef25e74b2485552eb873642541e4800b2126064411c8901112e24e44da89e70732424409581d70d764b5c38687aaa557002c1cd8d752116424c0c8812b03ae17a42f58647047642ec4818905043a226c44f909f11f2246417592ab03754a4e50989f48867002c849819108664ada936c90511f64a32467c8cf1201424642090bc912b225400749278016424c16a90a72122426a005c39b212a002c84f89271c8f0f2485349278152249c855926d211604ac10392f1073642540ca92f7048a092436086c7217e1dec73e8e47076e09dc97a9078a4db249c85592f10016427c0ca929305d6426c1c18245124e42ac005909f25260bac84d838305ce4bc40ca802324da0b4a949c0a9124e42ac978839b212a065412282490d8e42fc1388e3d076e38e2493d2f10016427c09581d7073642540ca92f3112e23dc493908b031e09b417781bd037619240299292924f4bac05492f1073642540ca92f7124e391a97bc12b040e42ec978839b212a065439f88b521794bd603082490bfa0752975c0a925e6225c47b92eb0016427c09581d70736425436086c7217e1dec13a82072116063c177864903794bce978812b03ae0e6c84a819512164bd4979872f0532249e13a8926a5e7242c97992f58256075c1cd9095015a41e41398296a5e724e4485812b03ae0e6c84a92f325d61b1c85f922704ea0a62975d2f125d54bce09581ad25e20654360824b0e0a20f41b58399214d4bc60d3812aa5df063c17582c0a563280c485829680174ac4363800aa56304ac101908b031e087485d839b212a42fc39c81a705b60b5485390c12136185c3c2800b0d8242f43bd8841164a4afa005c00b0256069c1b58195048d226644c800e9237) (q (ReplayFast.packedGroup 6 0x19641699079217e0dac04f86b5050608fa18bc00b2102429c0c681d70542426c4758a0312020c5c32c92f1217e41e41a0c6b50506027c11d4317834a052c85381d7213623b45028929037a23ac5018901053e066c0ea806120f20c5c855834109a30a0c95d4341813e002c840818d046e0dac1df4317813e0e8413f90b0837b00bc84f82e706260cfc1e190aa834b066c1289093037a422c48d8061214e488414f82a1034a0c5697881d4834b06940de908b04a2424c017909f062642ac85383c306de0b2475e41a5833606f4845891b00c24b640d28251212600bc84f8fbf214e426c47688ef140a27cc494893d24420a7c15082a325e207541738313062a0c5c85583c306de0a041a08399217e1fac861883d0e5a224c26885df0ae94bc6030922125b2426c4758a03120217fc0e38659217e1ad4978802301c94bc60cd800b21020634169836b047a02740725221a5b2426c4758a031202066c0e881cd0cb20c4c91052ef8caa083497052d9805e427c0cd800b2102075c0fa92d903a1246e128909320f2246c13f828325ed246e1289093013e06f4845800b21020634853891b21620c4c84d88eb1406240411d82370d6a0dac85f8659247a0a7c1df509b801642040c6909aa163002c840818d21560dbc11b890513e623bc0d0862104be42f248dc02f213e002c84090a7037a422c0d282512126066c0c681d703ea42ec32a923d21560f0c1b78237120a24044f98a0311de24e421983990076097c85890bd07e218b4420891b0c2106f61289093005e427c005908103b63f040de90791207014c13d818d120606fc2f285e9034209b496b4903831a23dc47c8a03140a23ac48181a10bce4b5a7e0c00b2102076c0c690ab05de429c7e08a0311d6426e84d819e837b4bbc1289093257600bc84f800b2102076c0c686b504fa19246ba81bd140623e44758a05120608ec0018432a5df0f647df82e7218603fc1df80eb03160e1442f85df0b7a4bb605784cd25b7039402f8574a16b158c2b290b4927f274c49f52cd9056214a0d2c251212600bc84f800b21020634355825f217a18840d2908b03b606844758a03120235d485f92d720f203d496652d7813e09ec11d52cd8e5203aa6bac27d0c924bea467c76107b60ae20e1c2ef03850696017909f00164204853825f217a188435585fd04a2424c0c68d75034a068400181d7247a42ac1e1836f119e08f291ec19b0626073a6bad0a70d56002c840818d11d6280c4808d75047a0dac95f4d7591d6280c48090a70bfa066c04e809f20f2018407a81d5062642ac6ba923d217d4afe355800b2102063411e836f21560c4c9384433805e427c0059081031a06940cf861b03b642ec219908aa56f1f7c958c59b0d3a2062941c18d03b60a1c0de50c1815a092283dc63110a53f0647b89010385046611182b8805f00bc164811892b70044072402f80164204848802f217a002c84082d72182189408c836b031a069447789f3127a4bb4853426da56623aa017c02f023209b40059081031a1af41c48831070a429c84990ab05ae41ec86080370c4a069447588f31406266c480895b1aea42fc3ab825f0016420486086250e0a1c243198629091642c494190ba805f3efc4f6802e8f07266c4ad402f84da097c0cd8fbf005e1b04940824887374b44475402f9f8200bc008909302320dac136819b001642040c6838f07aa1e0c958908b073623ac50182b3056e075c493827b01fe41e21cdc26d001642040c6839b2176088c31487070bfa1a8440490c10c4a0692958c3d504120aca3c1c00b210206343b48757217642fc1cd86b511d6280c480823904fa1e0a1cdc00b07364202955c18d03493f067e08fbf24453f06136810b019927b625485bc8f07422c10481cc8d93129c2de41198016420416b90c10c4a41ec01b90a704da066c0c681a511d6280c47b89010f06046416982e7060a0c1c855908b0386424c1288417815209120e1c27906de08e411b85e9000e070a08cc00b210206343128037034a23c44e988cd0336046409680231f7e1b2420b90928d93094495592950d9216f220bc53d2162002c840818d0c4a00dc0d288ef13e624f44e384170c5a18cc85d90bd10820e744f8836f25ed105e29e90b10a7200ac00a800b2102189420b92d7091642f442088ab8d661b823c9c3d505711e0e0059081031a0b5c860862520f600dc0d288ef13e6271c853826d033617dc302860b0f061e4c86188ab256242f44f6883d04be1c124f6c19b04da41ec85382d7218217dc302860b0f061e4c95890bd001642040c68625006e069447889d313da1eac29e8fc0a563002c840818d0c4a00dc0d288ef13e6271c47889d313da3efc42087ab0a7214f48588045082e122c37092230d66424c955c251049527c639889f09157002c84086250e5e1d843b688aaa53b1cc495f4e47885200b2455d0bf217a21044f846db87d614f4201426da12a002c840826d03b2422c0eb8307033607c496d4299831a027c11b890513e623bc0d2426da12a09b436d836b060e066c0059081115607340ea82110cb242ec85f861b0e72391c8498383214e42ac13a82989c8f002c840818d04d61ad44dcc239120a27cc47781a091570dac005908100c241e48538e4711d623bc50189f3120224f44559093113709a404f889a8db709b418390950336) (ReplayFast.packedGroup 6 0x48ac2a48df0a603422c3ed92ff869a205a97cc7db0b3e336c2c88df10b2e4be46f952fda48a055a97cc5cb245626744d28a13134e237c4a692f91ace0e8409981792122379c41b92f510d2378c6fa80d90e4e37ba97cc86b106e379c6b3809b8266424204cc0990022026a97bc68d1ae94bc619683d28f4f193c31487a6a1173074845817d19b54b7e2a985d6a4f70a4c8ca5263874a378a845d263211616fc2e1927aa11716142e585d7133a267c4d28a131416269c46f8a09129a4bc4845879725ba37a496f8df5257e379c97a92f925ee0e341648de50752378a97dc7b10f7e184297cc32d2576379297bcdf525ba37a484d83d2a5eb0e841de8de51bc60cb4979c29307a54bc62e592dd1bd21f6c3cb8adb15ba21ec3dc8df925be21ac43483a10e4e378c6f792bf1bce0ef46f28d67027a03640bc52df903e20dc42383951bcd1ee643d87db0f5e1ee441592b4a5bb060c60e52d982e2173c0ba83b31bc54b26164838aa57f20941ca8846a5770b241c652b590d24a9e38f87230c214a6e509899ca507237c0ba527b9be21eec6fc48d58afe14a446a5271a56a0b72931cdf3247b061460e5227a4560f3c910c9a5217f269c4a650bb8b361a5c40d50b18dea2152855d09b1be9429e2c285d6a13f284c4a283cea1370a4c6f15095884a11c2849ca0b141142462e783a702e205d2845c7bd1bf1261e4fd8986a10314a42bc854324ca48aa46ac54302ae261450588d4a0f720dc3ed887f077221aa83cc64f10d13f0642385d71f7f498c5044d758fb61a0430888350e3e21a24dcc17d1839256e3d787b90c2124a64d388e6924f0e840ba4901934a269c4ff48f7879e23be46f8a131289225e0a187e70641068e01d81a28e1b163c2a3465b880e151a268c33b0b160562219c0a925210e1632e865b0ae90c5641b87e710d504ae0cb865d02550a2e30485fd00b6074211fc9ff0387269c46d41bd8c521a820d2c6290e0d00be005802f070a422c14588eb1406240447b909f210206340de9093034a42ac0e190a6834b00bc84f800b2102069484a81ed070a06f4845828b11d6280c849823f257506f618a9079070a422c0de828b11d6280c4e781a5212a066c056927b049a492491386ab217e09c43248718862b0e14845828b11d6280c47b802f213e002c84081a5212a07b40c6826f1206014c84981bf062a192497b4385837a0a2c4758a0312020694017819b001642040c6838521560c4c93888970866093483c909306824aea219c06107b608cc0e64385805e427c0d29095078e002c84081ed062a0e148494315805e427c0d29095078e002c84081ed08660c52239d2df11d910ce0de81a5212a066c13a827325b906f6017909f034a42541b581bd21560f1c853889f0515105e177864925050f6e32a870c870b099c18ac28b11da28144868296851700bc84f800b2102069484a81ed213506f61b5802f213e002c84081a5212a07b40c683832126426c4758a0312024b2485f826b0d6a08e20d2c19b034a0e1420b9093214e0f6c85e81bd213623ac501828b033610cc07a8473217e1ad46ba908b0626018418a447381ea0a2c0d28757253510ce1ed90bd037a0e1484d88eb1406240414581a50336002c840818d20f2027c481908b06264afc1a090bf0cb21d5c0ea872d003a019c16984d50bee12a438343db837a426c4758a0312020a2c0cd800b2102063435983db00360274053892704750f6e0d283db12521acc0de909b11d6280c480828b001642040c6809f09a208ea1edc6b30016420431081bd213623bc4f989c70516069424586df0e5e430c1ed80c3056d0e160de828b034a002c840818d06d60e0c849909b11d623bc50189f31202271c1c290bd0c421acc11e809d013e41e407a847309161b7c397929a870b0a2c1c19093001642041b581bd213623ac5018901070a06940c68fbf13da10cc11b809d013e24a62399078837b0a2c017909f001642040ed81f5211606f485d44339f7e0a2c1c289ed0706424c0d2819b0866006c0538927a0f20a0c13d90bf2116196418981d4886711cc83c828308661aec85f447381ea256c0664433850642fc3ab87090e0e218483d428b88660a2a18bc59b0ae90a2e85581a5005e427c0cd800b21023efc1458317214e0f0c7278de906620bbc19981f519f2422c73f90bb0b3e19540e9806700ca15d440090c2862f0b24494428b92520dac85581a50336002c840818d03ae0a2c8498317211611cc4938a0311d6426a18bc1d7041a002c84090bb0c360a2c8498929034a0b241b590ab0336002c840818d062e075432c90bf0d6a0a044dc4317a15600bc84f806120f209fc71e83c3214d0a2e49490ab034a00bc84f819b0712429c1e182c91c9e0bbc8458e3d1f8242fc438828b0cb60c5a7e0c6590d8e4a9c0ea4929a1560694017909f214e0f0c2198e611c7a0ecc6be491b8d7a27b2219c3e521850c5e3869078837b066c1898655041a073a0d2c1a504a2424a0d2c02f213e002c84081a52116076c84d88eb140608fc85f81bd218508fe35a8d74837b00bc84f81a5211621847e041a5805e427c0059081214e066c0c68317034a07d485d865525de48f483c90ab013e09fc1b78237120a27cc4779091086506960d2814b213623ac4768a03140a240449481bd0336002c840818d2442073c00e80610bfe)))) (q (q (ReplayFast.packedGroup 6 0x27ec4ff88d727211126298806f0b160cf44fe855d0ab2056446c88db13ba269c4b389ff08921ff41fb87970a894e9628c8c3ca723162c19e806f0cea4e429d1c1f90e9d4e862e585d6a73f0ccc3e987f693fb14c42c5833d0cea4e7c3fd855b13fa27744b3844907ee151a9cfc58b067a01bc33a8159047e1fea9cec4fb09654e6e2e7813302e94e6693b83cca72f13c43a653798aa64de2949d29312ed4e56417882d0c2125964fd8964a71f1bbc9c75393945628b43085391a6ee05629c7c6e50c214e361478e3a923327cc48c538b92021fea97fc7df0f7a4bfa9c4c7df06ae206a9c3c72710d24e1643693838fce0efa9aac70f26a94e06199937f8fa61fea9bec59326b515062948540a63f4c7c4fc537b88ee126a99bc5cf266d4de62e783d3128a252450989fb11be27e40ba93778aba1fea9bac6bb213d4dce19c83d2a6e3109473b49d98e9e27e44fd89d8a6df237c50989f50ff537c62c88df0a6db0cac9b5c29507a54da60ca82dea6cf21cc9b2c7db102d4d8e1fc8444a6c321cc18a535f89de13c42748e751ce6496473b535d923a2296007899b1149225e1de8896a60b173c982535b8f8e4be2948c19925214d660998156924f173c3e6855d124e0c829abc3ad1c714d563a69353852238f29a8d2291c794d3e06c8e3ca453173c1da9228a69b1094981498b934e262a9a5ca1312ed4d263de8852a15f01bc85748b5852a31220adc1991169054e0ad855302a54d1e4459322a5bb4cac4a252a5a5ea25226f8c5311be1498e298865aa47b0a3c61b49db93ba276a6fcc6f510a11a063ee86811025225e16488969bef21cc6fac7db10d537ce29887c7254937c63dd8548923f0c0c48f8a13128a0f4a6f4c1b70605379e28192549bcb04dc18081eb02b123de2e788f6912f0d2c44b431f863e28226f1c3a702660f3c47790909acf424c4a3454ba47a152a66dd3310fed152e96e854a937315c42b783208d1b12042de454b8d1a37dc6f98de90b06172c6f28df51bce26e46fc85c3072a20942eb8fc1134a1e5c3d089a71be225342a58cdb0676498c1e749b99bd2498c6f189b91acd152e298834b0b260b9494f854a9beb37946fa9345906e4aea9a1c4750b7937d63468df71be637a42e58de507420ef46b38de71bc605c44dc8df90b860e5441292df1f820f3c3cb87a1067637c49928cda93731a346fb85830b9620ac4dc8cdb067604cc8488def11be0f4c5098293133a37d49158875263637c2938d27105c218e416e431f941627da18ec31d0ae60c7a9a0c7e7267f21e498e533d8a521e842a1533b8902149299cc395079d0c561de8314a66f05d447783d2a66b132c075533385920d2c17053318cfe27da7e0c5cb0b06170c7e04de5a5ba3792997c531254924ce5058932a65b14a41fc853ea657284c48f532993ee1fda993c41b131f284c4c7855ea13f1f843f286109bcb48f46f24ded8756427c8ce4de59bca1a346fb87d31be6172c2c189b919b60da46f68df90b86175c4d289a713fe48c43cb87a11be214c42a690aba53e0b926f6cde51be626e466d81370d1a37dc2c185cb1bd20cbc6f68d67075637bc1e98875215537b66f289b919b61a346fb85830b9637a43e98d6707564b343cb923113ea27e450989fb11be26846f69228a64b14c42c98548a63f27ec98f53238a2a4c862ca85e2a63f26842eb509f91be0e5484f494f92a2253a85fc9a5072a42fa4bdc9dd12f54c76415886aa6371f1c42951e78cde1b5c8f353198b0e4c5e33787faa62b0b2417053138b0213c42e9531187f21252987c6550d454c36911802ca617156422553098fbe205a983c5110bc54b7e4a2894d1426269c46f89a525be05d2982d0a7026626a40ba88e992a223a2491c9fb12454c064d092f593f6235a96cc6d7243923de47b8174a17f42fc1e7508b9062214a6f7c945129a284c4d388df134a05d46f6c5a90bad37ae509891f05fd1a3684587db0d1a37a443f907b1bce4bd46f69301102e158c2cf85910b2e166c66d8df11be637ac2df85cb1bde48944ce8a1311be359c09992d89bdf137427884e51bea37bc24093038e4e134a97ac68d1bd241ec6f3887f0fb6422c0c38df30b82378c9808817102a15dc2cf92f519b6359c941c5cb02e217544ce8a1302660ecc94153018d1a0d746f452f589de13ac6fa86971bd54a6e94d88dea137132c3964c1d906a20cc308453b8a6a14ea473c8e7217e0f42346c68d10fa37cc43d8df5183a426c2779302a1371f6c60e817d19b61a3443e8df31ace04cc84588731bf2170c980899d1426237c8488de7106e21ec6fa89a5134e253497a887113be426c981c0c31bd9426e38786d721361d2a980c5cb2456175c6f8857725f314c42a4519d827a42426bac5c30b9625144ce8a0707a217643a0884895bb14c42a2468d983a1f6c84592f9102e0ca4980886b0d1a48f46f98add10a637e256ec5cb1bea0e842e18de3052605f41e98cdb129a16144d389a50bad2b6e4d389a48d1b1f6c84592f910264c04434864f0e1e21ac40b8c1d15b62b7434b868d0e4e1d443ad875d1bd635d46f18def0a6a1e5418281cf10a237e48ce81851be5467620d858109ca17342e185d722be46744ce826f142625dc25f5301905637e460e92f9030a37cc41b8de7072a16e484587db102e0ca49808de507460f3c4a689a7134a) (q (ReplayFast.packedGroup 6 0x261627793c492ef04cc91589a113f6235c4cf8a0b141226144b7899d142625dc46f85bf1cfa16142a589a5223e05541988e4f262a143c2828e751cee1b5c23b84950a7a210c2d9881f104a4e6c73083a125754c5609985bf0b0a172c9a78805262a39849418e3ca69f1f6c294859b10321e5c29f83f708d210642128e77269e4ef24d2ce7d26e2152c035883d245626944d389df133e282c4b785bf1cfa143c2828e750e1239dc36b8477092a4dec0ff93a2a6f704cc91589a113f6235c4cf8a0b0b7e166c2c281570a7a4dec40291d0a6e3152c035922b134a269c4ef937103fe07e43a786d727894dc6099922b134227ec46b899f141616fc2cd858502ae4dec40291c90a7a42ac8df5355884e15d298fc6d72189175e73d840b263e1a042eb8cf8a42b13bc36b9214a5d339e42a4c5310a91175e2e585851d02170c2eb834d1c9e04dc19489a113f6235c0ac806b0a9630f40378e7326e239f44d289a713be267c505899d1426237c5858b0f0fb635f4974937b0cc21a1c349880f183a4d54434537b987a25bc9af8e772792143c73a86d726f54f264b7846d07ee49849e2c0c31ce94ef60b985b109754d7e212850508e14ba62e5935f019e4ba40bc53a588ee12529b8c6970a3211c4236856f0ad20fdc9b88e790a931f042a45371933e282c4c285290a7e1e5c43d8812a6a704dc912c5850b9605649809224a63f33e42cd8e730b2239e4194834d0a9601bc7278137223f161491588b3135142862cd888711b71a5c40946818f7a20ac43988528893221c3de868110a64efc9ca440b9cf633e42a58e7f0892102c74085c311b6170c19e85850b96428498f85d7223e269473e89a70ce227fc3fe531f8f4239e48fcc53127a1447e85085c3067a16142e58b0b161e175c9d289a5134239e44d389fb0a6227fc46b854727a215243fe87f708120b5c330855d02b201ac61e851908e215c42148121277542862e1833d0b0a172c2c78e790f42428473e8671263d42862c793a51cf1102e1b48e7f1cf633e42a58b0b161e4284739867511b216fc2e08e791cea14c49ad87c70a9a159494f840b05c60c1416482cd105621c47308857254e12ac73e86a709e235f471e83b323f14286850935b1cf233e473d83690a9639fc19e8585245626944d389ff26a6447c3f393c4a6a733e473d90a126b639e491589a113f6235c4d289a713fe267c505896f0b7e152c73f833d0b0a21d473e867110561fec3fe855d0f2e055c42b853d0d9e30f406180f31cea4d7c24f50a199f239ec73f854b0aca163c73c90a1067a161491589a5134e27fc9e2911f9cfa19c49e550a19cf6163c73c85bf0ac233e42a58e7f067a1614915899f134a268450589a713f625bc4ff88d710ea39f4338882b0ff61ff42ae879702ae215c29e86cf187a16f423a80c3093a39d22e9c03d012111262a58cf91cfe39ec22485650ba639cc2d090a11d02170c46c50a199f2152c7398e7f0cea0cf485093bd16162c3c41588690e4e1f0c73b885109ca1d443aa91c6a14333e42a58e7300de39fc33a833d10ea39f435384f12142471c0898098a09704cc6be45d38a9633e473f833d1cf6163c73c85d320963a049d293d4a09715942a58cf9067a4f1473e865b85664d4c8c745d38b1e39e473f8e7b19f2152c2e98e81274a224a2e9c5650a9633e473f833d0b0a48ac4ce89a51342284c4d389fb11be27fc46b882b10ea39f433887fd0ff64e043cb855d1c9e055c170853d10ae0b2417286351cc24a7c8e08d7d0d4205c4327939b074221c2224c54b19f239fc73d84490ba6412c74088930b864e9473c853127a214c42a5833d0b0a172c2eb89a51342269c4fd89ff11ae1fdc3fe855d0cc2056403581f70cb6151c61e8e75253e146488f847109c24dc29d2c5290b861614915899f134a268450589a713f626144ff88d72749412e9e78cf91cf611242e98875105639fc2a58e7d0ce216fc19e85850b96175c4d289a1134e27ec4ff88d70ffa1fec3cb855d02ae056429e806b10ae0b9461e8635253e470435085fd084e1c1c287846a8ba7152c73f833d0b0a172c9e48e810b8641348258e7d0ce2473c9ea93d123ae1ff431589f90d4227ec2fe864f13421c148ea85d30e66474a9eace7f0a9639f433891cf1d0239e43d091d727a718ac3e585ff0d41412e2a5833d209641342e185850b96175c4cf89a51342282c4d389fb130a27fc46b93a51cf24f443fb87fd0aba05640fb8547253e448a9e8c7970a914e9619e87a10a7e1fdc3fe83f70aba19840ac806b274a11b29e4ce7f27924f3e9ad8e78a79b04dc18150798fca41e23e1c7c30f664a9a9e4c54b067a16149e48e7d0ce248ac4d289a713fe4f2e3fe879725994f269e28b0b161e4f1e41593bf278221529e2cb0b161e20ac2a2c86910564efc42987b5254d11262a58cf91cfe39ec73986750a8a112473c53c38cea112298fd31f0ff915167398e7f19f2152c2a2922aa7831b9484f53bf8dde1f1442c53bd9cfe152c73986750d4e473a9ddc0b300594ee62128574a76f1e5c40c514d83c645329dac93311c14ece03593b187ee11aa9d7c4570ae94eb629e902ca5d30ed471e4957a5d2255a9d5ca0f12eb269c4ba53a99316283a9d3c70f0e89429e0db915a93fb1f6c1b18967902e206c3d892f691b739cc46cc5cb214e15164d289a1134e) (ReplayFast.packedGroup 6 0x1fc42c7898f21e643ec7398051083a2c2441e90ef05ca0e7c103893d21c623ec0e04b099cfe075c5868b091d02224c3cf87990e5e0ab43b2875921ca43d487b829d0d5a244e4d9891292234adc035802f0a6233e46be81330b9e061473d92251cfe162c2058b0b161e4b7c4d0899b12221e5c3e487b70f8e472c91887fd1126393c33082ad254e08c43bd81c70c223074961491193422594875853925f247242a6858f07ee39cc48885590fda111295bccf91afa04cc0c28e7b244a39fc2c5832925ee056495b8156a5ef33e473f858b25ea4bda9a6c7e726394d0648085daa62b156422253138cde1ff297bc9a10bb54bbe94592e9933a176a970c965133619bc22285590ff54ade01792b71ce60ca429c8cf91afa04cc2e781851cf6489473f858b08160d2472787d312224b7e2c585da922326744d0899b12221fea96bc727204f20ac43449118062075c33784391cfa263c156852f204e04b414e88a712214ade0c28e7b19f2489473f858b0b1e498c97c8e750f2e17042ea89a113364ada3e1c7c310d14b2e23b84b8a56f102c67c83492462393a017ccf91afa04cc2e781851cf6489473f858b0816075c73c802f0a5216fc2ea899d133e268433f899b25ea4adc96585410a86055c01a87a10fde263c028843500e622e449d839f21dd4b2e0358e790b7e33e42c5840b02a24b2c3cb853f07ee4b5c73984410ff94b5e23686610ff94b2e73c91c90a7a46fc17280c324f94ade67c92251cfe162c0c28e7b1cf216fc2ea89a125ea266c4ce928b0a5200bc6be81330b9e102c19481570692393c3e9898f00a24adc21c87faa56f33e420581d7161a2c24921816f26a14aa62b78818a52f1a742365225821a4892942c62d081d49f60d681ab1f79489693e8549005f33e40c28e7b1afa04cc73c85bf244a0ca4005c105005e002c16e527d830a39ec6be854919f216142058e790b7e49ac4ce899f25164d2c33f927d1ce6030c73a83f90a8214fc0a8879706c246fc941c43f05c949f60358cf90266102c0eb8b0d161210c42cd869d26be11c42368e7708320fdc4fe854101a6035c921c0310246420e0399081913222e26f7c42508d1379619893529a3301042a34a13828e017602e857494171e5c3678842940b05140164a03866237924b3c87b12cd27f62e693bc901b065c40649fb8b3e27f24fcc5cb1bdd27ce2e592de853309a414c449384c2124a4f8c0ab24f927960cc924293c7161494149dd90f64bda4eac5bf2101274e281934c8347189c0d149cf8c2a27c24e2c18f25ad270619c8d18937f078c84144a5832612924d8c1eb250926be0c892ca934f063494b49518b2648b20bbc5cf02ed06ee0c781ba8bb7172c2ed42c783260b1a161c19305850b060c982c0858b064c16242bf83260afa0dfc18f037d08ee0c8823a846f064411b423d832208f211cc191047110061f5840088070fac201440587d610120d0c18d034112ee2e684ba8a8714a42a1453f8a5214fa2ecc5cb0bb105ee2e7817a82e7173c0b941798b9e05e2260c5cd098112fe2e684be8973173425c44bd8b9a12f20cfc18d033d24de4a8893692bf269c4af489d93e62272465c9f3119522ee4f988ba925727cc4954899940a22624aaca0512a924ee502893a9193281446448ed940a23b24d5ca05138925ce4ee89728f1327ec3c4455f93f6157a4cdc9fb13f12586505896092df282c4b749959426265235cca130d7125ae509896a9263284c4984943928627524ccc943137d25764a1895c9303266c4c048c59336231245ec99b117924b64e9892c919b274c46649939406264a23fca0308fd108e5018422912b280c44a49979406273a460ca0311811e264f28788932b278c3c446b993821ae22f8c9af0be1264e4d585f0932326c42f845b5933216d24b5c9950b6925864cb85b48abf26442af495f9326157a23fc96b08fd108e4af842291532584211400f9152003a450c8a1001d227644e800ea52b191c0e0c18f038149c62e59312a4df04f40bac5cf02e949ae2c285d58b961752918c7d3246148be2e7922ea49f167c9c4470d8a621c32456c03911590f6e0cb83da868306441a050c183324302924c355256d412e0cb92e0886706642194e618cb249ba71ec19924d537de0cc9248881f0fc4207441587e210523cac5350f29048629b8120836706540d941d3832e074a0eac19703a909160cc824483a3065c0e841cf832e073a0e6c19703991536298854c8a8f14c42a3448987ea1222208c3f10821104e1f88412885f0fcc217424d83320932123c199048d092e0cc824a8493066412442d383360b4a504c82b1bed25de1dd93408a771f8429d48df832e4bba46bc1992529196e12792a88baf1654927440b8816061461e440b8bae102c67c8c3d1cf6196c73989770a9601bc2c2922b133a268450989fb11ae412c1988e4f1afa237c5048e6102e24e6c1d98e3ca097412c0ac4a0996160b2493849779cf215262c885488cb7152c585859b0cb61a5c28c887b103615bc3ef87dd08e211a4727807d253e0cc40e99123239e077c8aa465b8b3639ec4bb865b25d1269638486d723a5196e915899d1426166c2a5865b0662393c3ef8817103618ac3438d7d11be2c2c5878315183a3984435817107424e6a32dce7d0cb6152a4bbc59b25d235f44bb88731d0125de73e8e7b12ee))) (q (ReplayFast.packedGroup 6 0x4bd44cd899f212626749a5928b0b8e04cc0ac806b0cd650f43d09265005e1ff43fb83f70e3a198433887cd0ab211b4237854b09ba15c41f98425084e0b3440682a918861fbc61b480da3ae19848c782330e7e0b6442185b3124d0b36330925f07ca0f741198321035a0b641668611183a4634438873f0d764742335d22b13424bd4005918502660564035899f0cfe267499585c70e5e203429f83f70cd61a74237856f123721fc40d466b8b8e48ac4cf867f0a7e0fdc4d092f50016461409981591346276c397854b0cd61f7c43f91d710361ec43df86610d0e39dc48d870923a61b5c0c18c4092370f64146904d030628ac5168611123613743a6870f10dd246e241891b096539de8c781ef03c6448c8aa8747836600440e8466b8a96171c915899f0cfe14fc4d092f5001646140998157024a0564218872f10fe475c3df8e77231e0f648de91b90e3a19ac24589a48e3b060c61c466ba456268c4ed83b1076a0e5c49e89392546265c20085e50bce1b5433587470e9e13a438e4e7783de078c0fe912322aa473c0d986550022074a406c15900d6171c3cb880d0d3a489492488151cee20641f287cd05c20b9411882bd24fa06d42878301187120363cb880d0fbe2064349914ea30b060c601514f8f2e0b94855c043036520362a58797229e055c29e880d21564712406c3e51019453e09b81331af120363cb815702b214f4172929f230a41040f181fd229e4704349880ca887510c68085851d3d510e2bf85791a0550fea1b943f288248ac4d0899b06520d1c1ac854b0ce21ff49c087a11cbd51060c18c46a87f0d74a1ec183189550ee955943992ba23d2a1bc183188950d634c8814a8671cac3948610a86318cc209542b90d221ac38783a1285612faa17c3f924154af65038842a4c3171493092bd0a7d50b6412896aa85725fc4748176a853257c4ff54278c6e103a49bc37d126e2842a12c87d26c9508e4748a00a84327fca0fcadb2741507641b8870a837109426954198b5e126aa0bc99b12ca2c229eac6d727aa1252a0aca0f15b617629f9c07f02824fca9e0c72710d11bbe37793c0a82711dc4b55411808a1042a07c0c90059503631b8414a817106c96554098b3e1a641b3881aa55316fc2bc84eb07f24aa2a03c06103a9501633a9380a49713f49255403877a21c2a00c87b0fb6206a9ffc7db12cd4ff694d85d4a7f721cc41593f98fb621a29fbc5630ae205aa9fac6950c214fce2cf836702d54fc631d8fbca7df0b7493f82e4a7db25ec4d153eb8ab612ea61ec4e12595002e005817d18794fa61d8817124dd4f9e212852099f333e493353e58d761c1a9f1c05b04554f861fb8496a7bf22943318990a7bb011420953db8a064a5a9ecc3a110dd4f5e24d93d58b5e210a67cc59b0ae215cc2378cf910314f4649f88a08fd3071c3f4865ea76320c49d853cf80ae024a9e5c7c106c2205a9e4c83710d54ade41b92b6a78b21ac43483a10e1e05e425e93bd92f623929dbd3950b794ec642a88530b7a18c435f8706a4c7163c93153a58aba1fda9d1c6f521624efc2dd84b3008a10523f1c7e3059a1e529c4d22301994d6e2c6935aa6ff16342f149ab935626da11fce7f047e4b7a87cc5ff0f9505160a290f8a6f702b494849fd91c625e44fe53719cfe08fc918535f8afe14a409985cf0fa648c44fa89f7131e19fc20c93b10a7d4d4e36a88428017002c61e5351a13e21a29a7c03d019a006c049444d8b0a19bc226844b0ab615640aa853d0fe54d3636184cf09114b7e19a937ea52f109426a4e8187f2499267cc79719f139fe09b833502b139ee20d84ba9cf34edc4214e778b364a5c23883f70ade4edc29f4e7580821042739c6310e0933e61fb853e940b051c502400b830a002a4c2c597111e178a205c5971112178a005c00b1cf6030c73a84eb1ce61374205808d130a1a6c2708e7725be39fc67c858508da0fdc9af858f1cf24994740842501e613542dd9331808a4ca67de86330c6e215a98ac79710ad49962df87a1245639f6932853e930b39ec00589851cf94bde41585bca5c3023497b52df9cf64b7c9708e76a5ef166c34e935ea5c3002c20592e11cfa1a6497b8e7309d64f1297bc08d0b364d7a970c98500154b7e00584e12789244e4898296a57b25cc4c452b790d2130c2de52a98a8219fc4cf85d4916322c44ef52838b0a176a912c59b0d3a4aa423751c98cc2206287cc2cb024143de31b8412a1eb4cc429f50f38902134a46ac57f0f42171c2a188d50cfe157499450ef8fa615fc29487a10b8e48c44fa89f7131e19fc21a853e88e7487c239829ca1d711dc25d50e98c36487a872c5bf0f4217549328542a1c74a0c2a6437586ea25aa870c82b10d93fa645289909c9f21dc9a64d7d90ee0c52587c439131d2c3631684129617071495e4b09a62a1fca005c10d00152446337844c8fdf03644fe477b93364b84989841d87ee1e5c2a6439f912a231a017c7a12461002e95b800b256e00bc67c8d7d0266173c0c28e7b244a39fc2c5840b03ae2c2c587806b1222054419a92df133a267c945896f073e1f243db87c71d02170c87d88930e5e0ab495390e5053a243c486929912761074739806d033e438416c90ef21d20e5c1b9836d02e91076156858f0e1a1a6c9af926307ee1dec73b8e750d9e4e921cfcfe91cfe075c87c92f90fde) (q (ReplayFast.packedGroup 6 0x11baa44c08d29114eee05e93baa94f031c01654a5a8721002a51c1b5060548de35d9236a9431c0442a549f8cf201cca4ec8bd1379526e2658520a93311dc25e54978dee2152a4ac57d0b0e3522a49d4290ff552463878868a64f17349934cdb8f42336a9d3c6cf274d523e36b88251091336e66d853ea91b12242de466b8cd605eaa45c83510e1522634d851908d9521e046846c9f43160c7d052fd82664bf49cd4fa18afa162c6ab45438b8a150a328c6530ca215d26adcd5b0b0a3e82a42c96f0935517e315945ea90706440d154818dea1bdc066547f826e055aa3ec7f728f724042ea4e3d871a38f41c5547980260922a3bc83110aa056c1c85475813e09a411b415b84b2056a78ccf19121951ce1d5813d13f20f3a8a7d14f27411026204870ca86f50dc2345471939a1b7a925c6f5249551be94d944ea8db11dc06c93c4a8d71bd425954698f421fdaa33c59b0d2e11a2a32c65503a9518e84988e0a6130d44984546192ba003aa2fc62910b1517636b849aa8b7264c4a949158d822452a2cc06f0a950226005818701114f1e3b785e28cd74ef425f40898112002c9e3866aa8af1e5c4cd9230a8ab02a4124545389fa135a2e9c05b0ba54f1e8eb88791056215431881830f6a4f1a95ac6ef25694f1e4158c4928a621a45158a2d278d514e5158a2d254d50de0208fbca59b475c43c882b10aa18c41dc9251071e4cfc35d81990ad6427c38ec3f50b7919ae38e800b01124b34335800b286e5102a28c3b321b950de0c18c45230a060c0999436a8970d3c15583e6a86f1f9c1dd8c49110648ac18a886f133a30ec393928b02e2310c61b80d902e54b363359441286e060c9664e77805e2404915471d801619ac00580890e3a0eec73b9185286e1f6c43f886f20f6060ca208c3f189230ec2df8727188630dc27289e29cef1f6c43f83510b3642ec5918b271ced1c7600594430112512c8c2800b286e002c0c1871ca89f16fc2ea471d8a52173c83d87db288231345158a2d0e3a30fc6248c3b0b7e20940b893e911c24a2c4b0899d08ea175426e84e506ba310c4b387270ac6134aa25c1832895513694d922aa89721fc3ed8c49288f0d7485d40898016061c005808928814896344939481130224912800a8d2b1a5440a40898112510400553758766391273bc351288d11363d093708113022422685a10ace15940058e7719f6340466984f1245626744d1928b13b64dd467a835115162a2443f83bb10d621bc19288350e1e196497d83e7102a0a34330874ca6eb4fa483d8cf69cef002c044844d0b424dd4a1b81830ace15941a8872f10fe0eec4378325032e1964a258ab91cee1efc40a83e70d2a0ad2a25d07b0b7e30fc61d84f113c630da9bac00b011211349ba85a0a8934a2c9f454478fbe21fc89183bb103621ac43787bf15f3193c60e444d80162be4335800b286e002ca218089030648ac4cf89a10cfe266c4b292f50b7e313461f87a109e2150c989815108992be6005808915f234046698d07245626749458a8b151221fc3ed907b19ee4fa467a83bb288b0d44435886f2246206c41a8833287b193c3158610962702e40164af980165114a1e83bb0fce1cbc43f907b06a2206c40b886b10de193c31588350d460f9c106831d03364bec57c8b1316322ae458384f10b7e278aa22c00b287a4dd60c1907b26e950fe60e8868a6eb50dc8c2871d187648ac166c3b102e22674945926e8113002c04482cd288219ac2cd943d286e25dc91589a11336475c3cb92310e391b5636580b104910b3600594410016510ca1f8089001619ac005859b0ace15949ba83bb064250dc0058183086248ac4ce899f251650f40059185189a1e84166939b05921b5461d5375801650dc00581830b364b3691589a11336313438e802f287949269459228811302240059441244b25dc9128a891516340467a92bb24560ee44ce8cd319e64b3467b5225a44a4924a1b52cda51605c49145249a3ae25dc91589a11336492295dd1d7105621e442a8631267e4dd443652498e3a1ef4918943ca44b1e5c8ebc8792599470616b838ca31b18c48aac6bb0c21453e48092308113002c0449436a24721fc9b24089801602240c18c4c9373196c1c5492793221e0c200491b906e0e323f7c33d0ce21ff223fc69d10350b362d9817112350aa64d092f5133a4cac09b815900d60b8411882bd036a0c02044c00b288650fc335800b230a510491589a11336267c4ce928b08620b3423f943d0f424994017833d07ee1c742a587e707760224435881f123605c41f3939b05521b561d98c3681131f9c00583bb1616171ca1e87a121260f943f78089124e49fc16e8207063902262e39093086202340448a2b13720dac0a286d49373246c61d881f2575249e119846f05b226e23f7c7e707762c2c17082e503360b2c16481ab03061b565168c3b005a209442186d70172310223fc00b230a04cc91589a313b6267c849867f133a4a2c2e585c70a5210c43f7871d0fbe249c40b881b0f2e198429f854307d600e41dd886b10de207c387884312361b5c36a86d102e20f9c200896b02e60a344a980a10e9a13a423f4e7787763074435492790fe002a48dd0930cfe171c29f8543108e210c01c83970dae1b5449e880da54610023f7c3310a961a743ed891a8cd7060c5f342cd80164614a20922b1342) (ReplayFast.packedGroup 6 0x68295dc739253b190433c523780a60a248fa523391f606fa8fac649037d1bb63768610a293014c8a451d98af2513a8d8d29b02f146b62e093fca34f09a460f490f80e622ec4875179933223fa8abc09f04d2455c14b516f8cb2412a17ec59f10350bee17e855d05f5459e019921ea183019c03084d484a71b0412990c0a1371aec32c87552135457622d843ea2b31ad4135829b22af3c6411d514b80a6191c8a4c26f05364b040df51378bca17a436f513580e6257445f512b8836139425d51298e2a13a425e511d8d761c0a88dc5910f762b72888c7250856134a887c45f0c5a010420a51078c5218c4409509d8b0213942ea4e238b02531a701c5810bb52ce630a929c9647153c2ad85d5253605d2588c5870cde505a57ac0a904992ba6020862d08be104a572c6c10c6a095c3834adf8ce219bc71140059056001495d83f5267e15ac2de4a89905621e498d42f58b060bd42ed460993b6268a17ad4cb13450016002860903064cfc3f2887914120a7c15294ed05e918263048199032a005c2fd88791056098c98d92d28c13060c99f87e510f220ac4368a090c122a248ba885495132a2400b802515be0332002c19b000a21e48d8819903360e2c581897715fa0ebc57a46098332066c1c5800505ea53d45448609234e46b48b3836f16052a2643c94fc8c1318242fd882b10f22a24383885495130bd499f856f0aca20ac43c8a0912ee214c3cb8b2b15fa2c8c3378b110bae11bc9198b1d00d62a242c1937095bf21e44158855267e15ac4f642f5800a06640cd838b032a065c56f8e03221e446c88e910704f20bd459c4adf8332066c1c5897715ca2ba456f819b000a21e48d84adf875e2b7a701d09d002e065c0cd801f03be380c0fa809106b6452284ec19903360e2c0cb914b234e46b48b3836f04f22ce2843c6330c6e216283fc43b1ee941f683f81f103ca07f483e507fa0fe07dc0ef9086a0ff539483f50898e4e14743c046fb8df62152701ce0303ee077c8444e03a296077484e42f5a23a0dbc887423984f208e216fc10f09a9001643c882b10da44ec35d82f5000a0af499f87e512ee44448948e03039e533c1ac82df220544a615e882b10f221b4002913b0d764c6c895911107161d5c99f87e50fc2456438387c510a53bee2c184ef28f9380e8ab913706da44d217ac87910560bd442a45e7969e2d4484f42f5800a4cfc3f2856b10f220ac43686bb05ea517c3a8915c85eb21e4415886d0d76179c17a8005057a4cfc3f287e112ee380c1ac94f505be44441c5870729e62d3c5a892369c074cfc0028879105621b42f382f5057a28244bb91110716380c8b78e4c9c070bd4a798e03169e2d4477d86ef0ce23be22f3c5e7225244ea8bac751037944a643c882b10da4c6c00282bd107a0f04895911122f2517c31a8633225245d28bcd33f10f220ac43686bb000a1f942b5875722bb1c1c346872ca2b32c0c5839236a27721e489cc82b10a944ae1e083e706b602222f3c8791056215499f8879105621b42f38757000a44aa16fc1ad0f8a0b7a895c7e50d761cb42b5882b23ae1f143468706a22b2f5c3378ba2a2230e341235103803e008484f45e7a67e001443c83e706b220ac42a886d0d76179c31a94e30365179e2f3854a95cf18d40d945e783be079488a4005905621e442a825912ee4cfc3f087e510f220ac42a94fd0bce282437b81bd10a653e437e87010f8e21b435d94e31f7a20f41e0800515ce44ec89b9135220653ec89c4ae7857a0e2c42a912b22f20bd4a7f836d2222077c5728ae7246944ae15e838b22ea45bca804005857a0e2c4bb933f0fc21f9443c882b10aa53f42f38a090dee06f442994f90dfa1c043e3886d0d76538c7de883d07824564a818005225347648944005907a45741b88005225653fa8aed50323b945668ae9158a2af0dc41bd9156a2bb456c88680058c3600128acd15d22b2541488551d9a3b247d4a82c627000b0dc41cc8005127a24e494c92b32556000c11e550386f6540617a94ff969e2d4491a45e7832e074c0109234800b17bc2f38371073224f494c89192556001416254fd86b20a7c1f354fb86da0e6430d803b127a4a6495554f984ba0b6c1f354f7a9ee53e45d484ef173553e627884eb177553de5e98ba309ce2f02a7ac87905560d641f354f386f60db48b9516fa9e60dec1b6916ea9e747641b89174a8df15e4a3754f186664e2aa77c4fb0bc553b6a2f86a0a9d70ed462854e9969e2d44953547ba8f61fea123c6c7048d44ae89582f52219539e03f802ca9cb07ac882538b8b0619c49c593a0a9c7005c00c909ea80f1964a0354e188d2089c23554df897a53762d285d4a9b721b443787e5183953662e085d4a9af170427785d48b5716ac2af54d58a3a534e3c084cb0ef152ae33094aaa9a31804303872ca99f07543f2865910e14d0606c8178873f00c49cd81790b5a05bc0b6804b0abe04b41f6839e8f8721543e18852a3f3266c8fc53178b0613c49a09316a99b063c0c98300a997276c3a554c9a90a267aa63c5c30ba95316466812c82af162c0ab51f9a3f248c2a61c38503a95306243802ca97f163c23854bd808a151a3e1c82b0dde1f0aa5dd09f10dd52e64128846a96f029c07454b58a0652ce393877ea96316149d054af8cf252b64cc88f4a957159c2b8846ea4df513493754a98c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x4be2ae7c52509a526e61a383b705920f9c18e89b905b957369a28c849e97267c849899d0b9e17240b8882512d63c86247884294d333640c185c90b064e844d092f5133a4a2c2e78bfb18e629a40998e771cfe1f4c19a9359073e0ed462f4eed8b1e438a6efd4332839359602d81d499b333646ef8eed02fe3592776cfa92b8a2674945932b2b9a3c849a28f4b2a3e0ecc77655cd82661f4c19a93e91e960ee448d82bd05fe0ed477655c3887e153266cc17f19b1515e0ca82dca89313ac6514da184be033266cd4491bae170466c945712ee3682a2bc58b2742515c4d0544992ee570c6af85c11abe160c69193a1259a2674a248d34ab8725dcae142318b1605643fd806b0cc208c2ae5c183182d5726220849eab874b34ae150f5a46217141fc90f4ab87570c7a28f1b27d2238ca2bd45723ad570eae291d7000a1e5c1d095c2ab8f1f1c87155c58b8252c2ae1c99d13424a2c4cd951f24623be2ae0d3592b7f4c04a5853158d9e4c52adec29318c556ee14a8c349163036445855b98f42565aadbc29319e556d61ca8de2ab670f346b3884491631c54ad888b10e9556c638a9498ab5f359c1e855ad8022004c07255ab8b2a140484a54919292252c4cd89db0fee1d2c3e69490ab530a545f2537982e20e9c9bc91daa91b4ef425d54858f2e0b92a0cc2950a954b7696e82fea63b069c09b87d31336248c91882ff0f2e491615e82e2a3b705c41d393368b4f169ca0c51af87a64cdc4a385a90b6252128c9d1950bc2464a8d4c3a70266547c92284d0a2ef21dc98e431f863e210a342c6850d2230728b8c4ed191545a68b49177235e0dc48ed5169a35245c41b69168a3530dec1b791a8817f0fcc29985748047008c29b948c816b02d405f802cab4f49f411955958afa5652a89c1bd0c52544aad2d5550b2643dc97c55a3859e568609f8120a95715f447088e30cfe266ca55559f87f219d4904559d8336065c191559b885201a2accc47108d618b47de4fcf80ae00f404a47fd9f9e15d23fac4ef09c632da2f8c5290b8a258203cd2af0be101de03b800100f115463fa85510ff9565e2e2857d0cde0fe4acad0f50ff950b60b8942ca95714fc3fe83f729552afe17282dd0f1e0b4a55ecabd157e00b2ac9c3a70756319256bcad715b200b294bc505252d56463cb8852ab1f4d14693558d8b920fe466d558b8f2e56229d4c5c90f420fe495f93a90a7d56262c692f8a58307c496045e78fce179a8a5c1e5229553c63e994f0a91f1724a4753718b164dc2740c5811d011fbe2c587ee847f162c11f49fb90f627ea989c5812625124e3198492aa870d64aa152cf8c564b3a9e5c1ef22cd356e7d08d5aa4cb15e493252df8b164b7a73fc58b1cfd26562c893ca8a5b14b44ca47898a5a1e22211c3ed084522a61f688a88ba7082c2e951758c9e45d2a4ac58b292950960568244a68b0ef49a241a38b2e50920c6c18d0345151e2c68546ab0f0b4429d558591ce05daa60c4d909ae10b4a6055838556560644183e6aaff1f943f08c1d254e21b240ec531103955f6272841b097155ee94585cf104a42440b8855712d54d362de80af269955e617282dd0f1e1f2aabbc3f10a8d55d623b912aaae714cc1f9859f0fb615d2ab8c395291d559e1f883f30c0217e42c79566aadf2c545994b278b222b7258acb150dae2c9aab6c3b9123555ae59080cb177155a68498842a73b0fc41fa939c8a270fc41fa85130965145e1f883f30c0217e42ca85172acf11a4235808d0d4155963d0921a8a1f143caa8556387e25552ab0c08f2abd445610b81b2a12f2ac43378a969df7170477d508da22a2f4a83ec5192aa126fe83e9097137e442c0f7908caabf0fc41f9859d08dd557657a8262aab720c442a55598a660fccaa3c7e72a8d555e1fa853328d720c42de4bb389ba519ca358b9f976613842758b9e97672ecc2728b9aa8d70fc41fa946aaaab164c2a3555392e6268aaa8c3f107e6022c2ce846aaa9f142caa6c3f507e64c0a84bd07d212e445c0ee9142a8cf0fc41f99466aa97086495c55498b3e14cc1f987df2a8f050c2ba546fa8de05d2aa2c15b0721550e0d3829f04654d9e3de859f06c64d9aaa0c33b02ad0386070848709a954fe43d93f8a7eb447438186bd10d137be2818dee90971a249fa4845908a169c425553d9886036461b50e58b064392a9dc0d902ed54e62d385b326094b4e022863325a51d1e32a82010c5e1d1aa9bc19b03320e420adc0a902b554d63ca8610aa671b3430849b1831e26c2a98c78513dd174e08385d2aa5f016c048552d93f20f4aa95c38305c52b9e0218ae6aa53545490f552781fe03aaa92c655039d548e3c282c4aa43195418481ceaa3f05c49cd551d89ca380aa8dc62f043e00fc0d955078426541aa56c677295a487aa8cc8f3117a01c2a8bc0732a2b22f447955138bfa1c1aa88c76d0565543e25b8cb8aa1b119404a550b816e00b2a84c8eb25660d02136c26d2555541e32a805b03a55416359823aaa074a3c1a055018cb2073aa7fc061039953ee35686dea9f303040c554f584aa0b72a79c05b03a153b602d81cca9cb016c32a81d0a9c7012c0394375873648da1b9c37306e9533e02791f4a98f082ca57c05b28fb19640e8545f91da243414d427f84fe027c11d544f809e07029fec4430cf14cfe35a823aa583186c39c8641295e) (q (ReplayFast.packedGroup 6 0x3e02700c4e129b1373e4418e00863f0c7c3fb470d81520332154c241071d091e3f3824710dd08c61548e250e1a0aa45348dcf04613dbe0c18cca9e03142c26b4dcf91060ee46e781830e4e03ac62e83b521ba036465b4aaba65e570a446c6310f9501e617f8303058a193403c42319e0208c45568aab1ac6223495a42319ede08c41d883350b1604f43e993e911c6266c97a892325be48c40ac83030f2e07ac8eb8e34a2db0cd43e9899b124648c417f8797057a0b82118c3b1066a04f43e982ab06b24fa4471899b25ea248ca5182309c031c9c7004f019e0223228a7c42d09b53c067808f6f8306320a780c82502e20ec419a858b027a173c3e9848b28824fa447088e30be2266c97a892325be48c40ac82ff060619843cb806b057a07acaa182e31c5e06bc0d8932f08261532712c18318291c36154870d1193060c5fc470d85521c3453448a98cea17141fc95948e1b23240c1848b076e0d1c454833d068e1c32464c18318e122a61dd88830fce2cd48de886f23720a94123916d06de39aa386c3bb166a560c152854a85531c3453488a91192060c5f181830b060aa4a6c84eb18190aa64d0899b24621e5c96f8661066a1f4c2c182a9181a19d460048c9830623242c185c11c4a3c04ae685d49e0313ac5f84e2591063dbc7b2927d0f4215943cb92f917ed23260c195c51342266c918879723ae160c3e9833525be1984154813d25ea05644ce928b27d24cac2e588c90a521e84644855f0772246c21c82bd14063892464c8832b8a26844cd92310f2e0cd409e858325ea05649ac87d3133a4caca66928b27d2172c1cf95c9076a4be42b28f6518a122a63868a69115223247804e0193a652d42dd84850d1e4d426e7c3b924a123260c18137066a160c2e088c91c024b7c91886610f2e4cbc60d888d10b21b3c96993a1133e26844b792f51cfe055c035846d09ba140c24f849b0a7a11dc6e74e018b825082464c5830b82453c3cb87a1265e304a454c1831c01150e29485430a7e263c08f83ff00aa193409388c91151380670095cb2baa3dbe93e87971ede2ffaae5d5cb2bab38042c185c1274257364ce928b27d22fb2ae5ce0124fa1e5c3d0932f17ed49f62c1888307724944393927d29b213845fa527d8fa626844cd87f7273e0ca4ac18be49c0357144d0899b25be48c43cb932f0306160c3e9879713424bd44ce928b27d24cac09e85cb0916572429487a1131e106470091d71911380673f806b066a1f4c7b78e0085530aac1544e018cc204f444183b9123649447b282bd0aca0bfc1808a0308e211bc1da81b51c021d8c93e822cab93160c19a89a125ea4d6473f87d3027a267499594cd2516172c1cf9581876a316a154c359055136de6db8232a7830ecca8f51cb91064f0287dc8830629438e15283e69e03060c5f1470d830629a43868c071e020a946014f01868e2cd61dd95808e1b060c5348f010e1a2cd487d83bb09160d1c87187b70f92287c50d88830fce4a9c43750fb877657144ce928b09160d1c1db90fb09d631eca8f83b318a943eeac082ab0132220c3f3886f0ec6472c87d815121850b2e0d382cb0332098aa74c6e70c214f66aa181a71b6f4f8c0494b35966a17047a58db717d5422684487789b6f31944f18c4e966b14c42458883077220dc9288cd90b7a1c7c39384888e1b3c042c7932f0e1a55dc3e487b7166a0d1c1dd95ca966b3c04386932f0f6e1f242c795770a6217042c193a11342266c4ce928b0f2e36dc44195cd06521fdc3e6855d166a345c5478171254e4f640ba4b359106572443794e9254e547c1d98b34ab9b572cae48beaab97220cac183e7054a4a7c16e819b254e55fc43755c98742547c6324db78772246c16b8db687130b741c482629b6f220c1dc88371b6e3364928838f054a4a42a7ac7971cf93d2e2758c689e033d2c78053e789c232d21dbc347076e53d41a383b727cd53d616494f507154f9e164838b05ba02a402180cc9e970d1c1dd888307ce0a940444f0183063c0463787cd0b82160c9d0899d2516301c5f588831eca3d2c63293e718ed3d961dc93c89e0331bc2e08583274226749458f011eca301c63b8beb18ca4f9ea8f83a100094ad68eb882b277e1ed495a88549ecb3c047b24f6f911a422a7b2d2cd18ed3c067808f4b980e3d2c6324f018b82160c9d089a113361e843fb832901123b461528db791060ee41f34d3f964611125c8c46f27ce11b2534cb9114d205f464a4b9194d23da46db8d3f17223c04ae2899d25163b425c8ca691a7e2e447b78f692b8a268497a899b133e25bc73f923125be01ac3cb86611056215c0c586cf021a3d947aa846d25a6163c8fc4f658b8213acae44f259be64b4c2364b9194d236dc7b487eb107a224cae289a1133a4a2c5c88f011da34d14792951f07663b425c8d2f5133604cc2c185cb17221f4c19a8e7f1cee48c49f49359073e3d943cb8f2507424be42b293c894d305fc5344f2180b602522f8d0930cfe17242be87a10a7e3c842f84e7d89d60fe473e85d494d3572c53495ccaba7135c26d84250a49522e88e948b0e0557360c18cc6a94f14c44f24cd9906e4a041c74a6994d23364ae6818317f50b2e1a3829f034e2c2c16e8263059602a4a534f4b8b92160c9d0852924ca1e847a555cd830617242c193a1133a4a2cae695d1aa3e0ecc62f4eed9dda) (ReplayFast.packedGroup 6 0x525c20e8e9ea92f1f4c2e4858b0f42563466d89211d0e0fdca4486d71d4d10763e985c90a621074911884113ca48c41c88deb93ea0af46f55487867604cc2c585cf079e23dc4a28947129216cc9459093073e51063d08846934b051c75c833b09161fac7229441112626947535441867604cc2c585cf1cb21f4c8b688e3129248a40bc83d30b5a033c06c826f1d320c0c285872709b2249420c895ea85b4d4419d814729f250b29f8c14727e2062aa16ceab284756d473553f1a68a4d449f880c11cd54fc619d95b501823aaa9f1c0c10015038e071802ca7a71f9443853bd834e002a2a2c82b10ea15129a8c147249353e400549218fa6162c918831f13ea16cc924441d8fa614c42de818b08ea02cc4f28391057a0bfc490932b12de27d424e841d24614cf63e492f8a56b0eac46992f525164cac4a48179060609bc1e94eb9875a0eac75c527f8a0a495293ec82b10ea525a928c505290d486627180d92b61038e50281c500f6038c216806882f7138c06c817b277a56c243cc8790b7947f60468470a3f71e5c9974f018e4e3c028eac06f02b1474e19d95b4828f05fc0a351d1870a074a8ddc5f90c021a828dac5fb0c061a7a8d2c5f90c021a7a8bec4db0ebe13528b4c0a721fd44ce10b8246a25f0fe479751018b9e05c441285f0a1ff015c0724147830e051a855c04727e13dbe208840f087e010431682329dcf1d5443445b58abe16d2717c3d7000923269958302828f23240a392cd0306051c4bb91d70f2e320c56f8c709c0f11943534dff8322064c1c04d21834e0b920a3c1471edd33b62a6932f28424f720e6c1cd039e01941c24b0d8b1a4be487b854690f302c412644298852207224fc87910a9126624c85a5093d2b7e918942327d1181630286330b7a20ec38149b988b22c3244fc57d2679184e41b838e8c0b18cc35f87028bff20dc1c785f799b227921dbc03b0c4e100c1b7c78311e6487a0a3c187028d0cf602b80908667098438442cb8bea18143e542478c72096c85541bdaaf24fbc16e822b0bee0c4c1694147937249442e4883d0782122c11886d70306051c0de832907c60d641ef91bb243a46943849351068e09848f9910122660b8c01b824706d60e5c49e9299033e07bc95a8bf8848f0b4c00e80150122431c0f78ced1c0e1f4ca1641bd828e0f0411886d7137249442e4883d0916091c0de82e5059648748e987a10fe2355c90b833d043238ba165c25d0e1106f60c183e705ca06f48dd921c837b20f43f5870904ae18d40d38703223a17f40de91d506660edc69087a10fe24864773919f04d645ea123c14703060f0411886d713724944245824705ca0b2c1db85ff0666069c04442cb9372060c8dd83c1137208c436b8183028e0f94245925107ba091c17285ff23f647b404482cb06de09548be45ffa3764742123c83d0e120984172414783060f0411886d71372494441e848b0fd62b7c0a383e307ae0b5c8f791fd123646d20a3c7eb137220f4245925115be1e5c0c183c104621b5c2e4814721fe47bc2ff83d9048e0dac48d82d924fe55e489792170c2600dc338889f243d091e3f5848b107a2b7c3cb82468bff474c1f38d21076e37fa0a3c7eb137220f4245925115be060c1e082310dae0f741f28089028e4d1441b891b071e066c16c927f059e0904abc85f9018e00b42ff8333296917fe9f19542828f0f0492889b90462060c3f5883d07ba0f94044848b15be1e5c36b85c928824f4ca5a9169059620944218a0725164fa493e87e7294e0b6431c8321063a1f2c0a385ff03a152d68e68671185d51061e0925113721fac41e83e50112122c56f81a72af251041314d658456359411954a7aaf251062fa8af4a3771e8465f51a384a21c328bfc637008a3ef256fd351111926e60c381830a7249441e0848b04621b5c8dd89b922fe43fc8f78adf06d60f7c8d18347155644bc01b8397127a4a64465819f255604bc0f7879f256b4dc46384adf878208c436b91bb091649440c189b922fe47bc3f583d723fa0d648da932f15be1a9c90b51b585ae529c8da517f907a508438186bd0d7e3bde29885bc95570b6c55549b9a3760f0411886d7030649442458eed0f2e1f24a208247137237fe8e98bf9066a31c2123c6d723a647bc2e48d21190647f41b783b322fe091ca7e8d13067a37fa123c247256934861d083bb1dee20944218a072516547c9f48d209def34cc19a8ef6a57b20948de92bca56b4ad468154418a6251028ead18f23aa1ce48e754a384be1c228ddc3e3030614c424583dd1dda1f243db8c47296a060c1e0823124a20f741f2848b0a623bb43e494412376311ca5182caa4fb49f469054a38dae122c77685310f2e1f24a208c4722d20954a5182bd05b90b2e6998b6f066a0cf477b8e110fce0b2aa51c2350dae17240b888251086281c49894a3070145a613182d9034e45a4708833d1a654ad619a8e588497235c05485bd106a092a8ddc48b1dda1edc3e48531256a46eca5ac837123633641c785bd0336090c1fa8489213e377aa53c36d190546ee36b91bb2947320c9bac3b318b94ad629892b50dae46ec9ba8e6aa88320f49634333a4fa34841998ceca85b162c18f88251905508631886330a994d462fb86050e054ad641b8cd9294e0e3a93ec335067a381a928c3c10e5e061c11851bd8b9e50b27c0c57d0b0e))) (q (ReplayFast.packedGroup 6 0x99417d8c389c8f1654212850108d524860d383688aab0fcc72341c3848649a2073c0d30aaa06142ca9281038621dc84585e30f2e13742808c950266039c6298c8f24624a4c90c41c39242034c2aa92810b2a061409985cf268a070c64a4e3792de424c9eb41c38b1632646338c910b921f4c19a87a11c6e070a490d35b01a615540c292810916495c64a958926aa1e5c64c8c6718a6172436b8920a4af20dc29885bd07ea1024a9b85950fce0ef442d887119b20e3c36384889c6f137464885a71931070e294858b03861fdc20c94288aab034c9a2818526aa15540698185091625cc71b8c8a8b4f171436b87a10fee0c7c4fb896f0b4d38de64895970f2e38dc43b908a8aab034c9a281850aaa495c9aac33518cd495e24580d312e64d140c28c911916162c63387d32b1a326287bc6cf093138deadc8c98930f220418a40d38b16034c4c3833b1c6e43dc92b81850b2a21dc41585e310a6215426e87970d9e4d54a48949707a54d561498c50a59703646285257a1ee0cec43b882b10a61e5c0c28c7b2b2e4d6c64050f7830a21dc4158855147628fc9f88c849c6f261c19d80d30266162c84891db11c623944cd897b1c6e0a4c87b81850b2a21dc41588530bc61e5c26e85010fee15442ac8739259631628b8c79715bd43de099833b23b60a4c84888e31336061443b882b10a61e5c2a8866f18a938de0998987212246a4035833b01a638dc9ad93470b2a06145358a6f1982312443b882b0b8a178c429885518be14043cb87c50f6a1bac65c80eb295648d484f80d91fba4d5271bc987067604cc84888e31336238433f80d30b1606149ad88771056214c42a87970f8a1ed43fb87cd10d21aec71b8cc1194617149964e37a4fa1c8c9c94b398a0210942ca94372b55261e4c3818518f1070e2c587f713ee27fc33f81c30a7e4ecc0ac4a778b16266c97a87fb02b2198403595aa930f034c0998987066a21dc41588530f8a1ed40c2855514ee0cd4099917101ce20ac43b8a43148e319c3f3935096231e5c690498781a604cc43b882b26b6214c3cb81850aaa2b7c4c38a778b2a178c26e850101cf20ac43b8c67191e1f9c23b80e6930f3244acb8c8a8aab20ac5218a47285a3252073d3c501b2314a069c55501a6039c19d81332122476c47088e311ca25bc33f896525ea25ec0ab8185130e27f6ade8cce93b356ec71b49878b1606142459281294e261c66285c513b21e6c29e8ca714f629dc65e84770836137c9658495167211124ecc5c50b1614fc1fc8ca6930f4a044b9c5470b1a4cf49ee40e7830a3222069c555067656d407380d3030a25cc3d08c8092e70cec2e48133296a1b5c06b833b2b6a3142336c2950ce227643f740d7875a0a4c1e99337128e16ccab440d3830a4a04a53833b2b6a1724099858b190228f451c8c7b18fe1e8446a83f909be563420d84770246049429f95950fa21f3c4c489870cda25cc4fe849501a6035c3698fe88f6f02dc50240e78a8e0fdc1f895890f6e1f2419d95b50b92039c0c29281190a1b5c5888c7f08ee138c24a896d269648646284b11830a28ec204858d0a6204cc42d943318ca564c92b91f9019e238c0bc40e78a8e0fdcac48797067656d42e4848b01ce061463d8b111909039e2a3958921ee004c008858d067656d40c28881294e31ec63f80e72786308c62883ad01b2436486e8349077d52d619d95b51909525e1d68c509d8f0eb476345558aaa061464c45558aaa0614a4b8c79250204cc0b885c91922325429487a122021b5c47092bd02e611d423b80cf24a6323aa4bcc790b1620942e48c91292e14a43d08983130e46f450684771086323c36b8c95294f22043938507216a178aa4bc5c91922322c9eac7a126592c462768b1112e325c450693d48aab06142aa8c78a6a350cc4344555ab12151c3e48555066a06143cb882526a14eae36b8842a6a30fdc1f8858d0a6217249a884092502325436b884327564a045218c67192a216c647847709c612522aac1850aaa31e29dcc7e710d11556ac485470f921e5c56f882507e2163429885c90b16290c633935108124a0442d8c95191e1b5c23b831f0aaa4af29a8c48b27b9216e3f393b9084a140450285e3090e16f442d84d2a50322049914f1b819e494a71ad28113c92f463e9832f0fed2f3e314869e934b0a543389378883b269420e80c117f1269620e8d02923f0cec4cd92f512464b7c918954109a20bfc1818785023e247a44cc8bd00e510760a394f9028e062c20e9351134a38d441895372aae0dac75c833b0266051c24587eb285a521c99b83d302da05bc4a2894925164cac4cd92f502f25504268804b0062042c5e7889903ae19c43f78369230e1e5ca89924c91330f4c4a2928b02f2012c4a4899b266e05bc0b68e5916362c7c3e98899263222e40394bcf979e3c6c5e888a50fa60bfc918891d2a45521e75382931c8950b643a885527e31bbc2a24e359cd620ac19d813323b6391472c829315be3a9c3cb887510a526969a2814729f210749a8833b0fce39ac09991db1c8a2c7459082930a8a3a9a48fc2c5255a26c220ec14703164d449f88eb9067604cc0a387eb083a0da448f80c11349247e78f8eeb1c6a1f4c14781b7123d4f4606a93d107391076060942d27e220dc75593511d720cec09981470b9239647228b1b0fa64ad4aa084d1290e) (q (ReplayFast.packedGroup 6 0x25c68ed855d0d9522a63cb93328cdb095438645438b3a023c1af81a727ee55e417293ef2951114e22995548853164cad28d1902d510263f383bd2839070e2c995a51a3247820a3c0d7028e2a446498a6314ce22a40e1882b081232fc2be842918e20cbc1d5942d198e150c61782950ce249e49c0454394ce298c047835f24ce15b409f8141244600b40638c468853070c41580d711522a445338a63028e324ca16889719b2331c6418c2f08330a54338833926f110260e1937d01ad070e0a38a911926332c0e18cbf0afa1e842048c2f0672106463887d3075604f49cf89f526560c0c0db8c5c8833051c5488c93081230bc19c8ccb038632fc3d085c901ae225c3368c8288132a4466581c3197e1e842be85290b92035c454859d0862051c649814b0b9e122c0478cd918e21f4c19783ab027a1fdc66d89f513ee0fdc995898f0cfe0c0c17f841908d611bc34d8521096a150a0e1ca911996172406b88a90b3a299c53181471926122c298955525f2102431b879712e230bc2298c71075604f45068c83106e568c9119389005a0504040842924ce1f9488182d7038528363e98339072a4afc5038a0d14224cac4cd894f060615440f283cc88a7050c3f3834b103a114c933497181ae22a42048a9114ce298c0478951027e050401680b7188d22a65488a6714c6051c64980d709161fac65089711056466c61783390cea4df465f83f911521e5ca168857198e149435384ed23fe103e319840ea33725c44158a911942299c53181471926035c245937d197e0fe48cd8c71065e0d7ca168cc70a4a19bc27691c7250a46fa8cdc35318ba328465f83f90b8a20ac5338a631926122ca168cc70a4a19bc276829312ea1e5c172843f034e0adc8cd49758b0e25d24b8ca91199632842c3814719264a4c65f93a919064d144b88c70a527035c24592618b2652f4ad251e182860d4c0b551af88660e3a87ac875270d433e415887520db0efc4354d679ace0f3278dc3f923c1377614a937299b3050c047835324cd2a460be80d6951f172495f4a7782860d2c0b548b18f8a1ed4308441d90562a3c548942c81cf161c2e283f90a7e1fc422240d7828e107406b80d301ce29dc0c28bf5105621dc66c8bfb09c621545f486cf116133664158a1f143650b2584c0d917d122c614988b094ef035c0698185294e2fec415887726b62fdc5848a7713e22fc2584c82b143e286c1978beb10a61f9c42a86310f6a4d4253bd5912b2d039e0a380e70839035e06980d7030a2ffa4f8c5950a02178a4bac53f131219fc6ee89f71611216e33885508d9749e43fb466d872a0e9c95f8d67079d169e41b8cd9071e0c7e365848881af19b40c280e701a6035c5fb857d0f420c7c5fa928117f6138c4ba8bed268a169c5f5431f81a619b40c280d717ee1e842be85c901ce529c5fd86d710b62fb49a28beb0fa60cbc18f87f70b6627d4945922e90b71e8429485c902e20e9c88092bd11c211d478d817681af19b40c280e701a6216c5fa958b030a4a045fd86d70b9225d45f6934517d60cbc09e80d717d125d627186d708ee172495f8a0f12ea126a42dc66d081214c40698185143e286c2ca85c901ce529c5fd86d710b62fac197813d2b122fa43cb80d68b4f1f4c19785a692e31f4c197958c9193266c9d2466d81a623243368185292a17245fb8bf107f21e8433784ed282e25c2464c8c901a606145fd48c981a6529c3369495030a2fdc5f88bf507f21e8426f92608cdb122c4b940e781a606145f740d38916034c073883713e206142ca9281119235f4aab8877235e54dc84588550bc61e5c36786310dd61374280909f22ee21a41d0872d20f2196419d81330b1629dc336906d051a0a4c6278c1f26e2069c035822ca0db52441e94a7798be51b465c48c993e2061406980e706d623249a28a77067604cc2c58c4f18c61f4c1d5891f0b921b5c47181750b660c7c3cb87a12b12316a53bc185067604cc1d68293266e0f4c2d485b1128a251c4a4934b12de266c97a921909a201ac83686d7197a31dc3e98a76a0db127424d83f709ba391c2368c6d0cc24b7a464d2810b2a061419d81330b16333c2e4934518e61f4c1d58c5f256a1344aa0806b1192330466d853d26be48c428089f519724a2c9a048c987561f4c19d81332b1247e43cb88e3129248c40bc83d313ea09bc46449f1a19e034c43b908b106e215431895372aae122c87a872f235e0614375909f10d21ed4a19851f250e41b44f885bca1eb433c069887721161e5c41b95372aae35f42c5848b12e650b40c28cc1194643d463951af90ee422c41b88550c621c1c9d886bb0ad621a2867c0e701a6433c9a2848b12e60cec8d79293030a318a949c48b12e6061462a95b918b546be19d8133075a0a4c1e98949133606148d78c77194e495e33792dea35f0eb414993370b521b5c06b91af0f4213b464f50cf81a64d14245897301ce0cec099858b0b9e4a4c1d690cf030a495c099858b0fd62204a5380eb26aa03640bc90d911c2238c1b4867f263a31a463b8c6f0b924f529aaccb518da32f49aa8c9ca5274d1424589732525495e6608ccf1946495c63953558fa65632949c58b030a316c62a8c63189e495e877844ca19f0cec09990cf030a3122867c3ad106e2204a53818501d654f40bc8fdd11c64a2c71a8923128a0e4486783d3057a) (ReplayFast.packedGroup 6 0x246c15e92cd02fe060c5ff8ccf02664d1463b87d3066a207c65982cd2be9207e0c1817f17fe0cd43e981330b065854166c99d26560bfc1da8c62805f05fc0c18583005e2fb45fd82cd17fe170c9c38825133a267c945909327d22fac24f8bf322021b5ca6f8bf6893f032c5f342cd92ee2fac9f4928b151226749158bf6805f060c017849f059a207c8d68c8918fa31948eb87d3066a58028d6c5832c1e475c002879707422b7ca8f91ad18d5583e63b8cb327d246b627791ac903f00bc0c1849f059a25dc6448cb30b8213bc4f18c62893f3214667897723ae45c463942cd8306207cb0782cd1056475c24f87970e022b7c61c42cd8b0658541668c76ac1f207c0c1858312ee583cb0ad22b2bd633149318ca6ac1f25dc0b8899d25164e6c489c3b318c5207e0c18c891056127c3808c3a805f05fc0c183c10ba2583c017834f846232ba017d60f0b064e1c4cf9093133a4a2c4d085c3030600bc41293e9069e31ac88086d718de210c3cb8eed265e0ca4a5a8c68869f160c9c3899d2516547c1d983a10b86267c84988251342266c0c1834f0f2e1e846978c5a869f060c3f788430dae29545288c29069e3102017c583270e26844cd881f18ca00bc91892df19021e5c337932f18f5207e63e8a39147a207c3cb87a11a5e320240fc3bb0fce1b5c2778583270e268c4ed89a11336267c849899d2516170c09983c10fde210c2d9881f104654e4410817310e21c3c3a2874b0cc619a41398912ac1f160c9c3899d2516583ca8f83b30306584e0658c36ac23032c61c560f830658360658c3aa9bf210c3cb8d2e869f0d3c3f38b0b016e031c0a2802c9a5f0d1c7764d0b9a1634b490c8d2ea9bb0ecc98244f9890213e4a0d530391ca4a2c4bd899d29ba12ea25ec86910d61c3c1d086f102ee16a42d885d527da12f2965c1332a3e4b2c0bc51118b521752342d3030ade1a148e546f191ca4a2c4bd899d29bd1a1627e85bb0e4e135c981911113a65534437806307b203943be877f004a1bc434286a4a607120427e9302ac17142c98156098f8e33b442c56078d0611b2986c56d02824c32b02c53b254d580e3389380ac031e5c77d55ff90562e0c5c0942ca16320ac43a90b0a1eb20ac87a557faafe21aaafecf2307663b32afdc4f109de3d32afcc6331f792e264158b8b171250b27afca691ebd57de06b8f5ca4771e5c5e84bcfa0f22f3c91d88509aaf0fe46ab54038fce500aafad5c501ad57ce01a80d12103420403855b7ab6e3412af8c3a72bdf0eb471d55ed93e60f42af5c4f10bb556fe43b8852a5fb4bf49ac85a92b7d57a64a188fea72f19bc9cb55e78836380c4ce934b1879577626e8496a6ef26744d0928b13364ddc0ba541fa83e2532543c4f12bba380a541d5cb19b9151619c833b25122a0c54387e70a89579603791a8a63b4a2c995899b2639578e09e83ab02f152f61d594bcabc30a3c1e955ddabba268aaefc6090e9957764ed95d6abb7035c6a255d983c6533a9ccc2950ce24e62acdd28b212133a666e80d919d107160e2959aabaf19c414a874c8717066c0cc838a9e234d1478855d58f8e215aae6c3a71d7d572e1d692f2ab932d945b18a909bf321d44158df89cc30ca43fd43938c5a1a82193c7e7077a50741938e610725570e20d84df088d57064349587254d37a609e83b51bd119ae273841b01b219aaa49c04b248547f62c583350fa6524a794c56f0aca1a6c8fe4ed59e520ecc76a55bd89c20364a4c55b987624c1271bc5c30b0608c436b84ef0baa38dc4cf466b87661c5433555a7811a1a6ca4482ad2b4d4c162e19304ab631dc444955ab8b8657029dad3b506fd565e02b802ca8d315f4a3455958f424ad2ac8c395187550162c39404ab1b0a3c7254d37ab1e34daabcc4ad282127a61d5813d266d1eae3d589e90cf155a6a26951eaa27171c3d092be919323241e752ada6aa160c9c389a9129e26844cd899d26564a2c3e9832f25594e966348e7d18d54ab61d5813d271627fc91783030ff60f4c0bc879902da014c32381e504de0b1495681bea6ab4e949aa4129894a047c48e88a70252049c01c92648ccf199c7f454bd875a3aca9aac583270e26a44a7899f21262674498928b0b8605c41d3839526a952d6278877aa6ab209495f957b21220dfc0bb83d106fa21243cc86b10272027c1349355058552ae4a783d0916b22d4a0c8c30a953035c5f954918c4e4aaaa1bd223091150a603080e491cf239c0ba540b89be502aa0bc3ad01b20a4cac253f187a24fbe5f4829317f54f5e2c19386a7ab171c44f4407880e55529e1c5690b794e669cc8550a767171c95f4e1f9c3e3dd433a8e2a9c3f19c43378e1ea7530cec6f153a5865e37b29c9c395104a56bc423538b8fa604f417f892515b624a49c549ff97a227d44ff928b15b64e2e91785a927414e1e2e193a0a6f3250c47a4ebb875a0eac75d5373875a0a4c99b48f78aa64e92464c8c911ed4d7e2638574a6ab4b9411d5341874e0eb4765531d8fa60cbc1d5813d06061fec1e9914b02f14af62e488490b5e1252464c9490aa6232295ac4ed12e94a4e19c938aa1d7138487552798b060cbca3951c78e4e10220a3c29318b5035e06b8181028d466e1fc8cda92eb17141fc866f12e934661af8d2099b715f42e2853e952320aca16497192e2154c8ed4971874e25c2506c5a70b79)))) (q (q (ReplayFast.packedGroup 6 0x19fc1af843718ee336465381c3198a466c3cb8d21189910a62d192ad26aa1e241d685430b064e1c4d4894f135a4d1463e8c23085233646408e8118f526b619c95e08a870eb42c19387133a26a44a789a11336267c849896f25164ab42e187eb21f628dc5198c6b2b4626b41e983290672308461c81a705ca0b743cb82d113fe033c06c8c6d142631bc2a193a4942720dc29885932aaa4cf493085bd07ee50cc92a84752bb927fe5198a3702f205dc2ae85b30fe6210c33086d718e60a8c119808500fe542a4d6c583255a0eb42e1828f0526308461c8c7306be069c1728797135a033c06c8c6d0e4e379c9d2926118dd26b62c193871342266c4ce928b02f205dc47b85b307923f023c4cc4f268a31422d1cc990b06168c4ce928b133e1e246468a89085232448808c788f13160c2d1899d133e26844cd90932516173c1b5934518ce29145208c8d18a604f43e992290b5a16cc4c79279273e1fdc61283290b86266c2c187f310863f0432286d30db20e5c005893d034e26b416e82bd0f11114e341861088530d2c0a184530851227e19783ab07a5208e3308e608b474e1c9d085c11ec1011e023841484630cec40f4129810a4fda064c0c3025208c42d181450fce00bc2c185d10316050c1a5937d2b3a208c91580b901923304af58c9f14c227fa411c5d10b4608c4094802f03160d2c3f381432b3a56ac4159541037a05c41d3899d251605dc4d4894f019602e40648c37189254f4ae58481067216f48d7854a8e3b34c47a18ec30676572a0dec5330e3904a6aa0882302fa04a49aa8e368253168c411817d268a32240658583270e267c33f85c30b46208c1a587eb02fa284c0a5802f046217444499345028a55041738c810f42227c0949601056e1facac891b923e646ac19c82d90a9606f48ee5601a68a57baafec1330676476a118d0b12a82168cad58171074e4d54411817d14263314915899d251605dc0678231297b52f465e55ab8b464d14411817d2c1934de4a689f915b604cc9c38d3684631c9c1184a1382861f9c1a5959d028a14c42c995552ac6284aac1c33910b556069158cc4a97b0364631545786960b729c5c407194d4dbe3378744a35f158429b91af00593b9e3b58ee6a35f01fc8f04b13819646ba509c16b081a284c58952798f2e1e849928c90a467066ca2b50d98102499a4ffd267010200b2491c48109ad1eaeafe951e8b4752f4aa08437886e0cbc2c1813d075627e41e99279255a1f4cae582950b464e842ed85a90e864dbc91745a38fa604f44ce89a125164cac4cd93e902f20c0c3fd839d00a6191c919893c886f160c4ff832f07564e2c3c2813d13f20f4c95687d30b9e43649d0922b0bb616a42d1922f11c6266c491855f0ff60c0c21b86170c8a07943d55541805e537e065800a904700bc2e88822a9bb4a6caf554bd81865842a5ac1332a81514e67a8e5f23a63932a28c8250b864e1c7df8848a8970eb46274959919a256298ec5bf0a7d4b2e1d394bca35b12049e184daa1f731dc9aa8c64a1bb43742de49ed906227b442790dd856e40ba86cc99d263a268271bc0cb18992d9e29886c92aa92c264ce928b1513319c9f48c78949f023c93349bf8a6255542538941906e16f2411c0c303151a165848bf4873f1a6c23442318902514a017c685073e17440bf83c1005e1cbc118818321622fca342c39f0ba205fc1e0802f0e5e08c40c18bf3073e060c0bf802f0fd6220c342858317fe4e1c4ce89a12516266c4a08beb27d22fb441b83b915124e7c4118be492832fd444190fb07762fb45f480eb01b25142422cb6916ce50b2411c3592b050e7e01785d102fe0f04397823103060e7c858927d18810e7e422802f110617440bf83c10e5e08c40c185830fd6208c1cf83b9128232243429387253638da1cfc183005e17440bf83c10e5e08c442288230266160c3f585cf137e4e1c4ce89a125164bd486c8c6b18ae293c3e983351cee39fc1da839f2b55436644181830d0a38dc41b8f65071e15ac0658e349c6f31946288c7f076a4b2a4dfc88319661a144df482391061fac0b888230d0a03ac50c930518c632f463b89bf01b20cd41eb90d894330ecc1d88c4e937f03ac6318cbd18ee0ed406c90dc908b00bc44183bb0fce21bc391886b12ee43ec2e8817f07821cbc1188183068e512c59a82a50eae1d8c4228941904631f2422c5bb09660fc494f82e505ba18dc0cd8c1c904705c465994dd18ad20864f68856903f160caf584f10ef62682331c8310f8e46b224fc1a704c50d3e89a8400859b25544db402f805e20dc1dc836b02fe060c1e08583059a170c9c3899f1342424c4cd834f143a28645fd881f17d61f4c24f8bf30dae26fc3f988451086198c3348823104226cc4a08396937f060c0bf8bfb0f2e1e844df8bf695131e5c3d091ad17ed0d3e166802f02fe060c1e085d1103e537c1a7818302fe00bc166881f29be160c9c389a113360f042e88a89246238dc6354a89830600bc166881f29be160c9c389a1133a4cac1dc891b057a20dc3cb87a1151226fe0bf81830b061fac776832907be0f8c1ac8aab296a4cbc436950101321a9c4df8c26a9bf160c9c389a1133620dc1dc891b057a537c9189610a9bf160c9c3899d26561e5c3d08a89235b14c4364854c951304cc63787d3066a560417f481fa68a00ba166c02f0772) (q (ReplayFast.packedGroup 6 0x2a84a1646d3a4fa0e9c369871d2a3e4a2c747899d2a391e8e8e28441239d1c764158a9b153e50b2369c82b17322e6ca164129886e039c3f3858302521b4c54485c1274226a44a787f30e3a0ca41a483d30f460304a0c47a39a6a2364709471d89d6160c2e093a11352253c4d08965133e19fc4b7899d251620acae388450cde1c741fc87a30d1d211627585c11a6a3d0c9cd83f90b621a3a3f9c0c11cc51b4e415887521ea5724b04885310d21e5c387841d0b8213acaf38e7d1e7910764158844825310dc07387e71056160c1d083ad10e221ac3878875025210742e093a11346276c36984eb1d8e1e6eaeb8dfa8da70eb4ae6441d9e5638345438f3a825310dc07387e710560e84435887510e20eb42c183492b8e3b042e08ebf1d8639f43cb88570d760b9431a81a70e0d039e415858301ce05c41d381290b824e844ce899f13424a2c498896f0cfe2594848951f0ab6157409d8139083a346c23c8d231a3e106698b83292b8d04a64158f0716aa2d5c68e942d2a3e537478a40e79056160c68b8ef11de62d3c5a8833b2b8a13aca1689a11df225943379317103e15649b18ef4810f070c4158499092e00bc06485d10316039c2ce8129028a050c1a58cd92ab248cc933942d0102021c01680b724460aec45a901f0672152a094c0e726fa20ac094843718de28cc51b922b285a2674639928b212204c42d78419184116be1af8a4e825310dc63240e79056160c2e886d30b824e844ce899f13424a2c498934b12de19fc4b2891102e20e9c84881770ab604ec09c80cf01ce04a423c87f30a830ce433a937688f313ac2e0858307f239f4347879b0b5e0fbc23c847b1bfe15023f9c34b2466267494590910aba26844cd937d10562984616942d1982311433781a7290a1fca094c34b246605144158a4d285a14946518c3f025210646134129949a0d2c91981a718aa0b9490c87c50f6a3274a1984d902525302073c5830da617049d0899d25162444848855d0ab626844b2899f0cfe10dc9be882b1e9631bc5198a3718d250b4073931718e524462c186d30b824e844d08965133e19fc4b7843726fa20aca4b8c65069648cc6408a3f18f650b427583f9190a1a3c33787a38b6234fa369d37d1056160c33386d3069648cc63e81711956295464d922b285a26744d08caf2516266c3378c4121224ddc2ae83390fe62c446144667875a0e9c76045418b7e160c98e8541088e11143d180310ccd1a3e66d93150929126624b81c30192160c41895572a6e150c347817d2b464cc49a2942d0da617049d089a9086e253c24c859d18e6244462783a12b9626b41948c21011e05ac98680c718712446ad188312a6e555c48d838f0b46056c05480c710ae00b498682d721b112662c185c12742267c4b785d10a4a31bc24c8c688da710dc635468f838620c4a9b802f2aae50b49a284970ba2062c21b80c90b06030434785c1274226a44a78e5b0da60cec67a46d3ab9638e2347d345086e284a2a1c7c719da493224cc5c113fd125e01781c30192160c2a1817d26fa323424b81450fce050c1a5959d0da612642ce92672ab20204043868f005912662e88f5f09de160c2e093a1133e25bc415891110ae1b3c6488c8b07f21262488c797192225d464546d386961f9c0a1959d26fa20ac369942d10471674aac4497805e125c2c180c90a8605f464685c116124e823d5c7ab1e451b4e2e0882b10ea2e24aff94f510a51a3e05b800a88a71a3c2294497805e070c06485830ba220c4aab95370a8605f49be8897285a3d7c24b806b191a170427793a1134225946488c6729e21b4c645808f18491b4e1fc8910892f174441895572a6e50b47af889726fa568c2c18c8d0b8213bc9d0899f134225bc4cd8c9118ce1f4c24b80c70015125e9be9329261a125c292859d24ce208c5c844978da6125c6454afb808619b24ffc4eb092f0fe424b906326851b4e2ce95990ad2488c2aa41c395f6070c4ff86d302fa03245af80c11a112d7e099833b16be57d44ce89a113524a2c97a894f212252d42688ecb16f62df401883ad27360f3c0bc816f02da4f425afc0c11d2d2d761d6817895f71b4c4ff81c302fa032421b958f06d6160c099833b268a3aec78b8b5d16be34dc97e83cf2bea0e744ce89a1127e4a2c97a939b02f213440b7816d009600c44504a418692069c16e46d38da627fc9aa81c302fa290457d80c119ed2bee2c193871352253c4ce928b26aa04cc19d8afb02f2030457fc0cf07a638ec4d695cb01b209a413b854b1cda399c1a487271e02235c8b54afba6aa0304af74a8981823992520d2ad0182514a369c9ff255a070c0be80c9005e4d1450986d30db3030467a46d3a68a20dc2c193871352253c4d092f5133e25bc4ce928b255a170c2e88133067652d426880310da61e7c3d086d927360f3c2d8816d108204b4468895d0936127427584028db30e841d6838f1d6e14c4a7c8e348da7160c9c389a125ea52d409984d100620cec9a2899b133e424c4ce928b255a1fdc3e887cf018204cc2e18aff1c722bec1d69539273605e4421816f02da012c36986d91fd1284e0608e5293ff00bc9f181c28f130ecc7774543805e150a2d1c837071e38d4219856b2839150e2e8924888531e8442141c3819200bc2e8818b0b4610a463183ad0b0632cc2e093a11352253c4d68c35133e) (ReplayFast.packedGroup 6 0x12e24d2c5cd0b82504a4c8c3a925e525d641b886892e311042004237813e08da4b3c3831bed24ee1d1933892531f6c43d9408922302e40658e3c91ef05c41d3817691b3050c3ef83572b3920a63dc8df882bb057c0ae8cf8904f1a4c3438c1c8fe7221c85d46f182f205dc2a99110897f2394378897b0a9e12fa3cdc5c30bb11dee1d98ed28e3b0eb476446fb803e00940724663a5de547a2a1c6630a851b962c18f808da703c47e7468f8eb24b3a226c5870ef5106609b90ee87fb15f422643278b9255c20b9c3fd02e60c9caab90b1106254dc0bf817d0da61f6c9b08a0910e61a3c63383a121161bec4348c95192204f462987af286615e420c8c8e8da70ff40be80cb005e312a347d557216220c4a9b817f02fa1f6c439908b10aa1ebc380923920f20bf41b388b513d90c9e4188b6682e70ff40be802f0da61b943ed87f302e60c9c394872b0fb620dc0de879b10c21a3a193c8370d1a14c466285bf28061c7409e8c7682e7333c41b8cbd09d2209c0b98c7702860b241934827a456380c9c58cc482e704f44ce817318c51fce9a287f3005e0ff40be817f0da61b943ed8837104e12043468531105223643cd886111ee48ac0a380cb21b923de41387db11b21ca441b868d0a6a167c0de89a9129e584c14995cb205e0ca415c881b2a6e212a46cc5c30e3a04f4b084829906e0ff40be86d3005e1b943f988270b861f6c0de8c73027a1c74394872b0d1e218458948278b8620a441348458756512a413c5c318e60eac413482990521764915927109d232d42038c9c90532674b099611027a05cc0658c42904f32e46398c5f027a03640bc928b133a48ac84e8cc1080e328a3f9c3fd02fe537a3cdc83716251c7641b941d07421a342b491ad21e6033c26e91b10bb11b960658c4a8da720dc0de83fd0da61f6c2cf83632466259a369c6d307fa05f40179345106e021c63a8cbb027a0eac4df8cc32456267494581790db3036463040878e4e021a369c83707fa05fc0be86d30fb621ec9fc9409062a1c8c39381cf01d6319c6478c53184a03640db90cc8da700bc1fe817f02fa325a347c59f06c648cc97d88168bcf52ac4d445a1841a0ae225ec0d90979157634c881a8aaf1f7440d45458d0e206a0b9d34b251603640b985b12251150619583d289a321ec18a44bb81b22d7224ccadb270d125e2c2832d28e5055646992f5251626840aa4479a7da12ea20ec481229d0ff606183fc883313a406c87150de205e21ffc18300150ff62e8818b0772032c2d143fb8b8616fc7d241c595b624a40aad4b10b524e6a09dc06f1bc901b6036812502a904a69c3958081cf1e743d2899081c7008401383f301ca1352070c13302f103262c29386810f120427e93c321e500be0e180c9005e160c24b8499010e05f40738df301c205c41d380e3038a04a42e093a113e626744cf89a3251625bc33f89db2122547c0bb8557027604e41fd84ef07fa269454143fd819e05c441585cf06722a046758a8519ba33a414980d1252e49fc23a870f0d1e25ac3a683ff07fa20a441393de87f733bc4d68d1482530e9c09487f3134a339cab48e26838b0e9c0b88df3086e160c04683fb0b824e844ce928b2122547c0bb8131019e1b643f38349038a5674060814515164eea1fdc3a702e204a41fd922b1aa204cc19d93731dc50fee1d3899d2516547c0608cfc82533e4cab48d5481c7039c6f9882b0b0621d493e88530f2e038c2a289710a960a3c72085c1274226744d0928b133623dc84840e38a323ca409490ce81c3070c01780c9092e1264043817d01ce37cc218883d0b060fec20c85c1274226744d089a925164bd44a7847901c2038c20e8ddd19c1107619d936b09a1038e0608e6c81c310dc6f9883d083210740a285830b824e844d4894f13424bd44ce934b251610c40eb854109a22a545498d0b084a141407080bd01c51346099833b26b213440bc83cf0062012c039839d127622e22a0c5831a6a2dd45b88f4302660cec9ac84d1273605e40b7949288f3070c24b8499010e05f421b802f0192039c6f983fb1056106420e87e70b0617049d089a313b60e841d688710e1e11e476384ef0f3511e624b81c30932021c0be8437005e03240738df307f6106420e83a10fce0d2458583ad028a48cc59d93ba883b160c2e093a11352253c68b8ef90676572c75944199a5a3cec79b833b245626a44a795cb1d810fee0738df3086e20ac2c1887524fa107442a8853277e170437287972742179c4ce89a11352433c435928b1336253c1d081290a8a23dc57f817882530d24ad340e7886e20ac2c180e7025205c41d385a10da617049d0899d133e2684945893112de19fc4b290912a3e05dc2ad855d027604e438e84eb08f20fec2a08cef083233aa1fdc1d70692571c6ac8aa7154a344433780d1088a112c1fd90808e3b160c21b80e70da617049d0899d25160e9ca8f80c119f51b4e1d381710b061b4c38e8e1f0fe64ddcaf58d552bca38aa3f9c33b0672339a38ec6d30b060d24ae3871d245657ac7c9471d83ae0e9c0b88583133a268494589652122547c0bb855b027604e454e8a991aaa13c43378d0f088a57cc22546d39a8a3dd4afe82931dad168609483a7086e039c3f3882b0b061fac2e8887521ea582443485a10e1e1b4c2e093a1133a4a2c9a590912a3e04c42ad80bf187a))) (q (ReplayFast.packedGroup 6 0x37761ca8dfe8b5723944bd88e30b9e106c06c85ab0981235e46b85bc9b2f1ef46c8c3612869363e1ca8e6e9b1b21742de4d5982e256126aac01f004a03a26a2c29318c122d645a800a9a6f302c06b8c8c9a5b009c0d48c1c998b4b2c6628d97074a3632662c3a30752363a661c14100b933063618cbfa86e16f265ac2cb1ce532ae75e8d9107623ad264fc143077d324609f930c990321848c54c5b98b63912637c3871c69316e0c28c36862f1a8c35087df062d31168dc912703b6456a609c75d1c052fde8f987f123d52986a1d840094bf0aa40164a5d8b3e0d9c23f48af8eb6380a1a1c343115e30f20b3c0310c2e110429e8403059a19ea0afc16702be15d24afc39b243d20a6138871a8fe7304c0948cc3028e32440178d54825304a40a3907b19211e6627785d889331264507417584ca0c0a094c129197e051c0c38c9082531e646408c1302e20e840ba8bf727364a6c2c295c51c2604a23ccc1471922001466285c3182605fc5fb94b11902267494593c118b51bbe7df94d882eb051c0bf8c90828f316c6968cc30dde33043f98c6f14be1e640a38cbf1a8a05d46558bf709de0cb44af926a8ddf1e643f98c6f14be051c65f8a6114ba21d441487db0dde330c2c193a11342266c5e8879710b120a63cc88750fe631bc52f8147197e20a46618583274226844cd8bd10f2e216437b8c4490531e6443a92d7196a409c3878147197e298452e87b9105242846558c9f27ce579a3f9c7f3198634b60a38d368fe71fcc4ce928b0f3228249b08dfb074232045fb951f18251fce52f8147197e1e649d0858319861f7c2c28bf706ae160464f87f3198217642778e1294bf1e640a38cbf0b82384a52dd41f07a127861a681430b3e0b740b58323034e06bc790495fa44226423ccc7991825211619783a9079d1e7e1ca83a5079d1e660a38cbf1ab2051c1e081750315051e0a38cc510ee20ac60985d11a8a32ac06b93491985051e70f8147072a304c1d3817114c229748e98de30266330c19488e70b2e4ffc6ee46b9866e378a205c361034e212c115414799022114660840b198a27846618c1314b6297c0c0814717ee01e49a28c6e80f304cc2c5833b0b9e0eac3e9889f13d21b2c4a28949129a16b42d885b302da247c3cf879925164cac4af807902f20c0c38886d104f61ae2422c9e11986304c2e78987110231bc62d8845027a1f4c0c094a7250232d40758c9f292a03645b8841b1fb603b24f0c40b106e331460985970fb621f49e48975062a0e843878c5b18de04f44f08cc1260e1c9c6558cb501b211dc9e284dd146527866098597052606045198bf709ba0cb4ae58945129e4a2c5b88cb513c253bc3a586d71955102e6be8c6f10ee34b4660955b0d9e389c8138c5b0e1e0a4c60983c11a8a06046558bf701a60cb466189910816252c26e94ca9c4f298452e856b0fc21f9491a92392761387e0c08bf69c273514655492389f6248a707c06703a1383610980949c072774419953e96f7170c2c2941f16f537fe14983a507a137ee0bf8175192124de4128937108d37e61b392b082eb060465f8a6114ba27ec9b38cc1198a304c2e1817518de225c6408171074e0e544f9814707a105d66099367198a298452e89fb1982060465f83ab02ea32046f2d3e9104a0e549458d7482eb0d8c2cf8c1326ce33145308a5d13f633040c08cbf0fb6051c0ba8173195505d61d5813d0b8613bc36b879b133a267c4d1928b2126276c0ba874f0b66198473c4ddd828e33026acc1c3198522262cb888925fd35560c38cbe9a8b20ac6a28cc310e652846224d45988a20ac380885510ee34de69b8cbe9a7f408c430902e9a6f00bc6094d3590564e148134d318296062a483c8a5120d34b6445955b0dea32ac2e88a6114ba304c06b8cc30893165c2244d238ada15849164d218f7e18a440a492787d6249a68fd26d138934763ed886e9a3719548254d178a6614d42db85b92a650dde3118376985b2fdc616806f193d3456316841484ff1acc13f4d11892210f420043778a7a1b6c1bb87ac8257159c187812a9a1f052c5aa4d0b8d6608f20e9c467275d04ae09581d300ca15d21bac375243d33e632481d92291004e00d8013012933be00d8013012133b639a94fa8e671ccca7d47918f2200dc01d90ec8f23437c01c91248f171e2c3c882e299d30c44a834cdd82d2119c04c4cdba98a23c2230c81108c21a9a61ec78505852e663128037243d2a7e01a8a9f00e52a561758a949723076c90f4b8991fe24245bec1bf000e08ea5bdc32d12752dd6196947e96e303645b3c13d02f12d7e393909f287d2d7606c83ad02ee2c8ca464b55823e049a5a8c1dd03de451a5a7d0a90882478a588c02700320332585c025002e0332584c63727b92bfe2cd85970a492a9e62f829518a52a963a1844319452a863388e0e953f54540c64a9d8b0651ea54dc47709c21b5ca6485d89533152c1478e44952b4b4446e944f0bd60b0a549c6150c8e110c39e8678951718644d8840112aa23e2544c221150f058c0484a0d906e28323fcc7a10ff12a1607891689507160c2ed47f78b160cec3fb4a8187761f9c43f85912889293e393882b2a7d28ce2cb85e2885b134c26b842d01c9284e2cf881693ff014c13781be93db444c89081e5221126fe41595be8973275c4ef934b15b617642ed85a50a9e) (q (ReplayFast.packedGroup 6 0xfc42d285c12aaa2f343f98bb727f6143c387957d17410bb6ab9813107e614cc2cf95470fb6170c1ca88250fd617341f880190056009c01087a9157a0e8c499899d133e26a4498934b2126253c42492bf07a20f3c3cb83290656284c55a887b15ba37e45698acb158a1cd42948579083655f44c785b105da0df2499c5c3213a176456284dd2aa228923d4c5c3072a20941d38171212223849458933212626746ba837d06fe212495f922b0bb21e14359861d09c21ea44f586de9553051c52c8a7f1552170c6c5909d1c9617626c5c171074e2674945817701b22a32554c14714fe29641f88ab31b16446c55485790fb621cc41584bd1519392e54b84dd09d2519c5574bb394b242745d885d909ba13a45d99551199d362e52c84e9155e2ece52c84e509ba2ecca338bb0978b1464a334bc189d22f220a3ca590b9a2f044128395178a0e9c04d81711bc6238498283292126051c2a48bc70a52171c4b084772ad5051e0c281a30f2e4ecc2a481469a130e9455d4bc5957203045124bc382e249ba5e0c68115b204cc848928b133a15245e6922b17b2061453e4b6b9bfe2d12551c79727652966551818514b12a8e5518bc31c962f02551cbc115462dac5c3c83703792b26420849495472b246c58aa31a122e1c0b883a7260a1a045e24e5fa1264eca725c02f1591362e0be8a5895bb164c56e4d0983062962626c5b90ae9222e37994e88a7f250c48445118c2e110436d44e78b2e21f44094449849e3cf2114c22928ca08ca21ac32d132108fe0c38bcf09ce011c2e88181030a08fc62493471116112421a91b0889328ac5168448886b4c1c288858d274508fe6268c390ba21fac397800b0b9e04f43e9832f10ee20ac8d88be70bae162c4448c3f0cde4c6411f907313ea27dc8fe928b0cfe4d6c4298435245e1fcc3cb85a90a7d247e48f8948989b1a046254bcf830a300a444c82b179d139e0c2804710ee20ac9dc89771afa139c4448a2d14562a42444c00b056e31240c088770ba2316c1498889189a16542f193350a02444c8694c4d9afe33ecafe8e62911320ac3f584310cde2f3c8cf44e78ba2316c4bb8877105635f40c0800b27721c3c4448d07165e2cac6c48e6f278223944ed942d0fc6214c87d8ead10aa1f142eb82930d9e50cc745874b09ce3a72599c1db230d1f8e3da87e2966306140c08be68abb1f7c1aa855c932b1f7c34c83551035011e02392251d55011e6c58b311a12265472580471cbe4d142a48e711d4a51349e049959d6200bc6c5435187761f9c1a8887f224a21aa023cc4d030a362c7558047005e3ac2023cd8b166234242c28137132a39c483d800b07560cb402389f91d5e572c72549959b1605c41d8926f13292c3e09b87d325be2c3c73f4b3182fa31323d1c5532121011e0238d0916662cc44fd4047a44a3aac3ed887b0f46011c91589958a923a923d1c3a1279239c41d28e4a808f26a44a789a125ea21ec3ed922d244a3aac2c283d3051a448472f813702b256342a5806b0d320d84a1a8995046642ec3df80470f463a32890cb33166256342a58355224148b65988b3306520cb472f83370a96448634c887b27fe50d42b187b10f7e448495387e8a44b0614626455d8b2e223c2ae5223980646c68d68c40a35f0a4c62d439b8736459a8d6c0d7189545e66c38d890cde35fa87dc8530f8a43ea8b5c197032a08aa8a8cc4109d630fa8a7c4650a4944a610994e48fb31f743ec8781231a1dfa271c17b09c6156ca154971806a25c205fc0210056052405f51258fb6166c413881aa24745440f8913ea2431efc3d88c1d254e4fe2701c3b516e12be63ed8d1d15f221aa17ec7db1c060bf288ac09b27d233d2889d53d18054446a8081cd0b724fe2880c75127c943ee9f28854a1eb0c24a8050ef8a06506a876c06b23511f0e41587c2a1bf4c045ba40db84f6014c94680db118a23f286ec6bb0eae1c1a4dcc4ad137143360a8803100e142c631693dca1431cf43f8844303fe19f2840c151006201d2831c575062247427edc6471fb53fa632381eb1fb719e48bc928c8d93011436493889f9f265c38d4f81a5a226f445f944f0cf60cd403a46db80721b6a54ac11f1529279e96889e682c301640b080909ec308349874f5f823e548a7a5c04508264cbc7de41a58ed2069279ec03f22293cee02094309e5719eca4e807492b32564097482f8e121c1c41792229e5314f43f94f218a7a00e478bc11f2a61247e3e9891e838720f40e14f158afa1e8449d927717a13c1ead284109e03166c3ef835508fd3be6a1c818c902f018407447ff8fbe167c92787ff102d3bd60b8839511cd3bce2c9816a9de30cbc49d47e3905a1f8a03ec07d27753b5e43e8ed38fb64f22765c5910f820d748914153a54a054a764c59f06c605aa761d33b09b50216042816a9d8319443514ebd879623bc04d4ebba586556a690c7bd10b2214c690922510293ade415931a9cb74d0c9e24c739cb631ca75ac99b28d1396e0608e5a9d671b142444e9782e24c12747c35d0b361f6c891881b0f7e1ec441393509cf3166c40d431d8336065c18e49718c3225c2739c5eb03812df632486b504fa2df2730d2d125664a342f489c49c8b158c2b885690ca2089422b86a29c7b088c3514e37839e54049e94e27805e035a70fc6290e05384e70187769bf747c48b9827d22b5) (ReplayFast.packedGroup 6 0x2e6c2c08b9f14b21f6c41b8b4310f612f2176cbc5173e29642a4872f0fda4d2c4ce8e0123b2160417647ed8e1e2f14a0595bd16811e7e5b48b650f3b1604a05934b155104a61b981290299176e3ed887b12e9146e56386d715b114561d492f0825329540948a6f0a2a051c83d8a3e8a2b29642708477028e28fc5238a250a2a29f43cd899d25164d2c51880d927d612ea28ac8870032009ca40955a8253296452a84e1028e28fc2e883f10c0e17e439785210a2a29f438186d7240241ec523851b025255540c5451b87e20fcc8ec83f9134629344ed859b08d2198434e874f052a28a228ac72f15590dce5c380c3028e28fa0a6cad5029a29d40a38b79030a05cc5eb414d94ea05f45de8a5914ea06145eb8ab10b0a060c7008b9515aa2674099928b09762d2a0a3c373029a051c0c18a748a1b031438243e9904a4eaa1b9c373005e0fa4738447d97921e845ef44218f422ec21f4c18702990e7e8c5826522a50dce0a68183144905361b9839f0a360534561814707d22b3c28b8a2487d30fc41f980d72ad6165428b8a550a1a060423590ed143d0dce1cf851b14b2160c28a83730f3e176c4ce8a2525164fa451b43738a2a146c2c18ac3073e053452c802f018605f41b98a831c0213a45dd437388620dcc6c58aca86e70fa400c802b004e008453f8abd067616fc29489a9129e268497a899b133a4cac2c185cd0fa60e8c96f81371cfe2dd44c7922707a6533417f81fd08420dcc23e92428a2b0534411879d143e146c2c18ac314b20e7c3cf85db133a4a2c19d809b0a291e7e2748a6e8a2b0e7c569851b0b062b0c52c84e90a2a176a3cec51b0b062b0c1cf802f14fe0cec0618ad3158e535c28ac9a9129e2aec1d292f2873f2b0c28d839f14b2053428a879d038629f493e8a2c8f3b0e7c561851b14b20534512851587e2030c83e9489005e29fc56385831c0234244d4894f133a4a2c19d809b07a62ad41478aba873f146c0a68515073e1e7406186d08f3b14540a6839f14cd14560a6818120fa299a1cfc18507e200641f980210b2a0e7c28a8e4a8a37051c561851b17ae05343ce8ab11b162f2c915899d2516026c56a479d9b162f2c2ce8bd72ab22d6c56a866587462f0a28dc147030a29d20a6c6650a360532368cacf01ae2ee228dc3f10f8e15320a6ce8d108e1e74a7b851b15861b443728147234a29642e683f10f3e2ea45e98bc91776106c29491d90b7e4aa41fc8e7d133a26848ff87ed0fe2259433a898f237e111c576814d06be2aba3cfce8d108e1e74a7b851b15861b440a391a514b21e7c38a8b4107e219bc8ff8b4307f22d123cfc14729ee146c8d2879f0cde5344908479fa9ee2e8c5d08b9b23b226749a58a5916824864562479d908e3a3433283f107ea030c29184b30e0228b2368c14714b22f5c5ed8bcb09d247644ce928b15aa23dc06c8b4a8ccb3a340a38847234a2b0c52c83e911261e7c66d8b6b17ae285c5d783fb17c22f2c2748e23104a0e544cf9093257e21243d2879d0da22cbc74e86730cca1cc45778993034e23ac0d094d122612dae30585f91d1a051c561884711261e7c3e591a516d642345ec9565178d2dae30585f91d1a29640a38ac3108e224c3cf8cdb0f9646941f88b6b17622f343379209243614f487e4b6b94b2051c56188471d1a224c3cf8cdb09d21b941ca85c30baa267c4d49093129e4afc3d08b6a99b72ea45ed8bd317be2f2427291d90f42397c4cf479f828e29641f88cdb17522f6c5e98bdf09ca170c711899f1352424c4a792bf0f2e2b74557833b0f3e2d2266dc14714b20fc41fa8cdb17ae2ebc5f084e91c4620941ca85c3133e424c1938849177a1b3c59784b3018a148a66dccdb028e4694ab1909715663a761ca91ea99b714e40a391a507e20cec74e8825072a15343cb8eab19b6473a755cfc121193a7619d8bd9103e2ec266dce9d07e2482416b82db21fa46cc8968039023e336c9554e9d87e24824311862724360b6c8964e8d958606140c081471d4a3a32423cac3028e211c0c28e9d1d4b0fd429992f69d3b0604746ca1f14ea29f48e98a2496bb06145264847828e211c5d78ba3005e2b12423ce711d1a29642e0847709ca2b0c0a3884715aa05c45ae8b4a908f1604700899f2126389c4238ad924fa2ae2423c5c1104a0e544238e810f2e0fc42a68aca9d1b29647388ac31d1a295452c8ac31ce23a340658a2c9d1b13942c080c316864ba41d2928b158e05c4a9d4e71aad6051c5eb80d7159d392e048846a9587291c5618185171d2b0e0a38ac29b17163cabb4bc18f422e2a561cac3172919ae0b8866a958700bc5614bb38b1a55da1cfc3f107e6165428a839e88ff166c1b2847e8f5315e473e42ed97922f145d04147828e0d740a38bb305da1ea450f8a59144a299c2c28bc114de13a42ed899d25164f045184bc18fb621fc2c290bb146229349e080d9083613949814bb38306051e0a38a47028e4f8a556d4d127f52aa64ce8e0093d7060c51847a982fe1ea2499d26f0fe51ea60be8147148d1696047869d2abd143e43f8d1c85db051c0c38185148d051e17681470a1e061450f450f83020bb61768147155a05f453342ed94b22aa4176850f26ce2b62287ca5915520bb42cf83c106d60fc429983f30fb655ccaa3813121222394945897b133a48ac2878bb30bb2446c8678bc08a1f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d341e587a1108250bc7c24b4d9eda1e847b543cb879625144a3928b0cfe578c7858f1d05be3c7a5a5d3b9077d2d2607f8ac30ee61d742169526968f1204216c0a708592d067ac83f91ecd2cf6aad938315952cee59b848701c92cde02f8063216a25f2561c3d901fe0ae411182252a4e2b0c2b0856d0ad216dc2dc816b03162cec59b83be96770f6407f8ac30ac20ae411182250ada05ac0c585b70ad215aca938b3b09a617844ba4ac395862cf41ec80ff0572062c9f98b40967b0f6407f8ac303160ae41118225167a499c02f8b41814e039259ecb3d106e0f6407f82b701962b0c9a680ff07b20adc06595ad031656941de8837236a469415c8223044a033c12f8c9102d615942bb89752b6249343cb8b4716822d0e2e093a10fe626743d4928b18d23034af18c8a967b2cf407f83d90572088c561818b044a327c77983bf23c215dc9c19527019e029c15b80cb0a4a097c21685bb10d256c442b879716862d1e6568b45981e00bc6584b43968217049d087f3133a1ea49458c7b181a23dc6454b419992389c6e08dd1256a375a59ec3d901fe0adc43280cb26992b0e07f9527014e2cf42ee90b5099e2b0a59ec0ff014e039402f80632a4e25f62ba885f12fa13142f14b37966e2cee99a925a966f134c2f093b895c306ec95089ae958710b455dc8650b790e1e1c385bc951b31741498cc6946310ec42349eba8664fea07cc08b01f227ac2858a3093d72b0c07c47458a0e261216fc7a1233503e604582df01f22d0c27d83f324e603cc07140f981f22dc45a540f985be022c43e80f9168227ac5a2874526fd03e604583f107ea009c9298e4701f243fa4f5c2df10fa2d247528b4d0dae17e4303848b0e060fc4a1747458a1228c216fcb47146227ac59e82df0e8a033c55d8ae1151a030caab8b431676571494d88f695c305f4518474594621d140be8a8c8e8b2d2451889eb167a2d1c16f8abb01160fd494b8b4115362674945809b173d0b7e55d8a3105be030c5a142df8bf2181c5a48b47169a28c44f58b3d17422d042788e231346276c4cf909312de2674945808b07ea0fcc24583270dae1c0c59d8ba31772136c3878b6b0e8a1d2c5a5867315c20b7c2208113166d0b7e1f9808b07ea136c36b83f124164af443083c505bd2cde1f9808b07ea136c59e90c510c20b7c1d583c7166e0d548514bb98116033c26595e308122cda5d1c08b07e20fd41f984d509a6480438780f90e8a110485e4ba18b86022c1fa8505252e55440678a8d2962267494588f72bc62cec9a28b36973f555c59d4b6b9692575c570808b07e21d143a5936f0cc22dac9288b4096e3389c55d4b6f948e2dae537829314610b7e1f891f707ea022c1f984d5252e0b7c8cb8b6b0882044c8564b6b96820a4c5c142df81160fd41f982de880711042014b5b847e312436b8c40902f029c07b84cb102d26ae30a8641139e26ac33c4b338ec6526a1bbc03906ed04ae2b9812a95df33146554a8b806a2a2a576c02f18b51fe62be87f8908f00ec4234aeb8c463c82573c61f1a212a260888a8895bb37ccae347a98b821ea252cc62714b1245612b891489cf1f6c2734ad9844e337236dc6230db52b561089520959721d496b40e387ea038a563c25b2a950c7e1308ae6816302c418f4ac3aa9a022a560d54f01152af69ce808a956b20dcae04ab1826e45b2557c29f27b1072e18e81ca90f31b1c43c444d89e21132556c339273101b62bf806c9553161497e40e381c6022a54dc5812bd5296601d8404946f08ac0b1822c942f1d3430491d893db084ca79499382e2170c1ca95ec80eb054403a48478c4e52940c64823808a4b4c25894bf28611fb6310921e8f3f09a404f95048a371e7c28d89ed03c207a488b479f8f3e448c0f681f522851e7e884910503f6442a28dc1d903be2cca289c4e11971143694c84bd8c42459a25ccdd11bb61e846ec417781b20eb40bb43678f2e1e8456e87f2829b181c2fc8366828f1e842a840bf8f421fca045cb87028e022c0a68b6e811702fc017808a88431f4c09b898e86e710845d040bf828e2e1c560408b8116061405f8a2486cf143428942ed80de293205fc08b030a0bb405f8a4685db061c04540bf8116051c05f814d830a28fa05fc14d011602fc43e8314817f022c05f8185146d02fe04580bf030a28c205fc0210c02075401380ef07560f040a6808b0b2e051c52c860b005603645c382d3077e435486582eb036e435c57583670fb602fa045c08b028e2e1c5b741298b0a10d491094d6811704a41b9814d05da022c25c8b4314b22eec274814716d21c54a6880d90fb61024a0e8b570742146a25cc14d06e604a4176808b028e29642e084e1097212f42ec899d2696486459d44bd829a0dcc09482ed0972022c55687db14b21384a688409283a0e8425e8b4d16c2036438a851b897e2dc225ec5c1153512e652c84e10b82022c0a38b7720f62e4c2ec899d251653445a4840901b2578c639408b95a6296404587151575022e25e8a59158e2b4c3ed8aad0a3613841f883f32bce12e456287450b36198405f808b08dd12f63038601028e2b04396840885db04a41b9814d028e0bb425e85db158112f652c8147029a0dcc09482ed0bb62f145b48b650b0238044ce934b2aea036459d42ed978a2e7c0a38a590e1e1e7c1768ac72bce2b12176cbc505da) (ReplayFast.packedGroup 6 0x3f7c25c81511f6204142818fcb00a60dd494a81bb202e404c137900507b21d7411282b88ff3177c372900f007606d40ed83c9200a406c0128fcb06ea1fa643090168fcb013c03946e591ea266447988bd03b614c402287e520221b94809910f1a2a3ec42188033009e01d47ef47e5808a14c44dc84ad202645fc2088647203210c43f8867a8dcb14c49699015008a191c39e86790cee10c43f8940d2031177e2ef85310c7906d629881b50c7b189c310900f25a640520dac1b511f223b42efcb91006e3f7a0dad00d05de076c29881b511ba23ac2ef92950382404c2f28b91007600cc80785e7a21e3ec22efc1db0a6200040278b9121d23ec43139013221e403a0dad00b201a0bbc2b583290ada06d419281db0b7214d429b838f05a6401c1b682bf0582002473944fd89fa17761f2901a89fb06d419485b90a6a14dc2b5856d09fa00941c78325201a0b4c1e182ef200e0db477744fd8c42076c0d088eb25a23f2c029923709f9140e01e85330a6e029cacb44fda52a405c177900d10c2406a266c51f250e4042264c2b1056e0894809861b03b60dd480b8761203512e61949232885b3f9c0a88fb887973f840a88fb285bf15842de416583ba00cc0a89519172102be32492372bd21c6a043ca95116d00960129527010e02bc43084f8815f549c043802505be03fc1ec80af031614042ef8861167902bea938087084a009416f80ff2b5a0f640c0859d015e13143ba9275085a023c237885f103a31347de95f90c6e37e442b8892815f16743f288cf1679021e012885d01fe009404381650ba20f64a93818b015e1f6c2cf83cb0b7a15a4430887b2b9d10b62b68d8c879716dc97640af81fe56b404383d902ca17440c595a5004a549c14683a1019e217c430885d015e1dd4565842d0b6e11d424384cd02be039402f85750aee0f2c066825b054612e41de84c907f64e844ce8c9719a23064abd8c8689930b943cb85dc8973132401784b909fa0f4c4a68adb15064f5c60784eb1b8d13f619c832f1ad113262e883fb19624e845a1899f0fe63294668884112de2b0a1e5c3a1079600bc25c83d1129a2b6c9eb922b1ba912e601785d1168e2d121e5c3fb274226a44a783d1192d02be012885d10c2217c1ec80ff010e05942e8818b05be549c15b82b90a4a02bc21685b7090e13340af90ff04b608ba043c02501fe549c1ec83cb10ba021a1e5c0cb056d0596012952707b203fc42f886110ba27dc1e5818b02ca332443d859f0a4a134c2db81ad890e4b6a0b2c3d901fe05941e584c9004a2174ad6828d07421b946568e271b3e36d43e9832f0d961e5c0d68857014e36821e5d527004a21744fb886101fe178426985b7167505961de802501fe0b7c1ec95272706218442e84b90316050c1e58acb056e0ae42928353015e069c3fc8165045d0f2e25c80ff0796332a264c0ff2b5a0f64ad28b0d03150f2e1ec80ff051a0e8406783cb097300941ec885d10c20b7c07f95ad2a4e22042f08181056e0ae405793cf0692069c11740af81fe50a4057842d93ee134a1e5cc151926320c1ca8d58863332b460a8e27199100961ec802501fe10b499a83bf12ea15ac41b9527098a16f20d6c7eb195a389c25c402581fe10b499a93b9077a0f6407f9527085a06b415c85070316050c27e85030ede0ac42dc802509924cd418d82df270634d441a815f2b3a0c645af83cb0cbd0c66ad6818b2b4a3c1c2f9904b036218f43cb83190bba179c7138c451f3a3d741ca8f388bcf37046e5959f1ba1177601787f3181a1ea46074319985e00bc6b78d6d0f5235aa0d6d527085a132407f933506360b7c3f48319032a06b460e431b8042009c0724319aa4e10b426482df0bce1774186822f06320c6c62645dd8bce0b7c07f842d07b217740c58353079608ba2f3c42d01fe56b41ec952700ae179c0b280ff2a4e0f64ad6842d00ae179c0a18a890ff1179e0c5850101250096a93842d099203fc99a84dd05be56b41ec83a1019e218c4348975204e16e41df85e70a0e060428085dd12fa2cdc15b82b9061a0c6407280930fd208bc0128d2c8bcf16e4146818b249e551c2c985e7192e33245a6899d251623dc64345e79b5a36e46ec8de1072a179c5a64863aa4e10b4262856b10c52d363cd91d91f492d262bd932c861b0c2c1868c4c968f36c46d98e811b752d167a98f57005e36ba59ed41b212a121c87f4ac3957617149884abb89d633223f2c59d011e42523c9cc9b09de3282267c56f10ce134a216c0ff05be0f64a9384cf03161e4c2dd886508591e4e0718ac32a6e2aec1af82b10f261c9c43487770fc31f943f0888a95772b0c9a28b3d0e4e0adc15c81a7280e2aea59ec8690aca15cc3fc4abb8e4e2aec15c4ac3877e2d2c1a58727056e0ae40d382dd06262aee542822e899f549c2f18561216a133c55d49f78ad213342de47f9a2d205aa1e5c0a728510d9e4cd92f527210b7ea938ac3294e03fca9383d915861da43b987710eba2d1c59e88df2b5a0e840678b490b76121c24290ff01ca007c02f8b4b03161dcc071875d0ee21da4330828d1d92468c066839105460b24168897520f22d7c22985650f9a18b499e816b06521fcc0c582df0af22d141e5802f16860d9c60d43cb98c2329463a84eb22be06dc61942df995a332c1e58cc90afa1fe44fb867f05be1b2c7a943cb8972)) (q (ReplayFast.packedGroup 6 0x122c2568847201d13d68b79016897340141c984b884231d6c0b2900904221a9c407901a899300cc0f7819f11da243447592d102ca40242608ff50422195426490150e6a0a6c13b904b1f95132631487670d45130613895d8897300cc0f7819f11ea26644798981117a17447d685270a6240441e29013097210c421e900f008a345225cc165201200cc0f7819f11e622f4a7180731f96013c255cff50422346a1e2c1ef0066186c3a1844329c619e433e84f500e601dc27b86410c8a190c2c58477026a157c4bc84c086433ec401981db02ca402419083df0586075c1118209033e404c7fa88f513320e4c8088a9304be40521c9c5e120350c86019872f064240543108393202607dc0cf88f51332406c3b08775202e404432093fc872715843b887730bc50b0e08582b8852f3ec40b290090ad215840fb81dd20263fd440786a70caa0e4c23541db878a076c14b82c3056e406c0ed876d0dc90b0e0c282c2852f0a5c16144398a621322161d01b078a0b0c31281db02ca402421c84ab1f6200cc27e82232026161c90f88f5133212e40b2900903b613f41048ff50446404c2558fb1058618940198439243e23cc45e804f078a0adc039844310bd13f621c854a89731cbc31e44ab8872076c0b290090442152a21cc43920360f14161879703b616e40eb951110ad10e616185dd02ca40240ed83c5203610e4809876d11261c243f584fd091612ac80782c309721e0c4798b991fbd12e64568fde8957406c0ed876d09fa1c2425c816520120f142c382c30c4a18cc255870520221aec80b873729591b9616185dda02a011c420900a8b0f191c3208ff5202e08243b082b289fb0f140ed81d7056510e640795b087b7110454543c583b60f0e0b283df20110b0e16181db09fa40640b29009058614c480d8807109e32d2190c5610eda4f1a161d0152032076c1468165201216e480d880707c2002c16b900b1fbe401c1c88037134e23ac47888dd119a24fc161823f072a363c2528b550b162f44500894f113e35ea161c5b92012406416b8391200e3f7c805901b07c2002c403853105860e546c78e6b094a39a473b8b5485870a34804901b07c2002c80c82d7200e3f7c08f900b100e14c4093814b288604b41ce836d07a625244a6899b15b648ac75486cb17a21f3c16141dba00a402c0b2900903b6404c0f8854b06b2002c1e2900d20361fa40ed901303e2186c80581652012152c1ac800b034223d44cc89cd11e2233447588dd20363eb439c8641258219dc1a4835f07861e5c16b8fdf200e00dc190811f008e0e545aa812d094a10649b843c3a036402c298901907b6011c42087a1202a3a843b5901108760f0a1edc58720363eb42dc85270a6220f442b823f07b634147508c731d4e04dc915911f133a10e421043db886214c437a876b081e404421d900e864320f442789cf2029076e805901b02ca40240ed8ff503b2152c11383591f62002c01983c5201a218480b82712bb223e4476819e852f20f411f41dba016059480482110a9607bc7d89507061240341e28347001505960ce81651fea065c8058321200a0f240f681db0caa177447888ed125a243414b83db1f9609dc1399017201a217413186e490bb14d4299862922a91b9600585df87ba406a1edc655201640141e483db20960b9c109833f0bbe3ec22eec321200a07b40cf81a10972188480a41db864240140f6900b0792404c30d81a111da24340ed90150e7e0a7225cc53100760f0a0edc53125a612e47d89013201e05947fa81970a0604147ef85dd086210ec80884af03b6406a2eec321200a07b430d81a111e61e0c0b28ff5032e14d429992c10db6405c80c8659231912e68098321200a0ca40ce853100d608cc25c844107874b4c80743218642406a1c7c7570d761cb2190c1651fea177480b94c71f6207cc019900b0b7214d429b8861201a0e3c1e1819f11e224b41f2832105a60b9c19f85df82a23f7a2eec1651fea16dc2b4870f2036177442e85df11be412c809863f03ea218c80884d30e6e03ac07d86e490c7040c93a45df8bba406c0b28ff50bbe404c3b8810b0b41177e2b485b70e1e136c7e5885d0bba406c43192750572404439784b70bbd218e32081f50222045c37287372021217680d870f02ca3fd42db856903ae082c10690130c821b9439787370e62404480a886309b62172431c5b90ad60094438485f822e404242ec5690ac2178408b85210a4612ac23746e59f6200cc87488f51332186c29886770cf21fc421884412032403c022940c8c7b19e43ba84432021177e0fa8e2d0a960a9c6154321a01a0f0c194856b0ada401c190836d05d23bba27ec76d2035024601e85690ac2025c048810908d1132621884410886403cabc9010897300cc0f6819f11e622f40b28ff52582538c80b916f1f95076e2db85690bc214748be8524836b082ca7241658a6218f40da8165004a177c25c82eb200e14d4173853705a6402c1b588f1127e13220b2c165020a177c25c82eb200e14d4173853705a6402c1b588f1127e076c264d2d52009076e0b281db0bbe1b94807803b1f960dd480b81b520160f64264825f202a13f4809901b044a233a0b2cfcb00a63ec40b28fde897312e480547f99f62403c2b48561202211ac21e8c268973177c372900f007623c449688eb25a206d40ed87f9067e) (q (ReplayFast.packedGroup 6 0x11bc7d88531021630b208bc1131f623f7c01880411fe614c42b68561065205440b5811703ae080410c8ff52026013c32386170fe2059c80789bb08623caa08bc1131f6205440208ff30a624a7c807853d19d6079c0ff8ff50e8e404a089c0411fe6096c7ef8113201201047f982170a6215ac2b08f3d2a364a7c2f986392026403c80c88190a7a1fc471881e929e63fd2089c0411fe6085c16d90191fbe044c79e929f0c6a0b5480790152016401c4208aea8227010412d8ff280833f7c01b81192026186c08b81652012058c020822102220f7c04c843102263fd40ef8647033e23d44cc86790e5e0ae2089c11702ca4024078c1630ba501060b29009022e058c0208fcb006e0464809900503e200f4082819f11d64b440488ff5041e54ba048c64713fd010601b81192026186c08b8165201215a42b0805701e201040b18113200a07c40cf88f5133200f42818091279e065c21894e11fea4aec27b819d202e1cbc1c9949a82270594804811702c603c402b81190ac208841ef8cef013203a46f782b88083059480481170226406402b80370a620104a06843115120464809861b022e0594804900503e2067c47a828513323fd495d820f09e9044e09a80370232404c30d92ab11e61e0c08b821103b6403c36d843b022640420edc11703b614cc29b82851fea065c02d80b4842304d40888116826b00dc08c90130c364aac47592d1022e05948048135201e08447fa8285044209d2142c1192026191c0ef8117008223d44cc88eb25a214c480289ff1f960a1420a843108b606743a19010850b17ec28142758232404c32381df04ea3f2c029923713fe06fc80b9005050a4034467901a84eb045c020816504ea4022108c11700820594804820f00b62a1a0cec61b03be191c33c4135806e0464809861b255623cc3c188f1119a23ac968811702ca402429e86db086204d40eb8221041e40147fa864713fe3f2c0ce803d279d06760b29009022e083c1108119033a28da08cc1191fbd04d604c814b025d046609a811702ca40241138119202211940b18098823304d408c81170a62443c80781652012089c0ed819d0b6e14d42b484dd0422401413182971f9613543f9853d203220248ba87cb202e1bdc39d950e852f045c01e813502ca4024113827582c60cf2108c1db022e14c4887900f0076189c95588f5139a23cc3c1813502ca40241088057007a2a22108c4dd201e16dc2b484d504be4054259849108021ccc21890170eba133209ac105022d046608b81050c5640643149015022e14c4887900f0076059480482270232119404c814b1fbe269c29e88f1119a04ba08cc1170a62443c80786290c5616dc25990152022124480c90150b72402c42b88411965045e2db85690ac23ec4108811720220a7408c86290c5a4054259900f08d6124421e8c9a823308447d8827503ba3fd432a8197053a045c09a900502ca402411185610642046414b86a110124c24a9243218ed21d7468b4275853a045c8088fb104ea3f2c02585690b6e135409a900502ca40241088223064200cc0cf8c2b185e23cc2728898853b3ec413a8fcb009600cc14e843106ea545c0cf43758422045c0ed8135200a0a9c0b2900904463ec42dc856b03ba0a5c1ba429d83b604d480282a7022e40447d882751f96012c0b290090422088c2dc856b0d4e203c14e900f087a2a7c0ee83759fea2b54435429d82ca40241088135200a088c35388092032189413a8fcb1f6200cc3168f611c7a3fd432781dd06ea405a13ac135200a03fc7d88211026a401446f8ff503ba09d4019819f11ea27344798783022e40440b29009044616e42db85350a6614c42b482b90ed21d7480a901709a61b343108ae70e663554229900f09164a1213ac1350786401208bc135200a059480483df042204d4802877302ca402411182b9026a045c8024119826a40140b2900902320846809816520123ec40198135200a186c0fb819f11e622f447a89990872084480880730096013c7e58ff52036040c10483e124e9084622180730096013c7e58ff50412412c8b7863f202e1cdc33c41359f6200cc0b2900903de067c47588f511da4b444cc890d0422404409a90170e76130414d8ff504ea403456a90130c36110c95d41359f620844808803303de067c476890d11ea26644798981117a05948048fad0a4e12ac809861b0e86110c1e286790cfa0a74a71807300ee161432386450c863f2c09a8ff5131e501c4fa88d3133a0c1c3fb8157270e48ac78b900689573ec41089011006607bc0cf88f3117a14c432784ab10ba065c00b8ff5009e01cc218843d1a2a403a255cfb10422404401981ef033e23cc3c181db0a6215a42b0901515ce403c3168045082a032cacc42119f6200cc0f7819f11da243447988bd11d64b4426e84ab086210e480984b909923f2c02580710b12157c1088ff48abf0a340ed819d1f5a149c4ff826f0c9a192c0dd829b026e263c4eb93a704c513267d884ab0872404c25c875b08620c8426581010a4512e67d884ab0872404c21884c9202d12ae7d881ef0066067c47988bd29c63f2c19080f70972404c27b84ab09fb1d6ca4d44aba0263ec401981ef033e23ac96881652012405c26084aa897307bc019819f11e622f4a718fcb11ea266430d92bb202e205c3f28ff486430c8425c8fb089ef) (ReplayFast.packedGroup 6 0xbf4abf43e587ca46541ec91dc87cb0f741f247e586ae1f7c50943e587ca4642380c70122751f664808bd08f7318bc31c88188f5b136c04547958132429227ac78b09ea3d6a234c69908d11e2e0c187f289eb372427a8f970f123e4401786811f2913d63c48f9109ea3e4c77183ad0526264c79b8f110f123e4477183ad09ea3e4c3f98795129a07143c54795886a1e2e0be8d5089eb13d409a8d5089eb1e247c88bb7176a00bc2c28f950f2a4a2c4ce93871f2e13d43c58f728f2b1e247c8802f1f2a04cc04d8f370bb63b8c39384bb1f1d1e2e3c48f91005e3e5409993fb149e1c3c7c78ee301b2139425f84ba8f1306143f945df8bbe33923bac0b1070d1dc677c8a5883ef42a489381f723d51db63e98a9c8ecb00cc3b0c04f0c8e527a3afc83107211d261f983f509a6022a10ec21d25710e36167838c8e8f51e40d946f590620b443da878b0f291bbe2e28b488dcb1df432787808d4320b43d988528c7b18bc31a94d28c5705c49da93e88c4b17cc87c46178c5e1a822fdc7db1cf117b66188c290dae30d22f3cc3109de30a22efcce707f233aa2eec14121b1161e2dd886509b5157e16887948a4f170c19384ef282913de7af89b1060113d63dc84aa899b20ac43988548993149490a43af998a2bbc26483af076a368a264c7891b3112e621c9289066e0cac692408586be0212259c171074e27cc1e744ab8b361f6c43d88da88e322c49ca885288d32244a1a82ab0fb2206a07ec36510962052074c057099603f407444538e6253ea074c0ad01d110e621c8ce3251233c221cc4391c0a0cd470d4439865a4a2470444158c3607dc90f43e181ea52da1e2c19912ce54d21e1c9db0e910e6631782190d450e4e02f80e486f718bc10c86a086eb077454f436d840e45ba1a2c2690f3e3c6414d433f9ab63e842bc857f1ac10c863238d1e85d3477417491aa85fb20cc41a92a729750ba61bd917285a713bc377948e859b1b5c7b4429da7823b3214bc3f301162b0418d872709b50a16a758c64827713c409d427780de447a13ac1712b7108467df884283cf56bc42441c191b255240e041dba80e456a0e0c833106a16e40a183570b3e493c89282fd109619443ff419f84ee0a6a0c4cfef20ea14f48324167908241c2048c1e501210596029818f25a222542f689fe825f080c87a41198a6a14cca1e41178bc2224a089c20529e501c60dd832d00e102ee135933e816b00fc10d8a86810f1e0c4e589bd226e19e203ac2cd0cf101068058075200a01047f985b90a623f7c05a808707920e5480482d505b60e4480c8841202a09849698e690a7a403a043c11700823fcc9de80b5107a045c0208ff30086402c03a9005032a16dc29a85330a6214dc2b4831f202a21040059019203606c416d82d90f9640240898805202607ec39f8e19111e02dc06580c1005a45fc02d80610ff2021c8be851c816b045c8058075200a01047f981950b7204bc80a811920120f2400581a70362059442b885505b2044c0b3901303f61cfc70c80b5010e3ec421c8e14816b01d480290130e7e01047f98043032a14cc29885370ad2158402d802d016a025405d843122fe11a44d5875f202d059e34786551a2d059603a900500823fcc0ca85330a6e38740f081f91fea3ec402d80b5193104667ef812f00823fcc16a90070b720b6c80c8857008e010408c8ff2825f3f7c0208ff30a624b4c807812f05aa0b6c8038aeb203104be0208ff3063e045c8058075200a15ac2b69009079204bc16c900702ce08147fa832305d6059478241679fbe04bc08b900b00ea401480483c90ada15847d8816b02a2350c0b2c84f203504be8058075200a40241e4853125a6403c0208ff3063e098408b8fdf0ada158480c81670a7a188c69e81c102d5045e7ef80411fe614c42b6856107820594804811705b240640978167033e403c29e86230312098418f81c102d634020e0c1d700ea40140208ff3032a140ca8d82051f96404c7fa87f10122279c3d641899fbe01047f9811705b240641e08165201204bc0b3819f201e14f42dc853110ae35740c487f2833f01047f982d92032402c03a90050a6a14c429b90ab25a6122c2569015202218743a086e3138e2724495893f07320dac16982e7067e07ec0fc85e72025059e80c90090b7214c42b5856102a23ec40828167201e4b4c8878857202620643f88cd082cf40640a88fb1020a14c4794412fa032059480483c1201601047f9853110824054130812f02960222097c0411fe6402c42090150a624b4c807853d00720c7c0eb901b107a04bc46888a712ba24bc456834509161fc419987652025045e8058fdf078205948049007022e0ba41b68d73094905960208ff30b720b5416d8359200e406418f8857201601047f9831f202a210402381198a622bac80780cb2155045e2ef900c822740248038075200a15ac2b68ff5064607841758e04810f14c42b4856108de11c425690aa80eb01047f9825b00823fcc08b824702263ec40208ff3022e3f7c01881d70402085410c8ff52012404c0278647010e403c2208075116e4b440e082eb05b2401a043c04f00823fcc7ef80310a6226ec21882d900ea021c8034117a03201047f981172012085408c92b9202504667ef80411fe6045c8048215253e403c29e81190a6204d60be87f2823315a42b081130cc2)))) (q (q (ReplayFast.packedGroup 6 0x195c0c2871c90d734ec06b8d408e3b52a45fe46578cae0614605882b15fe393c9dc870f182e0e8441588550d9e26fc3cb871d1292252c4cd89db18322d3419d85510e961fe426e93208ff3303460c866f182d195e0c28be285431a0415083d5026616640b884c71ed63e9c1d388e705263ba22cccf3901ae3d1a263d3a92bed0f565d08d52854320ac42a88530c621e5c0c58db51bae376457f87e7277221ac9f283a1155a36541508d7082eb061c0ba41db84ca09a413581da82eb0b3424681750d02475c3cb8005074225dc1ea8f391aa63e6c56f8f1287ab035c5eb84c71d5105d68eb913b0c621e5c4bb882b000a417466b8acf159a367c6ca8d85119e21e48b981750d0237620bac13707420cd491887d3237227d41ea932b02ea4652246c17f059a20ac3fc85990bc6215482e8aff2772551c32b848c95ff0ebc59e47f982fe0b343fc859f27f628243ed882b20ba215442991070f5e4f9464f83bf2ae615d446c865724691fe63fc817d142333244ebce271959131e41588550dd618c406b8fa71e8e2f5478e8ee902e2233c09e817b1f3e1cac45842cd859a131c0c087f982fa3052263c2cd030205f465680d7176a47bc664859f0ffd123635d84c6859b123416681871c49123624682cc8ccf1c245cf91ee891b061c0c18ccb0306331c0c18c830306416c65680d70b921b5ca4791ef140e46f466487db27ea441c3198aff23c612348f2448f9e260ec419a83dc859b123c1668667030a376c6d58dd7177228444a78ddd1b29123e1668667030a1fe42478d331ac6357c1d388250b92079c689448f81ae416c82f813313ae3d147d48fa702e20e9c4128de3013617244738329065a0cdc470828d0a9231cc719909312c23c04424848f1ede478a4ebc133161a3d240b889d6961b035c36b91ef0ef63d1c3ed93f50c6218cc88391e3164e166c8978f408ff33ce46a98171074e04cc58688e68ef70c9ca31809a859b199c0c28f6d059a47bc06087088ccf062c3bd8667182e1fe460483a518091fe6607818b0ff2306a4afc61b12bd1fe636b91ef0ff21c744a39093064e302238ec3cf18320cec5f146678cce035c38e8ccf178e0e9c7634bc7990a2fec0998de301363bd419488e121262a3c57787970b2e4d9238ec6670e3a4d04644817117fe04cc4fe88e68e3b1b5c8f787f9178e0e9c38e4bc7990e0c9c5038a112516253ca8f93f08ccf32bc3338cb318fa2fcc0998ef50526315a3bdcc0b0316323406b8c95178e3b541d086d723de2f4c3bd8f2697a7165c5e94bd9a50e147c8f24bd38fb6441ca454bc799321b5c8f78bc71e4e1fe63ed85970ff12f1ea478a072516547c5f74bc5813242a45b8cb7117dd2f0e65883f919492ee66ed948f1b952ede8dc9127188a07cca6390a8976b332c65686d7198d2e7e5cf8046859b0b347ae4ba39aa6335c5d0c0d71ac12e7e75386d71d212e4601e8db696d7078c88643dd87ba0f5c5b543dda3720f748db4b71984a01bc6454b6b87c647725afcd770526361a5a4c7d3026e2d225a6cc050526305a586cf9905263b92427c1370676247c1e748458676052c1e08137108a0ea44a28949161a4cac558879705fe213c1b44b4987520bfa0edd1f103b6436a197c7d3065e1fea5a3cec501b23cfa13ec6b5009e192413e81bf2bd21c625a2cf6f23890a86150927a968731741478c2e898f131c3964b3d877e477259dc7d3065e1b2a59bc28f154d2cce1d08e4f2b252c3e0bb80d913cf279c4724b0d879e49dc3fb4993874e264a544c87b15112bbe4688c96905319244144aebaaae2a42549c7492981114e30a845289730f0425c44038c32100a081c103166504ae2b6812a907307ac5494415806610522afc8390abd2b9e01a8ae6937301144dc4acb8e461c7c393808b0c212b0e9fd871f0e46293c045895a955f040c99a4aa18b162c3a03cd1d300f127860be89e0905f02dc4174a9d86b22aba54ac3611a412a2e43f8e8e95131d2470940d38296034a2d3c5b70b4d10862c5842081b7027c06d4a8790763aea4f3c97b10e91b3639082430d991f86393850b12ea1f843be487588ee279a3e1c8750f851eb61f983f50f592a0e1d388e694b30af449b4a3786163b02500d553092927de045850b0e91279e26f8e7a93af0e9c47382931dd5273e97d8d909393221c6cb49ab8e4e54fa4d3c7df069a20624becee51e2606dc71444d589aa022a42ec6d710b925e61fc91e292d313ac9b146978d2e166c6f7493f836e407c0e6913e925f2404191492d9b4a0fe46d3492b89f643ca480c575070a383a3a7d1c90e9d1a8e31686a28cbb050c16495a3064600b4a7982410cba31341c844e390d60e8427148db8e4e379a37fcc611832333444094a701d632ec06c90da8ddb1bfc376454187520a3c2a047b58f6a561a468cd4519991a462f986911ac90f1e8ee83c72371233e81386eb213d22ce086846a914f07dc2a5429791b255244fd422b87ea0a5a00bc01f032e005c0ca925f04560ab40494899836e451a0e0c1c127f1224660e93f890e350cc0754863a0f216e4328485f8aa6566a271c0d909c521469fd887310561ef40d184e710a20d843d3485d89de1d2a0f3c2930dae079a427c1a7248920b61978990901f22cc4b446cd890a1b32403c1fd27011ffe3ed87f9a20e4fd23f8caa11e851fa6327881a85fb) (q (ReplayFast.packedGroup 6 0x31042ae91ac841303bc82e82090633529c506420983ae0dac10486f30222069c14cd173232a4c8c0c09127016e031c9ee879123c6520c47588f3256622f444d90db01d64f3c0728507215201248f2843d00e5044682e81108413417424f8111a94e1dd2077c2a301de184c82e85f681df0a8c1b5905d004a31bc86d917301de47bc3b7875723ca178c8f88563096e0a0c26c8c5881df027c0eb8c5b1a1609ec482915b25320834100820b23d6449c854861522cd034e8ad86ad015d02c602f818701de465407e805f02220c544f880eb21b60b345a6818127de16541b5905d106e16f405885a722e60e441d081db01a61f6c34e84e705ae206a069c8d101a6213c635411181fa0c545ec80ef232a03f402f818120ba08240888c0b15de21ac0698c8c84132f64077919501fa017c0c0905d27de20dc2de820907420444468833b079e25149458319053203845a64319a32a417471a917303b6316a14ccbd920ba20dc2de8209074206049f781d706d6069c0638973224e10448f18627031a00ec14c88eb22e623741c191ab21e20b74252811f06520d8409b82c5079e234448f8787108903be07e805f030e0c5407741a9842e086423440ef81fa017c0d480ef045b27c407582cd21b503be5ec82b701fa017c82e88370b7a121c104822d01dd082641b8208845b009486d804900220adc0eb81a712e6449c20891e3045a456c2d0805b23d642a4153cb4f153d06a60c0905d07820adc41b85bd035216544f885a701d61dd486d917307220a9c0eb905d034e0b3c89381491206530c8ad42a7906e41742de85a70eea45cc0eb801b01063acc24490a923e24b141a091ef034e241428691268353417441b85bd17b206a4104c86d2792130c2b285e28353009486d8bd920ba20dc2de848507820adc0d48021003e00440eb8181034e25cc893841123c606344798783045a456c2d0805b039247ac854897104124bec273420980b60f042d091eb169e08246cd80d71e1908b6481822c84130f042d0820900b647ac8dc8b4f065a090618c8cd4845b09448b941a9a0ba20dc2de848701dd044651987db256d03be0de9537018e00b41678251072101ee218851c80bf03f41f286ff00bd01563268055037d018e048915a80bf0c543b286670cae2b0441b95370222176c38f872300be273c2ed88372a6e54048ad897d00c616648ca406395820a9c60987630eae47948f7849123c64a7c08388a680bf176c39387db158241747678eff1ec6036486d84c7280e0ab434c915b232a09948b9838326f609048d580ef05d6017c031807b237215d4116880b03525812088c6570eca0d941ec811102fa1f4c06b83d51dca211474841118cae1d943338111055a465441b95371582417477481db1d5245cc3f0877482230d940be81108ecb195c0608d848dff03f41f281830caf305432b90db01d61c9c2ed8a108d733b9406b8ee88caf317406c8a11196e164639385da87cb03f41f280c10b210f9607e865707ca46545468c928ccf477433383151d723b4c1b246679b2a36d41d483151b3d0f9632b82b9031630545088cc70fb6297429283e523c9195e60a907b1421164682e93b10ccd131e77f8ecf29fe429c70b4469969e47aa1f2ccad09da1e4a0bac4ed195903fe0eb82230442085410491eb2152449c8ad861b0ec903f60ba80fd01fd0d5663d806f18450c66aed8d4c81ff2bfc07f9323030a060439794a701d6436c166831906aa157404c90a90d0a0f7406c8c7f0d7230aa1eecc5500de307a1aac71d159a1bfa18ccbe30632157404c90a9181a01bc600431981d6436c5f18c0f182230646048c0d180a0cec1d291b923ba0f3c184894522b64d2c144940a859b302c62980d9191d044625c8369237103fe18c817d059a0f742348aff098e3ce469980ff07ca38447808355132a3cbc2c88f6f12f23d0207fc2ad01fe044470890db215201bc5a38f2f0e4e49fa263c4c7232a166434c8f0106aa2654a1a916b0b221e5c5618f6f23c6195c04d88e1212621e427a93b31f3921e65478f8707f23e8a32bcd531aae352a2ccc0c11531131e14682a7091a04cc6814469a7c60c621f2c337069a46e21eecdcb1b6a2bfc6ca8d85054e46541478d711e020d544ca94351b821644a138656859b0c640be82cd0b320f5426380c11d510b3618c817d1b6a376466b833b23722bfc6ca834905990c6618c818b12520f7457f88d92a92493c5a18c1323290f760c58b8d171e27ea1eccf1301ae3c721b2cf5d01ae3daa166cdb51ae20a3c8ca82a71b0903f60c38175059a060c115817f10f203f428e83d90d320d94155801708d242242c8840f0fe6478c65083f919590f6604c90a917f232840378c2e81fb08ac3ed8a4f0e4e472c68e85bb106620d41d083d707b20f941ee892d0d32005c07e94012112158c31884db0e1656b454e492d813242a40fc8c2e90f31f6ca23465792f23742166c1870599123e62b80d919510b360ba82cd091e49f475480d71d21123e93e8d84859b05fc71283d50b32123c1668fab1e3a20941d8862b07ca076c774448f877647740c19374859b035c2474175859a1a040ba448d82e22a0a150c92d1b5105d6166848d02ea0a8432b887902662ab40c28b33159a321c0b888d111cd2b369d48e2718f92ab6166848d02ea0a8432b8185192e389c64648798542) (ReplayFast.packedGroup 6 0x46548f791eb0e7e10fc5a7810321b609241a280b3018245cc94887791d11040e07b94d50a4901de8ca8043215247bc2e8862f00ee47943a080ff0206436c1a2917304aa06cc386821d02fa1a7434d91b91d5a3a4c682833b14d1040e07980a723ca010c066825522e6040c0d385e6820746543be869b06da456c1328c1e81ff10fc14c91e309223a0c0608c9a80ef465402190a90ba226e48f18035021a01dc21880ff21b6538c45b92b30f3e040a07fc5d12152010c05384fd019a47c412a917301fe1cd413e407780ee436c124c0430a4a1cbc1a281038cda45ca03bc0f70a4a147427e872f096a47c4356807701ff456c32a8207209501de26095e91051013685491ef00be174489380330c4201348ca81ef097a23ac47988f511da237445e89cd1332243407f843129c6436c03b91eb0e7e4aec33c867d033a47c42f5913722b645bca03881704660b9c3c08307061229a48d591dd00e60a6c1d28009058d01de01981ef097a23cc45e843129c6436c31085d1020647943a0807708e6052c1e080f30315040e01981ef097a23cc45e843129c6436c05385d101ee13f48f8803303de12f447988bd0862538c86d88eb25a21304a14915a81ff42a48f7912700be01348ca81ef097a23d44cc88f3117a1e0c31080330ba203fc08191eb0e7e09245a794e32576067486d91f1102e456a124d1ef224e46540f784bd11da243447592b3008a09248b982630f3e436c05380f70199092602284130bea02a413980c1049109ce8ca91ef23d61cfc82e85250a3a1de4a6984c31bee436c1c391dd04e60a6a081c05f224e00cc8ca81ef23de12f44798783117a23b448680ff11d64acc2e8810322e61e7c86d80f70a4a1cbc3ad91f104d60a6a081c10d015246540f784bd11da243447592d100be1744292872f0eb647c4260915b033e50a486d40ffa32a47bc8f2829915ce538c8f190db216247ac3c080f3154901368f791270c4242a42e8905d01fe47940878111097a013447588f5137201149598997133247ac8d1917308ba10c4227805123e21d8c081852121b6130c13f91dd08c3161c2de445d8d6647942e885250a3a1cbc3b184b523e2190438b4111a24e42a482e81d703ee07740f9877322b646e429085250caa118409584250b3215d2028c731253901368f191e5021e17448548621031a23d44cc84510a4a10c41db91d9133a15e482d905f022247ac54f804d0096014486d898f0206190c8f887310cf1044654f804b009e0442228c72f0ee61d8c8f591f108824a7207fd1272152417426e850d23c6011407f81d703ee07740f990b108ba11448ad91b92b321954095881d0b330c440e640ff89ba42a401984bd11e623d445e89990b3217cc316863723d647cc221873d10724284039915b2372012407f81d08b33011485493dd1f7a10c42c780730092012c02790db22b6237c84a83e08a1b449c31090a9006650ec57344c784d2099486d915b040a45ba262c63504ba3cf224fc755293509b686d826d0681121e08194c721b6456c0ef8e6111d60632234c999257647c2208c1fd114622ec95d807329c647c402790db2136456a1f2d04b21b50f7621d840087ab00fc02b94d3043e02521e7c205295d0e0e1c184ef2891045608a8524870732bc2788c9a847347948f78781092208e218cc63327b90a66221843d23d608e685891e2845b03cc86d4111a1b6237c8ad40fda152449c0fb81dd0c523d848ad40b188620894105845b23d6456c8f2873d0339017e02f8185016103be24891e28163017c0c080b101fa03bc99180992152044411691950632152a116c1870561044602f8181016203f40779323013242a41b5822d232a0c6411c86f302220c7c9918181013242a48ca8319053104469918181013242a418c8187183e30946008111075a477218cd05d03de078c0fc81fd224e456c8dc91eb2a4a1954317830f06221a942cb8900847347bc07e805f016203bc11691950e5e08e412a9173068a436c07593230a0e534c31e8a330dca1a9211cd1ef232a060499180992152449c13184bd11e61e0c0c09323013242a482e89732822478c57385df23ca141c075877521b6477413983dc845b097c0c09323013208b4128825b2152449c0fb81dd03e6456c8dc952515aa4b22116c25104b647bc8b986b303024c8c04c90a906d6449c25e80b711d64acc685809f21b60094a1491dd0472456a077c0ef056a46540c388b481df06041b5905d01de465418c9173079e4b141c1822d01322f6485483d51062555c84586fd0ebe54dc3c786110c7e0f94475831f224e07bc893818d1612478a1f2d05d0b7a12d4959899728ea436c9a684c523e2479413586b50e761c6a1ead0a920ba4b1470f860523d62d3c0fe8c26870706041b2838313e203ac8d390da87070d949f78099070642a21e7c0ef232a06048f7955b079e08b404c90a90bda07f40f181f923d6456c8dc86a7069a54921e7c5ed06cb0f0459b431981de46540c0836515ca449c0c38319045a2f1218cc18127de0c6404c90a903de0e0e618829307b90d960c08365045a061c5e2422d830e08b21b2d55b23de03bc8ca818127de0c6404c90a90bda0a3c1ee4319a0ba27c43ba8a0c81df061c15c40b180be03f407780b08413029c86d40ef841241740778c6f063103be10480ef232a45cc62d81db1806))) (q (ReplayFast.packedGroup 6 0xcc3a181ef0c36110c3b0915b184e08cc0ad8c5522e6076c133830923b901468ca912700a210c431491e503de02342f3868b01624f9488e80c7016a478c1f88fbd0d4248d452884ef14d502d682e8847153e13bc0258a6b14de436c9ca934c81634794046862920ba47c43a4873b14d6312446792c6811b10c40f780330e5e1d4434d91f10a9609648b9826b22b20a6c003890e80a346548f29127070642c414c875123c647c431381ef22ce2a7c61f88eb000e096495980bb22e501368549195224e174402691eb00a210c420a861b03de00cc47988f5117a2664a7192bb21b6127c8f84051a24e186c854919503de14943aa91f10632478c5a792bb136e23b40c6404da24e46544dc91e30c4e17443b38525086213740f780330d9e459c1db884711d623cc2df91d9256622f44cf94e312de436c24d849f08f647c405d815b22e5006e02f801b007a01340838051042e096c89980cd253e47cc0098cef23c610c40a590f10a7a1b6c01c895880a300f408391ef20ba449c02881d7011a47ac0fa81df2372456c0b085d300b605a41a591d0811b1744893807723ca075c3108ae923c600ec248808d08622982046cae923c6124401e8107234645cc35983830da61cbc3ae90db0dbe540c8f8407783ae041c01e905d00c647ac0fa81df2372456c0b085d300b605a404a91d108aa0c442ba4051a3de041c31085d100a2479403b91eb0e7a023421880b10bce1ddca63915b016a0672058c05123ca10c407f91e30c4202c405ac9b711da0682046d1eb23ca47bc01e8107234645cc359915107060a8c3bb86d3298e067c86d407795d2478c07f843100ed014601e8107234645cc31086b300c647ac046843108b6478c243818d23e223d44cc8050811b018c8f5803d020e468c8b981150ec647c4320808d0da6025486d805b1a3e456a046c03d020e468c8b9820b0546456c0668d1f0411018e3b984650229013600d803d23de017c2e89195009a065403181d7011a479406991eb0f0207940fd915b2372016c16d8859016a03040d9956f0be60b549dd812b0241034e3a08ae92a36478c12a861f092245cc35986df1386271c95992a30f3e436c3698431012f100401c90f0811b075c01e905d021219b48b9808d23d607940fd915b2372016c0b0809508aa118c831408d8d66042423280830a4a1474369805b0e5e1d6c25a90db22b647c43cf853f1051018e8ca91ef0ba2018c8f28741012e0304a8d91eb0f02034c046929f01de38aa069c43f23c6124483f4097a3de46542e8806323ca1d0401e866d22e61acc04b843101a647ac3c0861504e6179c102915a81a747948ca91ef15d2087c8f185e709221df42638dfc812f174403191e507061e0411c821f1851018e8ca803d23de04248ae91e30c3e19b48b980630862119413e91eb21b61cfc3cf8fdb120a456c45186790c7e044a031c03d021219b48b9919523de149428e84b507aa436c04b879f23d61de4482872511f6044c03140978e5e087ca8d80830eb6095402d91f11bf6034a026d19500364174893804d03ae07b40f881d9237247ac8ad805b2a0e33a418781d3007a0d2c04b4083807a0424a86404d803604148f79195224e006c02f804d0862037c8f2874101fe478c5748781189247bc8939195009a10c48f280ff23c62ba43c085e7010647ac3a08263150a436c8a5824922b6495432c81d50d8e0c54aae40ff8922211a06fc4310c42416c82f84dd08b611948f191eb007606341db873f11e223d42bc91d9119a27344cc899d134219e433e899b0bd2190c32286dd131e4394a34814f0236049a026d1ef224e01348f280770f020e0a03bc62115d2478c0c6849111ea211c4e684e50e660e0c654872723e101368f79195224e00f42e885250a3a12d4026810321b601dc386934f22e63c1caaa826923c6390c71f83f91c8101de2e885250a3a47bc01e9195224e12d402687790e42130c39281032aba01dc8f18f07013236dc1ac818a80ef436c8f59195224e063447592d10122456ca79820f20ba0e242de404d8e5e2ba43ad91e323e2063435688eb132e20a48ad805b1c19006e02f90a9009a010c03b825b158e47ac00d81d703d607fc123929f0366456c8dc91f323c617cc32d82d507d600d48259173235643c486d8191013e047c288804b28c1006e854810b0ba247bc07f8431158e47ac30a825b0086468c0669173014e436c025801b22b6191c7f4827b251a1cbc47e88ff118a266433d80df0e7a479206fc043019a02742e88521096a00bc06f401b84b6010c066801b040206cc2f981d0833f0c848ad40ff833e043c07a91e521b6012c07f419f887e478c56391eb0c2a096c02191a3019a45cc05386b321b6012c0cf80ff23c9067e292851d0e5e1d8c22884b523e226d432082831f9d01de02690a900be465403b81d703fa07e48f591b90c5e4ae416d80c1155643c48f98f4b1e52478a07fc43f0532478c01a913515cd01de8ca90a923de174403b91eb0e7e067c8f2878101fe11b4855858f212a0924060827f9d26138474d42498a2632ba0cfd1ef23d618548ca873f049210c413e90db068a45cc0548255252247c495d8917033d09f68f791eb0c2a465439f8043014e03dc066825522e61acc139915b102e47c43bc92bb0c8209ac29089b5096a3f3a139c2650c8e19e44cc8b888493) (q (ReplayFast.packedGroup 6 0x4b449598783139a06eca8289af080a1b8417982f1014602942e388250b69013625691e30c3e122c67689c3138e4b4495992a3098225c48ad91eb0caa081c95c825522e61e7c1f24023a152004c0119195224e07bc24584af096247948f1843d108d008e009848b232a47bc8938621215200cc0f787ed11ea273467691f1004647943a086df0d6645cc06584328047004c245919523de449c31090a9006607bc3f688f5139a33b48f888f30f0623ac95984ad23c610044b8843123d6008c022804d21b61e7c2199172809b465407b937b0996205c8b9852322b617441328c5a808b032c00940238e5e1d6c36f86ad23e1006e41e821907320dec94f84310fd61ef48f191f306ee43c2009c05f0036008c0228013098a449a009d05d008a097c011803d020e033403b91eb0156029c8d19173009a004c3ab92f72945004e30d91e521b647c439b84b70d6a0a0c91f89d11146004c0eb81f519de058c8dc40138c8202bc33c915b0862082c00940778ed218a4417404d808a097c011803d020e033405390db0156468c8b985d120ba1dbc0318077009a528c29091eb210e574c8f194c70076456c323895f25190116011810500460114130951b23d60c7c102915b0c8e075c31a9195007a174482e866d019a45cc04e80a7105e099486d872f0122014c47e88ff118a250c03d91e501b6037425a84e1091d01eea8d91eb0c6a457404691e323e2186491f8fdb096a01ea022c023020a008c02291e5007a02cc06680a70156454462084e109de310c9ed8c488167008c02291e5224e465401e85d104b202dc8b980b323d61d0c0f8861b01761aec05e8431016a478c1f892d30c66037c8ad81970cb203bc99786110f661c0a06fc1f104ca037a077c19700b61964016888b265e1e3c87895a1006e062c1e0847281bf186c323819d136a26dc96888ed037e000490f40b5a32a02d413480d3950a436a05ec1f107063cec8f1843b108e13843938c9c817747ac30d919503e247948f8877f070610c495d89b5136e4acc47680bb0006487a059c25922e600f482e8ae923c602cc8f887510706115c23380d303ae07b48ba91b9100602f2069c38308622ba48f188470bce13bc10980b504ca456a059c03d20ba1cec13580b308ae119c05a81d703da07648dc915b19d202f60b08574816b517ca4140b3807a01440eb81d9012a016c8ad4051a90623ac96892b316fa0d048ad90db04261b4a022d127232a00f436785d109ba042402291eb03e202d438680cd22e60274053805121b647c4134875527ca14943849087086202ca05ac5d1021201148f581f109ba1b3c12c917300a247c43aa949b0a4a436c218845b04d2027c059d1e329060edc42388eb0b7e4764959899f047625bc35b849a80a301148f5861b03e20144218845b2576478c4db88ed29050146135804523d61ce40f8851d1e7612d48f1923f26f2520a022c767229d008e82e802304be0114021831f158e18d40eb820123d643748f8804d23ca1cdc08591f122b6010c33680cd22e637ec05386b521b612dc057404d84be043c3b7882f0199011601190a9224e00cc02891e5009a47ac0fb84430c36011407a90db009654a40394045a24e01348f5861b03ee01448f290a90066008c12f905d16222c2c059846d008a18cc4119389084e1af49ca870a8167110c14685d107060c643c9875723c647c43208679136e25544b884030b8215e461382ab02b6315464591730502296a026c04d0045014689380230ba2043c3b7811100a102c630494d680a342a4a51804d23d60144318908723e6478c8788b9928721442028c25f20ba4b14383404d84be417496281a4804742a42e8905d0046013408680b100a211b4792849306661aec3bf4051821a479485480b123d6110c8ca8743063e05f40eb863504c2065421f91e3006a18643b0915b040646e402886bb27ca19643858183139211c45d78a9706762e0a028d19523d647c4028822c81630c7c0eb863504c2465410e82072372456c027910123e2130447e88bd219a43c2028d0a923c62d3c028408d8eaa4f92026c31f03ae18d40218261232a42a482e866d019a45cc053882f21b609a402691e5011a47ac3bf84430d761c2c7928c54811b4654021866d22e6098406680a721b609a418f869b05323152026c26921521cbc31a905d0eaa1d9c8f891eb009a10c402891e3215637cc9734051806a1864a71949d25750136854843f0a3a478c5a784b5006a186420889d1247d008e8ca90a920ba449c01981ef004602f405980c1009a479404691eb0e86110c30d876122b6065c028846d07e24b4c31988230ae2109c2aa932f258a04843c7861080a3008c8549127017a0304026831900a1023601180bd018201348939195215202c431491e5011a1c1c9f286bf23e2506c39d827e8163008c05e80c1009a449c85490b100a3478c8f28299232a07bc54f804b045901368549195224e07bc01980f721b601348f5861b00a218cca1884310a32538c9f28469117d014689390a9009646540f782a723c5013689391950c521d9c4dc870727ca478c36091f10c4e45cca8493ca804742a48ca912703de00cc82e804d23ca01448f587430886186c3b0915b032e02c423683f1008a4b4c3198823084e109496286110d421c2c05b8555265e1e3401140b1a3d6465485491e5224e) (ReplayFast.packedGroup 6 0x834a8081d100ce019418b85f50e5a120486084ff01960ad2001c001002647c40038003098a42a402891eb00aa456c0f586412152122c25784b123ca478c5a787370c3201d44b840558002001c0018201063d01460008ac7000500de30d848b095e12c48f291e300760f72001d127000e004c00191eb006e456c0ef848b095e12c402891e4806f001c02690a9006e0004105854b03ea03c48dc404d8026122c20a88f30f0625c425891e28007449c01b80070002004c3b4800322e601340eb805522b60774854810705690156003862900021da48f880130916237c7b090db08620d0448292a30962478c01d8627080101368f8854b044a0834854915b1bf6533c47c84b111da06348f140038002001c3b48037000606d4112854b009a3112029d2992921013608383df0575000e89390a90002001c12990db0096004c25784b1000647948f1915b087a0dd201bc00704be0002011c1e923720b5401190f0800f47c48f786ad0002004c245800723d6190439884531386271c9598997254600dc02690a900a601548b98dfb06821c6c86d84b500ae0f8202ac4490c7218ec8f991e3115a43c2029c03f042e417432d805b22e60d0486d80fb20960cf404a94ed028616741c2404d806e47c4009848b08a6271c95188a313864b44000905d12e2478c026915b03d620e44d8923723ca37ec14390db0942093c03d91dc809b0004100825b253d00de8f880130916114c4e3929913864acc9688001224e1054854803722e60d0486d804d22b6077c5be404d8416015c1f084f90da500de009848b08a6271c94c9127009a456c0ef87ed006e43c2026d127082a42a4000820b051601161289454800f00045638006804746ac456878528b5001e8f791f10002004c00390a9044a449c31086ad09164174083802322e601148ad8649009a436c1a08d1f121231144e68ad90e661b7c8f2872f08ca020c70380991006330a026c62100ae1b4c041843108be47948f187330076255c200404591be013486d91e506824a3c3994023a0ba094405489e4800f449c31091f10002001c8b9802322b637ec02781dd0c920e6c0df40238066188446f826c800f1884000905d04a2000c8ad81dd22ce152c475822325a246e491b841721b6477436a807a800702a40008251002608342a582452a4a07cc8dc8309060e2442000c04523ca01548f58053000e000c0118013232a1d0c24584b1063e478c0eb82050c3210ec8ad80710c8e45cc33c84c7136a26dc9688955037e0004200405580aa014e893919500be47ac0f8804523ca000c009848b00a5017e89380130046000c003807722e6465402f915b03b212c48f1818d11d63984069407782b6000a02fc64f13d9001e02291e5232a47c439d80030046004c003805523d6017c8b986b509620c7c8f181d7040a10ec30c827322b5017e02291f1000e01543bf80030c6a008c01f819523ca465439d87490026417412b891503662a5410d8ead237201dc5fb884d11ae12a41c340558006008c130951a800f01148f28003232a004c2459127000e47ac0f880538962014651891e2800f449c02291e5232a47c439d800721b6014c67c915a800f46548f880030046004c245800722b60764258815b23c645cc423843100a1001e0038022808b021c00140078426346a001d1ef000601143c0919523d61cfc02a40038026008c001804523de47ac24584ad00be18548ca873f09160f3c8ad81e50c8e001c8b9807184aa10ca02fd1e323de47ac8ca91f100be456c13886410d5a1cfc22989c3132e1c6202fc109007e47bc02d8205012a10c430a8453138e4a8c04b40458046000c022951a800f1acc13294711711000e00180070f0247bc8ca91e50e820152001d1ef232a001c8f287410026449c310848b00a6456c0ec805f23e201c486d808d22e61acc13286df1386271c95992992a0a000c3f6408d808a4dea038c74104de452414d92e3226d017e0ec86210e6609c44e189c725a24a648fa80010fd9015600980cb00e1014e8948022800f47bc8ca91270c42008c009848b20b6417c01e84ad0212478c01d800723d61cfc0f887ed108e1dc447588f111ea10c496888cd139a266422991370dc61b7c8f886770b8e1acc35786b122e651040748a07141e436c4b5898b01224f548ad811d024e016c0a58092800f449c01d91ef232a188482d905f0cc201348ad81d90fda211c3b888eb11ea15ec96892b3139a33b48f8805322e6098c132854b2a0a0154113800700be46e2029c4dd00d6416c82f80a901d2436c137805313fe01540dd864b0896258c4c782f905ee47744b391aa809b016c109808280470134011808d2329027692c872c811b42a404391e50026122c2588261063e478c21e808d08da030c61f408d806a075c103915b009e01cc45b88b925a22554260840123e2179421981bf04ca45ca043c4af002501ee1c39424809b47bc8ca8013009a47943a0804500e21df43c08023232a004c95c820722b610cc8b98265018630da038c0c3189101368f7802321524654009848b095a478c30f8045009a47ac39f81fd169e021c4b8404da32a47bc02691f1095a478c01a92b9043a075c10391b922b6013c21991730d66099403d90db0f3e455c7308905116e23ec038407b81ee30da03bd195078e0f9c005405f8d66187c47588f311ea))))) (q (q (q (ReplayFast.packedGroup 6 0xec449941ed99124e1c4d0899b28d21fc43fd41d98b8213bc4f141b987ae4662004c3d70372002441891c0837300241f1908a82af055c62e41a5837206945a88b6a8013061c00441b9834a42140ec908e834b42645a891188013060c00441578522331a004c3d7068e00241ac8c2f07c6055c063835d02960e2c0048359065220dcab68f6510da0aa40de8e37071a0b5c2b285730ad615bc3e6802d01964be49a6833f00d201ac0d28dd91bb6367c1fe8dd0834b04cc0ac88d326560f646f486b882af002408ec17f17f100261a380090306306c83d802f03d900261ae800903060f5c1f183292ada4f2416b85650f9a4be463a93d7005e268475a8d9c8013060c1ac81f706d60ca41f18009186607dc194836b06b20f8c00483d70b0a55b49e482bd0f9a4e1c09b899d265607c46304009826e16142e583c10fa600bc73b93d7133a2684995899b25ea48c43fd815702b200c40658001072e20fc49e89391232232c0d28f5f025a280c180852f001204746b681b908422a844d28422840339dc3f941f783060d6c5fe81f5805e2f8a0f9cc0f0dae305a0f8c1b7060107be60380d718d507b60c18cd083d70e2c52f41e9854a2cd20f3c2e51416098a0efcc75245231820a3ccdf1a4e19c40a341dd807e0b920edc7a526a502162c98951010a539a0e9ca4713f6325a0e8c19b26d106ee40093ae836b49c427886732bbd06ce298868c83570b8c49082e0835317d40d886f32ab9069648c88fb09ed06860d582e4833f201c73f40cd866a033206fc33701bd008e011843e833b20ec366404d840a01320c6c5c903cd05a636383c482c304dc48f414f8abe212c40c412fa4561fca088c3610f7e1a5201ac9fb10f61f6c1b08111020e1a6401a40ef8f2e4afc0778108806b41b43df940105fa219401a412b8a921fca093c37d0aa604e41a1810882231a6408841138522044a090c3b10c5504262e1810882370cc413b411585664622089c4e90e2a285a088c3490fce21ec6c890bb002e50043d887bf04562b2c01a93f8821f05c4278946e82131264a5c410790f63642082c5290b8e2582081c221103503fe1d38ebc81fb06dc8a240fb91c20ca48498aa3034503dea139285102903d619891d481e30cdc03780f0800700c400140f18b12203cae140ed8fbe050c1ab8322806f173c09e87d301da4fa201ac037006903be42f8a0681d3174406d40df829627041988f0281b734dc64b40d3a3f2252477840cd8fa64f3205ed5cb11de12ea05dc2930b920eb40f385b311cd02d63d084f4815f02bc61d40b3ab161fca057d1d3180502b6099848c81571d4c3a440a3938210e204ec3ad248d025e38e8be2812b0924663408d994a2aec658407780ee13ac2708f4e810f158c2b7910681070fcc1fa84d480f7134c267842b287d01de7a984df1ec501d62b6816a80e31bf4467405d9056528202cc05900b9019e401881102c24ebc00d40658a461074292405f8c5e0de202bc42d207d014e3d88aca80a330c41b28c94809f2e44119404d807e54ba022ca05064500f606592b8807715ac2dc8868806f20dc41a8c1d2976071c1df40358ac6159432f943e806702b41c94023a15611649bf401b812a02642cf8cc280273004617802f1865001e82c904f0a7a3f9a001c15116a900060008003000e1d5c35d8023098a097431a90a90e0a006c8f5801303ae07ac0d9915b002251f2009c001000e008c01980128037193c00d4033898a42a424584b1158e0c7c8f191eb040208540d48619006a25c48ad91b912a61e0c4ae804f0c8e3e02011c0030002001c3ab801320ba449c01181d7176e00cc85494c722b6077c8f586291c8a1e9c8ba8467100615d401e810702c100ce89386bb0eae01ac0ee81f701fa456c32788df0139008e00380030002004c01190a9224e12c48f186270076041c12f8757056a08948f5836f006d008e8938007002601148ad802323ca013c019848b0962478c313843d069d01168938003000e00040098659071e120401190c103a2083402691ea8047021c003c0030002004c8f7800723d61854245804522e606443598051224e096c02981d7048e4a7c8f991e307d6015c85494c722b6191c011405783ae4a7c8f181eb03fe25c48ad91b912a604bc16a88dd21e246ac1748f5e80a70144893825b008601148b9861500a642a408394c7042e456c94f91e305620ad4397876323ca10ec7ed90db02fe0cf2029c051224e096c245805322b6017c8f2883900ae26dc8dc8955042a25c494f91e280bf01148b9848b095a478c1ed827b155e436a02bc04f1072110c4de88bd210243c2029c06b0cb208040e8929f0092478c5a78971006a44d2028c04522e61acc24580512152531c8ad81df298e456c323804522e61acc30a8d1f21b6015c1f084cb23ca1cf436f89c725320682028c6150916105447988f50f0627344b886df23c61cf425691e4800f000c000800722b6193c3ae91ef158e449c02291730d6601440eb81dd21522a1486d89c5120a014c02f91e280a700ec0294051958e449c02291730c42193c3ae805121b6398447584bd031a42a48f1822500bf117c3514051808a45cc56391270eba03d402a91b900a22a148544051a2ce23ac968805080ab088c1ef82b880a3013c01291dd04f20bbc0dd40458d8e0112003c0030c9e00043ae801320ba) (q (ReplayFast.packedGroup 6 0x21043a74157847e162c0a387a11675051e09a823f0a6206040c2818718062f9c00591d31876151c41b86c8826b1fcc09a81851d3d04d66c181350f16002a09ac02f1d462c6458b81571cae0eac3408047026a39a49f48275072a20949458d011aea27ec750413582ae395c41b819f1d42051c19681351a01067e0ab8e57075604f40178ea316322c5ca9f887b0e3e1c8c4fd89cf25f634042a584ab02aa03d4742414782ae395c72187f3075626444a681c5028d05d6340804682af1fcc9a28e69005e3a8c3408047074e3a5c0a3c17d1a0104ee5768e4881eb162407a400183060002092c5052acd04761c18ca102ea331a08dc7dd0fd1043e0fc904c802b0c6c3d6400180021a0400089770029013e0ab8c2e802b013c00a8c06809f061c0008701002a05fc93e91d70f2e2f8c60c8c15182e303c3e983351df50056027801503d9013e027801503ed013e00a817f00021c040c392cd1746475c8b8819e802b05fc0178001259a1c0493e81d9190d002637d831b10e100060c380151836002400081e9002a305402785850b86043c00a800100120eec43f850f01960f9c387828d2742268c4ed8c1710ba303a027c015009d043e00a81251831026606387b6802b043c0a5801514ce298c0928cc900020eec83d887f06a2320c62e94fd19420ecc6178099215d043e08e8015824a04ec6688015026629f453c8001023641ec1a88a81199e322410c8ca7021e1fca09dc5c3000200241dd811b063a04ec83d887f0a1e0f9c387817f051a0a7c0658147296226744d1928b13b606d442e95d1190906d663e93c118ad051e2e183bb0a1e1c3c5fd8a1f17ca06d41a88bf0827700049a285c3027652c44ce928b024a321c9e08c60827704940bf8bfc824b04946658125005e306a092c0cb0352000408d80cb0782160c2e1802f270e267c8498125041204ec6978797181e0fa4604413b87820004065811b005e170c2c19387133e424c0928203181e30243f986d7104a10a2092d3450001046e00481e88003061c0004113824a048c44e404f82fe2f8a00ed4850ddd00560bf8bfe8003000463881470002305408e907b001221fc0bf801d194200240278015185d013e0eb81de803b31745318a6710fe1f6c2cd847f1516444461780eb196e0cc40db80d92191005614f81a7002a2afa000c00118ee051c0008c0720f605fc5f58c6514323a5a000c001028e41ec2a48c1b043232240b88932802b007400a8093045100060a381bd02fe152400487f3000230140898c0d02760a9408d8c01034e1a64027411b826e046a09dc1470a921fcc43f81bd001200046028113181a170c3ed8c170276300408880cb27ea132460741df866201bc3ca4113944a288443f87db08fe17ec85d8a8b1802198460b8113182100062a487f3037a04dc2e1887f20f60f0413a94b1147e28ec51e8a3918a20a144ce930502aa4a2c0b6816f02f2380c06a8c7f151631ec036889d127a0e5c00041bda0f605fc2a48be303e22fb20a3c1f5199207d466881f503d6077c63a81bd0b0a4e1c4ce928b0402051c6d6420184ea321a0f5c17f03ea2ff20dec009246614c4ab688370772184c06580c705a20b3c0de82431dda28340f587c92206377a0fac1f5182a08040fac1f5005e301a0fac58303be00240fa802f1836084c44190e30742086c9c342138b064e1c4d0899b25ea47e496f8e7f0b1e198403595430d51077e0ef8cc903be3054100c0d7019632b20efc20119a2080460c820118ea05fc100833f07f62ff413a93a1133e25bc4ce928b190e084c0b98ccd03be32c42d884ef28b908060178c1b005e08040fac17f03e908061008c0684231b5c10894d6843b1a242ab421b9562268210cc9131911085e3ee859b0a89085619290231201084e0048ed0841f06ec760420da3020dc48b2420b8b8216fc27a420994d23732103c0d7195d0026717800883b32ff46588ccd1832076463041a993ae3052004c18306ba002466880091836061c082c02f1995002608280091832041410380090196061c0bf82a517fa32c453a85c904123182004c0cb07ae0f8c0c3800904160a945108a2503520bf2105c02f13ad08265388cb11992278c04684e11b9e32ea103c009030e320c643802f1811067e7a3819f1b5504161ae8104840729a465741b989de1db2082c3470209067e06b8f38820b060c0828c75030e041460c810519a200241ad810517fa321c13a8cc8820b060c0c3819f18ee0d641ad819f17d604141948c7118e6207c9eb89a11336308463491fb0fdd067e0c38203182a0d6410181b90012067c64142038372041401783590652305c10189a127ae306a101c58b13361134918960323f635aa0dcc35b17c60d6c0178bf8820b060c0dc810503ef061c66441b9830606e408281ed830e31c20dcc10506b606e40c38c14837307b41ac81f7033f162c1d8818707c60f7c9f481b911c6266c97a819f185d07de0c38bf883db00240c38c82820b0d6c004810503060fec2e8833f274226749458c8718ea051e9f48c18820b0d6c1ac80090652060c2e8833f03da31cc6328c0718ee05c44129387133e26844cd87f32126170c2e587a1028e51a446a92650be2076c082885b10864c4c3e787d1024a1ac4571892683db1f4c0f681f7005e4e1c4d0899b28d21fec6e986711add07de60d81f182e2) (ReplayFast.packedGroup 6 0xcdc2a5805318e638e425d8e5525c23944278817328ba394a089ce3915fa0a3c149854b00a631ca039c0890016018c2c285cb026e0cb4096922b223e26744d089a925164cac97a894f16ea01cc5bd815d075648bcaf183d302de0694091811301b9048e0c7819305f5044e592843515ed0376025812300624cac294813702262294461891d01ba09bc0b0830281bb23f4025932b01ba06fc4c78303083e06f20dfc91d11fa1f543eb82c505f606f60f181be834b018c044800b00e62dec096815d037a39dc56081a4837b066c0cc8b03106e0e420d2c0630112002c1968137223e48ac4ce928b2bc6012c917816f1352253c1d583d30b0a268497a8b75034a39bc5808b050fb621ec089803520da24142a585b9106651d40fe89dd049645ea0d2c0632456002c1d5899d2516578c917816f00c60cb409b911f009648ac4d4894f07a616144d092f516ea048c018899d265606f441b828d009601ac7248af315ee21ec029953f0226152c38f9501120a07f40f181a5046e458489e862f0e8d06f61e9854104de152c18182fb00a61f540c982c5165a4d720aec0630112002c0398b7b025a39dc91589a9129e05746bd8ab71b12014c6bb85410a9505766c380630112002c096922b1352253c0ae407380c60224005812d245626a44a7804700e62adc55c8a911b0e057621a8d7680e7011c0318585001648ac4d092f516ea048c1968137223e00c44d4894f133a4cac9458529092e0eac0178665245e578c1ce816f127a24e445d80730d023ab45958aeb1cdd04b609681350186018c2c28ab7157236042e093a11342266c0ae80471be21f0c6c492df23f2163c8bc415d80c61614044800b026a030c0968d810b824e844d0899b133e25bc2988b7b1af620dc2de84750a9236243e987f723f21e5c2c7854d1afe13ac9f0412d826a0224005832d026e018c2c283ab005e05545548159006205740239387260a26740b7816d251604b4af188c7009615245948b2d112905962a48eac80e72374460804b065a0f4c09b8585086a4db406e816500e64c9c0b0c2fb0faa0b120aec0630112002c01780c31be22cac5978e950f863ab40948e4882af018c6c39263153635fa044c157030605740b08c3902960f04044818300c6312c61d8275008e1eec8eb41618306052c1e0808902ba3b2c6c4415d80c600bc60141578782052c0448531077217fa0a3c02f1a0d044687b924c81fb15e42df8210815f135c26c84850ade10ac97d814e80c7018c0c0818517ce044405783bd0b4502be031823f028e03f40058185015d04460318185022222046248063030a300c07e800b235e018c07e8147030a002c62d83ad02ae30e20a3c063030a044443e8c4a822304445e780628223057407e800b00c608fc0b081112b6a0cb40c28c3882230444031816102ba173c0c28063047e30e46259223028e1e849b885d7083230fa088c16102ba03f40058063030a06f441b953718b630e4088923d0526152c0298c488223002c1968837146613740c287db0b2e08fc41e89e90b620444a5394ef256e0adc5ad87ff20550586031831502c206f60c28c3a82c303f4005815d00c608fc1ca95b50136474c19b928b030a152c4a28c5b189615746ff8c4882bb2cc40314111826654f49e28c4281fb061c031c0fd00c6311a07ec17d188d03de1ab859f02861524764813501ee1e5c3de93b3008d03de172951b134d01be34e815c80c736141ff8d03163a2c8403193451cd601bc023868115223aa4a4395fc80df340c03193451cd60f0458e8b212b6a474c05683371d52152c01a948680c7340c72c832d00de011c031942280df20f472c83ab1a060cb458e8b1b163e2c843408a911d523a9c03781d701ee521c1e940f78fa60eac1968133128a2524945932b13364bd488a922f2bc60bfc92b92df246252d473f816102de05b406a87850cd200c492189ee80df0f042a5836926da2ac44a440639a064d1472c83c1008e03dc088854b1cb2018c43d80fd0bb61c8c62d8a99039e2262031c54b07560cb40998ea700c64db44a492f501ea3a1c623859b01862e7c384806e81ef361407b81119d52077c0c540f79b0a002c681832d1bda39ac41e80f70315014e43d8d910bb6044402941158a9204d2056c395015903f607e82af188d03f658e8b2113f6340c0998681008e0a340058c47055a152c62d8337075a0f4cada89451cd64a2c41b84bb13563a6207bc1e903b1018e1e08ea70d02011ca0c80631a06167c07b817d057503de2a59183072a39ac9a28e59127e316a031cea728320f0434080470566018c8c1901f1d220e5473588370d1a3a6441b901f231e316c71a87151902184a037cea706ba0d841a6800b0a96506472c82b32056316c0e680fc80c71a0424583c1163a2c84031859b27fe3a9c5cf870928320452031c54b0d02122c2a481351d0e0fe403780f710f63a9c5cf8709283219cc27690a3037a462403191cc81ef03dc8e241e989164d1472c83ab065a152409a813306c207ac74381e907f226344a783d3051a2d1443d948683d70d842a492e12b4e3a6475380bd18b507a61b0848b0a9204d474386ef07f21e5c08382e5173e1c244dd91c283bf035c0ecc0c31d2106f6218853907f24804a1390ab1cea0b9485e836128b106de4fc936c836b170c1ca84b2829f0d840a7419f8f2e))) (q (ReplayFast.packedGroup 6 0x3a940a68008820317e4752848b0c0e03e438180150c16018c3e5808b07e2011c5c981010dae145c7238b3916de46ec11291a08203018c5ca8b8b170656545c940f9802a529c04540159d4a018c04583f5008e041c0728015172e2e545c58b850f421ea45c189d31d4a011c00a8b9700c62e545c587a101ca2e1430585f90f96181c381889325b22e4a00ac01501f102d603180b5177900560838ea5025a040400a812d01ca041c08a84f50f42160c04593870112267c5ab90932a26471c5b44115802a04b404583f5026a27dc87780bf020e04542c1874909ba17544d0899b133e424c5478bd102761ea45b6840916b104ee5b2840916a504d600a87270115005609a80150e1e018c0238ea511260394083812d038604ec56940b18162217209dc2930b064e1c4d489a3129e276c6ee882d10ba2da418a8b56826b00543878107025a160c0728ea517be2efca6b84ef052626a44d1894f13b6575c3a6939715e219845d89561156604a419d8b6107a64d141d28b7e820300640158027004200bc56b40158f5a1d240808014825b039408380631d4a011c04583f10c0e17e45e58be1177a15e4096870311262f6c90a94d70dae0a4c4d1920b13b60fe442e8baf0e1e141400a412d80c62b0453a41159d4a16fc2e18bcc820f299c06180a081ef3a94031847d17b503ce2f092088183030400540e58196002a050c0630da22f5a004c08b0c160fcc2fc892b001249ca031c06301070434079808280c7018c050808b0e8a299a031c06301420394045860b0c1e17e443d89ab159620dc68e83a1147e3a5c51240638142022c1f88063249629f2031c54900c6006401080a101ee024c07283f1149a29f452a87f307f2221c85c82ed139228a207bc08b07e21a5a050c0a101cb018c50f40a19d4a0284045887d0fb628cc29992b70b2e53bc5378047148e289453e8a550ef628fa050c0470316018e04583f307ea008401380e50456018c07195490a66060400580cb0a4a1694230800104560b0c1fa85331282180401081d501f2181c013824d075e458c8a0827b21a1018e5b780478002002a007c4af0bc5002e0058047001e018c0508be7180600bc9b38c4a814305f40058047001e0284031802f0d02341a050c00f02fa334a005c0a1001605f4601400b801604d40508063038615240be8c4a8143003c0318cd3028e0454005c00f01ee002c6838063005e334a005c00f01ee2f9c031922b133e424c4ce89312516170c08382e703064d14669800b19ee05c44c99091074e20941ca92bf2af623dc1bf837d02722124050811384d254149728c3c820f003c07b8063245626749458cf5020e002c83d8cd327d233da083c00f01ee33d4031922b1352253c4cf90930b86044c67b8395257e0e8c49d83d10f2e0cac2a581072b6d044e3ed800f01ee018c915899d2516170c41b8cd3075648bc0b985b10b6633f40968d050dae044c3cb80fc825b26ac6798e0319fd044e031922b1352253c4cf896f26da13bc2a5849506c24ac41fc8cfa81ef018c91589a313b6267c849899d251605f45168a2b02fe300c005802f18961f6c2cf836313f6312407b8c39075619949178c3b0b6605cc6208c3709de03f40c68293033d03de44b80f7187502262c187d927ad01cead180b9281d01b63df87b905c9003e007934500e5003e039800f001602240368183187502260079185001501b6031858512ee011c9c3899d25164f040c18c36801f003c04480630226011c74b8ab90226011c031800f0b0a0e5408487970112039c1948e9703a20cec2e18a5b00da0f046c4803516bd044e00781130676018c096813321224a2c4ce922b026a1a045958b2f02762a4454d816482771a046f98e8a825b1a046c4411380da003c044806302262adc09d83d3129a2b6c915812d026904ee55c8a9116bd04b603185852742170455b8ab91b021f0c0ab411380e6018c09981c52a72476c84889352516267491581351be20a340b8882b028a0d243f18eb70f8e57549198add0a9a0b84a1080b90dd20fc420682bd0c2204ec0e58381038e2184135839e80db018c2c28089001e152c19b80e7008e1a0403640e7a17e4e1a036c00f00da152c04480630b0a36246bb89ad129225341b38adb1afe48ac9d081350b82498c6c0406d8a960cdc03181332b6a476c8488047051e4a2c4ce922b026a37c409d400f8112018c2c28d7b026627e4007854b066e4e341e9400f80c635ec0178e6f011201cc2c2800f251626749159387026a37c4023400f9876018c0e28a0f13be54e4099858513f205549cd81790b5205bc0b6800f07a60a3471d8063005e39bc25d95cb1cce39b4285887b0d3252ca007c3c100c600bc7378b0716060b9c01a8e6d1c760a4c1e08063005e39bc34080470a9204d45838b03006a39b40ed8585274226844b2899f0cfe26740998b05160212ec06a8e6725c2398c278806d113a228400788a5138e4abc15f81130e221c4c07389b313aa1bbc421852d02a2114c985411380c621740618e64811357c46bd83a51aed01ce03980630ba202246984073811201cc0898e4d1af2002c031802f074e397474b8174822701cc0318d79005e397408a80730112044c00593571af1044e031922b1352253c4cf896f133a4a2c2df807315fa02240058d79026600bc9cd8e5d0b621a04023811307a6) (q (ReplayFast.packedGroup 6 0x10402180e5032a16e42b485610312413c02381cf034e069442b90650c3a210411f81e92482270c959879f1fa6140c0f2846a83d31cbc12241e58a6e15a42b0850300c211bc7dd8ffd02ce09220c4c189000e0794086c10d032a14dc2b4856100fa11aa0f2c5310fe506263118243008203940ca85b9008e073c0d381a503ca215c0c4853d10821acc11f824b0a063f243cf8909139a07a436e84910e7e3fac2328fec849715a42b0846f08d6059c122424983c6276470e42458bda326414a8cce847f14dc2b48561047d090e07281950a6e15a42b08afb047f01f4459423d80b607f605b802c83cb14c406087f282cf1d6c3418d1680eb419c83a861f20ea1cfc7ec86b30f3e24244e686dd03fa059c0f28fda80af01d482a902100ae415c39a81e6847752f460d408b89ba022c92a811c840715b42b48537040501a62b1856700d108e616f85e2846f161486f80c8846721ec3ed8597130a04d440d42318e1e1b3c17a407b935616ec43d8727151201ec2694087935616ec43d87270a16582c544807b810e01ea0f8c47709c20eb406c81f102f21bc42ad8478845b21cc02e422b90fa4fe2114c5c10f31054e0a983d2844f0f040c542018c1a08020f6c83503d9088e2c0896881f317d407c422195ea009a07ac13701e901860cb8060833b06fc0ce41a186be06820cdc02115d5060e0cd878f014105a61a5816880a70794139403580a600d2033c22700cd01ee03d818283ab1f7c0ea421b87f225b44c18ac90ddd08664f380e084271fcc5f983f917e1084665d86d91831037eac487f28147028c25c843901be3502104c047192d080e034802c83fb400480188411ff5059e2dc85b703fa059c82942018196157a006d2b311ba0afc160800d0bde08f2030c0a700c200b20fed06f0b7901d62b0807483ef20c441041f58592515a04ac7df012907c6945899d11ca25ec700854f21d507b636193f882cb0c14185853b10c605920afcc9309de325209cc15f0315044e43d8df48213161433140ef81de4c92052c825132605c41d385c30af248ac33294510212267494589312af6424447b837d06fe029409c811283d7030460f41e98c3e22aa07cc5fd090603e20f3c0c117f5002e520800a8133026400541df83ce002a0d5c1ab0015017602e800a833b067400541db9a32002a0b4c169001505960b2800a80e301c400541d9a942002a0eac9e1001504b6096800a83a31bac00541cf84c2002a0d7c1af0015073612d800a8397097c00540c7818e002a05bc0b70015069e0d3800a837f1b9c00541bd8546002a0dbc6fd001506c6379800a834b06c40054193833606541b182dc818b0314005418f8182331a0aed34518e501ce440815c8003000403940af800202ba04cc001013102160008084806b000401a414f8002053a03dc00100f5060e00094da808b00040224175800222420b4c0010cb9059600086ec80e300040384161800205a20aec00105f9055e00089ea82ab00049c7414d80022be20a3c001116101f6000807c827700046484135800222ba096c001081504960008826822b000455a410780022a42080c001109503e600093b681ef0004a1940f3800227ea071c00127fd032e00092fa818700044ad40bf8002277205ac001213d02ae000926881430004308402d800200b204ac59f1031024e81293ad1fc1022e04a87f5011613a4656408b8fea32a2041c6f70015018e93e800a805720dca9b402784c6002a010c8312a6d006606e95e2802b04f41d58579036d00262c2813307560cb40aa815880033a94023800107e2555400a8ac1004e011c00480630116181c30085f90e060064010869f01062e0c5cb8b85172613b433786d7241e00ac90b408380320084013800900020fc4aaa8bb3014200bc53f8ac504622b4a015c509112500860008063024a022a00cc00107e255540008bb3004e011c0008063112655dc000806307e2006430085f90042163c049811d0d3e149490992052186110452640278002030c0239563002b2ecc0c5400980c6020c53a4001800200540c28ea5004e29f2000c08b002a00240c28181003200844f880930bf2180407c80630d3e00043058ea50f960fc490d90c7241a47cc2208bb1072a2e1c5b24009802a022c004802b0a0e02aa015c009001617e4752860701961c0a004c01500c6022c004802b234a145c28080e28057000475280630012005455e860b0bf21f2c0458b39005602d45d48baf17621b5c1b98b8723da0e545b240b5802a2af40048ea500c600ac1f88b87016a2f845e68bdf0cde0fe427680f323fd02d6000806307e202d41ca80bf0dae479c8ef83f9179502fe30580630bf23a943e583f1179203dc78d40b580c62ddc5bc959516d900ae2fc801501162ce4000860b00c63a943e58bbf016a2ef45dd8b9b0cde47a41ca8b8716d1002600a8abd0c16018c2fc8ea50f96022c1f883f507e6141c8be87490eb22ce4004802b02022d7405f818514a902fe1fc80be82031e2400a40bfa406481c2218a85216d00ae00a8185004f018c05f8a74801300542e88ea500c60064015802700422f845df80d715ad00067528001008e2e5a000c0470002018c5e08b9480030054080800100122af437c800a8013011c5c240018012040400a860b00c617e475287cb0c0e2e143818001110a2c5490e4009802a) (ReplayFast.packedGroup 6 0xae434381750b2e26fc2eb87ff0fb6014c01380230086000c0338e471981014e05481608053007c43e8597032a066401485d700a61ffc013810b030e290c2cb887d003e014c01485d7033206543ff9233065200ac0c08027051a015c0f38ad117ba01245b9405780a648cc1a6802b030229e40258a3a80a71ef44df404d86c20ae2024c39501fd00a60c2818710a2290c53c8549005606140c080390fe628840248a3a803f21f43ed8597294e06045199281009a007c3018029085e014c3b187732a7e21bca008c4d061a0522029c199032a00a400f87db004e3b9c9198c4d069a0522026c05310fa165c0c38a33009a04d427387bf077e01ca029c8372a6e1f6c2ed87230e3e032c10080bf09cd01361a680e280970e5443e80390a921fcc0248c07065a24ec8dc894712920d8484992f518020c9c07a8c0f0bae3032024c09b01f656d2022c7970f42037a01cc0410ba200e407280968073011c5f7804117c62fa401c80e5294e4a045f98bf50d0a2fc443a8b0f12fe05c44748bed1c06261c5f540398082011c5f7887d1466165c3ed8be317d20eb401c8bff03ce4fbc0228bed02e220941ca848d282e46548ee905d031a04c45fa802517e64d7c4914045808221f451987db00924adc298804480932f8c020887d062a2fac09e8a330fb625d499a883709ba2fd43428fdd1cb50116020887d14661f6c4ba93351dae497427d92b72822084c8344041808e062a01fc549025d00e603181e7008e062c4158a1b0ba226fc43b8be310aa07640e881b717e602d406b917717fa28cc3d784dd17d2055c5fa868508ee138c9e28171027a2fb41de8bea806f0e54604402d8b3e1f7c0a18ec911b20b240fa80ed040a00fc02d8168800b288c0168005005e29ca002c02d1446001450a83eb07de00dc51e803914f6170c0b980f314a629b411486d709de280201cd367000900de0028a23006e2914016852b07de00e49b38a7a807305c42e585c3237a20944ce8961270e23843d1403782fe00160168a23143a161429583ed007228d40208a7b008a291400292cd074228f401b817114e649bc6f887f2808b00b42e88226808300e451a802d144628742c285d10b9614ac1f6938704ea267451e842114e641ec0c540398072291450e8a23005a28549a28a3d01360e9c084928b1d2e010453d8107008900e60168a23143a161429583ef12ee29ec2e19387133a46f401c4045949613c45364041805a2674ae2922b14a6498c3f9402d94460104539802d0d0229ea016c04514da01045398a65030221f450e8a330266137401684fb0bae295c5258049147a19ac51740498fb60fbc41b93c501b228ba016ca65005a29140c08a1d008229cc43e8a330fb60114536883d0b2e294c3ff877b0dae41dc51e883712ea4adc6604045808229cc532802d148a28541f580e5111e06043a2932314a6287452b8a4b144608cc09980f106c2289a020c0e514a6035c5114039a68a28f2016c18714c900364fe8c98800714c400180e52155000e0168045034e011c02582db0ada00e4933802d05b216e4121824700820e4480f8fe1203a3ecc1e583711a523384195800d000500e60e780390486010201cc04b005a069c022803f05b2065429b8191048e140c7f09025203a40ac7e6811f00720fac1b8809f1a16241444e804903f9003600688c6808b0734810402d80960b6c16c8431032a16e429b802d048601041c88503039e069c03e804508ca01347f3904f1fa2415482880390c3e1e7c248880d12090136020804705b60b64072804d06e240d481d9037206212441e48c8c809b011c2dc82d907220b6c0728c79079241048219047092231f2022c1cf008e0654281804500a63fb47f28fe306e20132029c1950a06015c0309035207240ec7fb86190d661cfc0294061808e15a42b5856d0ac20dc40308fd5009a1ff2030c371008e51d4482891911f61294030804d01223fe2030d04505d63ffa02bc195007e14dc11e404d879207ec70540459fce413c82990331fa2415401c873f0c2a1e7c3598053120a3fec4658d0f009900b6121804b0ac215a4235846f005a0b6c1468639032a069c0e7816700ae1a3c82e402d808206bc0d380470b72012c16c839105b615b493385610ad211ac237863901ca065429b856b039e059c0608075014e018401680450092043408781f90792028c67181511fdd043e7fc903103c60dc461140a383f20f240518e19191a1ef436b81e8821b3ed47e18fb71f5e0dc413281e105d62b8203ac04b0ac215a4237846b05b601040ca8639039e059c06081af034e039429a80b70406195405086170d561ef44028fc700ea3f5c82381f90792455a03ac10f0bd9012e08681cd022e090c8169059039e41d42dc8857034a069c023906707d63fc401c804301ca06542b4856d0ac201d4237846b1f8a059c02582d524ce41240fc81510792338a025c0410a6e40f408f804b1fb2018480181e30bd9012e0c8809f0f3e012c4834075839a045c8338243008240b482c81cf20ea187c7f88039086206542818fd904d21e7c48292b32546242c200849120d61194838873f00ea01340c48163209106260fd92ea822f090c02080e5086214c40c48093204a13d40238fe10db61e0c4e58623204216e40e7885720562104359849106ee1b7481487eb0e5e045c81741898486)))) (q (q (ReplayFast.packedGroup 6 0x170c915899d133e4a2c4b7805b1eaa01dc7918173268a3d34afd8efd0dae3b3404c922880ef011c05f80e3005e3d5c2a48f5124562674945817d053a34e202dc047017e038c6d7802f1eae15247a8922b133a4a2c0be8d390f56011c05f80e31b5e00bc7ab8b81010e01f42a48f51245626749a581730bb63d34387807700b501d624084fb00e902fe02381851915017643b805c806b038c0178c0c802f13440cd80e301f603fc055854906d6172c1d5813d002e05cc105802b0fb6176c43d80870e3e1c8c03e80cb040202fc40988150aee0ca49d089f907a62674945932b245e2d9c701812302de3b846868edb167e002406e8236802f011c080869906c2005c01a4101875600e4613809f051e315207fc0c118d103ee0c980f281eb069c0ef40eb81d602aa078c17d19a903ae01780e281d305f465240e38182328206fc395064e0a4c6b340c7818e07f2069d3451b4902ae05380aa8187028c6d240ab808e02a4060818a815305f460640a7830a3032051c3a51b2501f664e807d030a3de203ecdbf014e3cb403e8f7f0386028c7be407d8d0201f2053c0a900f9028e05380a3193902a605580a91a8d02ae0be8c9c8153011c7a780a9075a3b62054c1330b0a02a47bd89f9008e3d3c9a28f09086a3b62054c047106e2e747a784d101e6044c76c8f09006a351c1d0809f051e3882053c0471ee23d3c5ce83a702e21a047bf8527260a3dec0798d468147028c1168f7e8147011c0b98f2d02e23d3c1d3930502fa351a050c7db10c21ca439580cb1425027e09e8585065a54b204ec183015502662d8849a806748cc415885327f6167c08d8032812b011c1df409187862622041c7a918f901f60178f7c80eb20ac43b823880e7065c0e38146804f061c44080270106060403e8095001e01cc41b802b2a8a06fc0d882d1016a1f2c08a407381ca003ca53932300e61fcc03a87a1081e1744048888d059614d43c694a701ca32fa048d1f3241a0e5404882a080eb08ec03a4095a646025204bcc0901a6301a03ec00f00f9009e07285d1001e036c9918027012b03944b94091812231f2013c00f294e020c9918181007203942e887f3004e32c464d8cb31952303c8e985cd18fa261c2478c5703de106404e40278fe614a4013800f294e020c9918181007203942e885c5012a30646088c0d1836173423b841b09be086c1ca84211812261c0f7409583024c8c2e880e5294e003c048c0d700e5020e041801e804f529c0078881004e03ac10890da804f0244440905d25020604a53818701ca00e419d91b9012a303c6088c0d09be47940138c0901d6301486d83a523ba0efc184915b04de0a248ca876323e1009e0c094a7001e061c0728987141a0da43ba81a7037a009a04ad4a7110203942e880d701d6123c86d4091801e02060c3807d81ca03a2039c211007232946588c19197601cc63040758072318c6598c1b197a329c039c3ad043101960c0808100c9019e0ad801e80c304dc149851507524b7202fd37d0fe501660a0805902d5016e3ce94991d9a03646d7402982fa00a202ac3570129014e06089fc809b035c62b404b9926290c605818b005e074a01ec6bb016900ce89c86bb018500a664b8181192600bc6054023834e08ba00fc8772271003e0c3887d1466165c0078185004600a400f87bf0066032c026887d0b2e003c0c2801f043a0ae2019c7db0bfa20d40ba82b9155e1b140198361103602dc06385bd0b42080a019c2250205003e0078023005221f42cb85e300aa00cc01e8053004e1ec43df80f704423b4c3ba84a3070d00f60078033004e02a443e87db12ea08ac41a824c806721f42cb80230fb600cc16d881a8067008c31c887d0052202402a85970bc6061400f87b103da028408090790c9e194c32882170b76012c01984db007a147a025c0230f82202443e80290c721ec42cb8185030e003c2f1805503da028410b89bb20f220dc0a686510caa040416c84dd099a007c3ed80430036327c04c80e500b6012c5b88c8d00be429498f8c731c320cc40f3405f991a2dc466781e9168242ca025c00f099a061400f804b2b76333a025c87d009642941e490a88097007c0c2806100be0e540258c7318620cc48a6404b830a012a030d5a903cd017e1aa8bec80b7463c8c990e7213208340a88bec80ab008c014801f10fa00ec02a811900a6069c001805e80ab008c43e87db0b2e206c16d887d0b7237d41d0803b1a7e21f42cb803b001e009c02980a9049a0c543ed881b00aa0d84a80405590fa165c2f1803b001e009c0c280a9266a1f6c40d802900aa031c1014055830e061400f887d0076014c1948535005201ac0b18055025a016c02840558a6206143f9887d0b7237d41d0803b0a6a008c0148c0b17de04cc2bf815911a64a2c07082cd0f7e03da007c023003e21f42cb800f00a9016e1b2829303d5015e01c8133026e301a02ac7bd0ffd008e0c281a306c2008a029c6c70d76009a011c0530046139c00f887d00aa37d4115805b0f4e017ca95802680ab014c01184e7003e21f441b883500aa21f42cb8835106e16e402980230346139c4df8029003e0f5c02b83d70ffe05941df405b803e08ac1bc87a700be17d4110405784420efc3178a3680ab34743d3805f0441014e0d184e7003e0152011c87d003e139c01481250d3a068c349814d07ae) (q (ReplayFast.packedGroup 6 0x170c1ca80a501de1fca046c0eb0072225c60c8cc902e632c404c805f199a29c4104806319a231840f88cbb0e4e067405393870bb248ac2bb84dd011a1fcc99e941b24aa109429880b50359029e02f8ccd183233240b98cb1041231840f88cbb033a018c63a80eb007226744d4928b129e578c2a080cf1866236c0de81a703b60d7c930869105ba18940c14099999217040728cb080bf0104397820919920264053899d133e26a4945867f129e017c63a8c190756030c9b68c32818731d45388209233a321c0b98cb101c20f4c19485432b46069c3f980c7003a177400b40a7953648ac07f405f8e5e3064070809901ca017c9a28c8680bf05c410483a7199232c427782290b822c8c4ce899f134227cc945867f12ca42442a9805f196229c410483d3065201dc00b8bc3088a007422381ff034e30ca04cccc9199a08246688c19014e321c04c80c2814f029c6688c191992170c6668209062a05cc63a8cb104521b5c4ce899f135231849459093129e15049148991186616cc19481a7290a210a07fc7f3002e08a42038cb081d7052c02040dd81d602fa028c1d701ba0a4402840f18e061224a35403d803e26fc318887722ee00f487040cd876a1f4c19a858b026648c436589f525164cac0bc826f0199032e3ed87290e56032c0a74047801e3332014c04700510036023800c8097011c02540eb808e057a074c0470271039e02381aa81b7011c06d4051808e0142071c047169503860238aee81bb011c55340d9808e290a06ac0470571034e0238c6681a3011c63c40c5808e324a05fc047191902c60238c0a815f011c64c40ad808e3092055c047192902a60238c8e814f011c4494087808e314a03ec1a706920b9203ccc071e2a302203bc047028a0304063818b0696177202dc3ad01b213a438a84bf02f205dc378855b0b6211e201acec309b100ce19d8b488063011c15c8214802f02ac01a8033002e3cc402d807900623e2c1d380e31d2e01da03cc035006600c47c5805b002e3cc400781811f12474c0f34031806600d4018807880470d24011407981c600cc01a8681005e3e2201ac04700f200d40c5803500f2038c03180fb00fa070c653407d994a00d602d807901c6005c01a8b63005e018c7998f3501e615240438d2b01d201f4099899d251612ec75f403580f2018c0be817100b60e9c071802f006a3e346a78549021e3e0c9378f0e806b016c1d3807901c60e5474b8d4d0a9202946a44031830a328a00bc0a7015203ac01880171b8900c605380a901d6066c01a8031002e3b7a018c13301c6016c05780c9133a4a2c07580ad097601f42c8805b075a03244ce928b01c20354982816f02da2eac5d680311e1902be07580171f1902b6087805b0266038c064899d251612ec8e3807c8153016c01a80a701c600cc5d28ba71b8605cc76e8f75075a57144ce928b01c24e6c06880d502da00bc7c486811f160574018c1330b0a0eb44fc8009046e15040189082814f00cc0c28ca300f306140134035806a17440c0800f01ca090201ac033006a01de0f3817d194500d60758077002f005c02d4033806a303401a80f1030a038c01a8d930066016c0948116806700cc6cd8035806603fc02d8035086e01e403b80c1014e1a0465340a780f22fc42cf8a4900b600d42e8872f013231ec0b98c5501ba0e0c292926119361e6c3f981f1133a15e400a807d251602c461395e30e1e028e06780ae81330eac6f2407980b600d41d5809f0526030462a403581c6003c0c0805b075604f404c832d006a572c14980bd128a01f49958123030a329400280d700f2326c03a8ca6813304040714035817e038a019c05b006600d405181c301c606040c2809923a62fc204cc0350066028c0e180e303021fac04c8d2b048220dc20483bd1625026605180350066070c0718185268a0262051c0d301523354019805b006a0cec2c580a701c6028c07340358156016c01980c50302003c6a693451e6600d405640c580660b9c02d80e301864d1406240dd81ba016a062c0c118f5030e4c983a702e20e5441281b5052a3a5c6ba928b1262049c848403585263b7a019c10d006600d43408ca4806b00cc6068035268a00cc08a409982263afa01ac033021a026401a810280674d14086809900b6038c019802f01860312019c10d0066282404c805b01c6371476f8f33075a0422019c10d0132038c1d080c500661c3c9fd810a818b016c071802f1b2605f41498cd506760f4c4a68adb045203146de4033821a0e8401988730132038c085cdc51e6604260be8d4d021213bc0628f768067043404c805b01c6042c08c811b0526364c76f8ebf00660424686411b821a44e4367809901c61d2c4ef8adb25061a040be8d4c823313bc34080e51eed042e086809900b6038c0178d930526042c277811781ca36f204ccd7d030a30340078ca50132045662a811380b60a4cafe8c7a821b04340c28ca6821b04346e3810f80b6038c0178f8d268a3cd404d928b133a15249158f82821b353c0c0817d006b329c01980351949042e415913904624ee2081c0e319aa00bc6a786811a9900ce1ab8873006504060c2803881d348ac0648d4881bb0a4c62a40bf830a315204cc181007101de0748d4c804b13ec346856920c240a4012927280b7011c6458047017e038c6d7802f1eae1a042a48f591ea2) (ReplayFast.packedGroup 6 0xd5c3ef859f00da050c764802d03261e5c3d893b3181203cc6428c5100b631fc07b81c1100a000c047801701ca020a001c00b005a321401a8c51052630241d683570286167c3ef8c2301aa00c400182d90626146a001c3570286167c3ef82dd125e000c0ea401b8022002c2a487f30b8e01040a18ec9005a064c1ab8035182a320c1ca83a702e2001c3cb893727260af407682dd040a03cc027400782863b241ab859f0fbe01543f281dd221e076c00381bb0035002e0138039030200cc5318047006a00440d48c15009a050c9a28c83072a0e9c0b888c90672051461780b9010a1fcc2e38a59001500ce0238027007206040268035002200bc2e18583270e267c84992bf268a3022013c14b00824d14012c027008e00d419d8011004a3214ada8c16804b009401b8032806b039405880d9017e00d426e803b0412003c06280dd09c201ec054403b817e035c2e8804b01b900d605f80b1006a011c06b8047005e02c201ac011017e17243ed800f018a00d40698549268a0d343f980d10af2209401d82970b3e02ac3cd82d301fa268c3cb89db00fa067c02880ac807702c49a280d1001e031401c89e3010d00d600785490162021c1da8011017e031402580ab0fe647644cf896f0dae1724058849b0b6249ba011c02701d5004605780231996318c60d805f0072004463b803b008e03ec667805b197a167c09e8035075229e42a487f3002a48ac3328c35133a322404780cb251605cc29280a302f100d602f8039007e03ec667859f002231dc0578c630752008c6658a7906c63b242a48c1b27ee04c43f9805b0cca48ac2df8579002a32f4644899d133e30d4065928b0cfe05e4067806f006900fe02e8046802302bc0118c1b1996318c1d6803f186a0a3c00880390266161419b952c802300fc024804718c602bc61a828f18360eb401187e7199629e40a180fb0b3e0d5c667803100b60ef465e8c8901f60d5c2cf81450a9229dc05087f32456267494588f7019e031c0088065152500fe60d8023199600fc0178046807f017c01c83530286008c66585af0a9200fc00b87f3133e19fc0d380e5003a32ca02fc14b0082008e007802280931fac011804880bb06040244053980e305c6078671037101363cb8041264a1fcc3d08049820a306a011c02714f2008c667403b983610dc6654033830200e402380b114421fcc3d0800d0076246c15e9345180e48c44fa932b0066301201dc03901620cec0138c09180a0e9402e4037804a00dc01d86d701ca303a01dcc09008e060401c833b004e30145a683a52b1656ca012c047030200e42e880488047003401e81810072009c02380af1836008c0268c888047060401c804712360af4011934518ed008e057833b0fa60184631400d808e060401c858b004e17441d0801f01020cec011803b1836173c09980d7196601346448837077a31dc0068c630fa6227c4f48b3b017a01844a289490b5a05b43c28cbd058a266c97a8aa1004a24744c084f2809b014cafe403b8102011c00f8023030200e419d83a1004e174401d83bd009a1fcc024805d98122d341ca8d672a250136023818100720cec01385d1009230246028b4d072a037c1e68c0f1292498c4cd87f92b16154201dc023030200e42e8803b009217440c08039009a1fcc2c68096809b0cec03c804981ae474c0728c7c80770e842e8883700761fcc0248c0501ae039462b40498f42060401c858b0ba20a4c0228b3b180d01163d080d7019a0394635403b8302015c01c833b0ba23bdc01d8c07189e07bc05e81b318d900ee3e9818100720cec2c580270ba256242a38797094e1b2c5a682930099008e0c08039004e305c66791d3190a4d146398c5f008a033200fc01f0ba2017406d401f803e009c5a6801f008e1744013802300ba081a011c5d10526035c02e8c56803f26fc00f86310d9e1e5c43b83a1030200e4013804700761c3c01180ab0162021c099804901a2017c05489f101ee01d400b87b3017e19bc3f984ed01221bba02fc171004e02ac335817b002e175c05f4049808e060401c80271afa034c19a8066807720ac434803b01c62a1c05a4023830200e401383a10092305c0998c5f105621dc43380230b2a27c42eb85e3197232bc26e946c8047007c35d80270742012462f8c17030200e40238877137e005c444805f190a02548d495e500d630c4039802280bf005c38781810072009c60b8133137e007c318858b1afa31cc3e9805f00e232e202fc5ab097501260c08039008e0cec2c5801f0d9e26fc3cb88770d960f4c3e689491296409c4cd89db0e1e15443a5866f09ba4c8400b4047841229c402f8027008e060401c804900c6321c60c8c6102664244472928b12f625146ee8cd1137e21dc41587e30f8a4ee407b8cbb0cd6486400b85d71961018e9a2804980be060401c802714e2082463a832d00920384031806719a101c63da80f680cf007c43b807103a206dc4df805d016e019c0e59477013a0b5c395901f01e1018e104805f004e011c63a8c61075203840c08039026e0cb460c8515266e02f44a385a90b6216cc65d896f2126039465886d70936210c24e84ed0f2e0fdc00b95891c8e1fcc035853d02a5012663a8c871832017c0c0803904120cb40138a7101c20254024803d19a1017e07580391832017c6668cc904120234643806319a2))) (q (ReplayFast.packedGroup 5 0x4408381a9041600bc9158c0f182e267c4d0800d0ff219fc4cd8965002e0cbc11186ef180e15643cb834b25260b940d3800e801b0014023800901ca000c00580390022041c0d4802f26fa082c014800d0b5e003c19c807700a500460048005008e298c0178a20801f00240028012801b00340058039027e050c2b985710ada00240748abe801b002c01c800310560654021813a8017052c0208009800a011c00185d1000e288407280d714a1001e00f803c800b1a04001c003002200146038007008e070c00540078006001400a800f004e000c0028c71006a301ca258011002a03244cf90930b86001c0018005180e54e40b98c6b0dae210c3cb8018800f000c0028c07002a00d40088c6523a6026c023928b133a032400d4005802a052c0038005004a0102002c007003a005401a832d0022001400795b5190600240954007802a052c01a801d0756001c0158015006a0cb4001814b00ae004402387d30082003448d82bd05fe4cac4fa923128d202ca00ec015006a0cb4510801d0046305c018800f001a011c48d87d3057a0184602403181d60052011c0230029007600a8035002230245bd8c15001e009200cc01502960064ac48040802b00e400e8015008d00760188181000600d400881c3180e01340444015806203ec2a483630fe648ac4cf867f006e04fcad180e5006631f400a81a70b5e007400b4037806a03ec2cf87db06c6064c0c080e5006e035406380590bba149408e902920a20f248214037832600da019c579006a00441ca80a503e600ca00ac015190900ce1ca9450802b000c01a8c65181200546114031830230540018c710062011c07d8011006a04f42a483630fe6171c0198c83104a0e54848848d02422384146804f046a424c07a40338062011c0c0800318e200d453195a300660cac6178037a7e6031a019c035030230540018c710062011c07d818f00220394656813d18ba02ec36b8a8d0a921fcc2e3859f0fb60d8c03683ab14c627a41e980bd0b6625144a3894b196e4a2c84989db2bc6210c0cf80cf0f2e022cac380f680630604016c0e50351009e0118c7280331fcc01a81330296009c1d580070059002619683ab0afe173c937922b013e071411b800902de2674492928b02460062016c035065a15fc0a580030022011c3d087d317a237ac0734027800600d40088c4f004e011c0e18044804f052c003401b801e31c2005c0e503dd001e00780408007002c007800b0082064c1ab81430b3e1f7c01a80110a9200b476487f300da006c00180550fca0b94003910f043e0e5461180f301aa083c0288092800700d4008800b0a921fcc915899f2126) (q (ReplayFast.packedGroup 3 0x1fac0148003001220c4010937d0fe648ac4d0899b001616bc66c813b180e48ec0d0400b8fd600a4001937d0fe648ac4d0899b005e0024600800b0f2e560c0cd8c16801700bc600800326fa1fcc2df80090042422c9269333063e4b4c60382e50dea53c40b18c170ed6581c0aa4001805e1fac02080290012000c00b937d00021fcc600922b067219d44d0899b280a15444548c068003000c004883100424df41af87f3245626744cf934b12de002c6078001028201fc691816b0b7a1a340fb80f908ea30440a3912b0392033c034400b89d61ea41fc8797022100260018005008e0024005803901ca4df43f9857d0052) (ReplayFast.packedGroup 0 0x608001000a011a000c003001200843f58007005a0104000802f0b06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41508 : (runProg 6 (evenMask 217) (s41508,get4 s41508 0) p41508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h70 h78 h79 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s41508 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3083,Z6386,(R u1 Z3 1)⟩,⟨Z1016,Z3864,Z7819,Z1016⟩,⟨Z1754,(R (R Z4768 u8 8) u79 79),Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z5338 u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,(R u127 Z3298 127),Z6787,Z176⟩,⟨Z1163,Z4057,Z1163,Z1163⟩,⟨(R u109 Z1918 109),(R Z4853 u8 8),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2659,(R Z5471 u22 22),Z2659,Z2659⟩⟩,⟨⟨(R u80 Z388 80),Z3517,(R (R Z7292 u64 64) u74 74),(R u80 Z388 80)⟩,⟨Z1384,(R Z4325 u22 22),Z1384,Z1384⟩,⟨Z2080,(R Z4960 u22 22),Z2080,Z2080⟩,⟨Z2780,Z5668,Z2780,Z2780⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z3694,(R Z7642 u64 64),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1492,Z4554,Z1492,Z1492⟩,⟨(R u43 Z2247 43),(R (R Z5214 u22 22) u79 79),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2892,Z5802,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u45 Z3111 45),(R Z6458 u94 94),(R u65 Z27 65)⟩,⟨Z1032,(R (R Z3982 u8 8) u79 79),Z1032,Z1032⟩,⟨(R u43 Z1802 43),(R Z4787 u8 8),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2529 49),Z5383,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3323,Z6843,(R u1 Z207 1)⟩,⟨Z1239,Z4094,Z1239,Z1239⟩,⟨Z1970,(R Z4871 u8 8),Z1970,Z1970⟩,⟨Z2676,(R Z5495 u22 22),Z2676,Z2676⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3574,Z7448,(R (R Z455 u74 74) u77 77)⟩,⟨Z1409,(R Z4352 u22 22),Z1409,Z1409⟩,⟨Z2099,Z4997,Z2099,Z2099⟩,⟨Z2816,Z5703,Z2816,Z2816⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z3760,Z7683,(R (R Z905 u22 22) u26 26)⟩,⟨Z1572,Z4600,Z1572,Z1572⟩,⟨Z2294,(R Z5254 u79 79),Z2294,Z2294⟩,⟨Z2958,Z5854,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3176,Z6542,(R u65 Z65 65)⟩,⟨Z1076,(R Z4009 u8 8),Z1076,Z1076⟩,⟨Z1853,(R (R Z4805 u8 8) u22 22),Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R (R Z5423 u22 22) u87 87),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3382,Z6872,(R u78 (R u70 Z287 70) 78)⟩,⟨(R Z1276 u26 26),(R Z4212 u79 79),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2022,(R Z4890 u8 8),Z2022,Z2022⟩,⟨(R u113 Z2714 113),(R Z5534 u87 87),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3604,Z7504,(R u107 Z547 107)⟩,⟨(R Z1435 u26 26),(R Z4388 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2177,Z5018,Z2177,Z2177⟩,⟨Z2856,Z5738,Z2856,Z2856⟩⟩,⟨⟨Z960,Z3801,Z7749,Z960⟩,⟨Z1625,Z4656,Z1625,Z1625⟩,⟨(R u45 Z2331 45),(R Z5280 u79 79),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u90 Z2988 90),Z6007,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3246 127),Z6606,(R u65 Z126 65)⟩,⟨(R u70 Z1140 70),(R Z4028 u8 8),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1880,(R (R Z4823 u8 8) u87 87),Z1880,Z1880⟩,⟨Z2628,(R Z5454 u22 22),Z2628,Z2628⟩⟩,⟨⟨Z330,Z3462,(R Z7196 u74 74),Z330⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R Z4260 u87 87),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨Z2051,Z4941,Z2051,Z2051⟩,⟨(R Z2759 u22 22),(R Z5557 u87 87),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z599,Z3644,(R Z7560 u64 64),Z599⟩,⟨(R u90 Z1454 90),Z4508,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2226 107),Z5048,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2875,Z5766,Z2875,Z2875⟩⟩,⟨⟨Z994,Z3832,(R Z7780 u94 94),Z994⟩,⟨Z1669,Z4724,Z1669,Z1669⟩,⟨(R u80 Z2481 80),(R Z5310 u79 79),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z6186 u74 74),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3093,Z6410,(R u1 Z9 1)⟩,⟨Z1020,Z3874,(R Z7826 u64 64),Z1020⟩,⟨Z1772,(R (R Z4773 u8 8) u79 79),Z1772,Z1772⟩,⟨(R u113 Z2517 113),Z5360,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z183,Z3302,Z6795,Z183⟩,⟨Z1167,(R Z4062 u22 22),Z1167,Z1167⟩,⟨Z1939,(R Z4857 u8 8),Z1939,Z1939⟩,⟨Z2663,(R Z5477 u22 22),Z2663,Z2663⟩⟩,⟨⟨(R u70 Z392 70),Z3525,Z7401,(R u70 Z392 70)⟩,⟨Z1391,(R Z4329 u22 22),Z1391,Z1391⟩,⟨Z2084,(R Z4964 u22 22),Z2084,Z2084⟩,⟨Z2784,Z5673,Z2784,Z2784⟩⟩,⟨⟨(R u80 Z820 80),Z3712,Z7648,(R u80 Z820 80)⟩,⟨Z1510,Z4566,Z1510,Z1510⟩,⟨(R u43 Z2251 43),(R (R Z5219 u22 22) u79 79),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2916,Z5811,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 Z3125 45),Z6470,(R u65 Z31 65)⟩,⟨Z1036,(R Z3988 u8 8),Z1036,Z1036⟩,⟨(R u107 Z1819 107),(R Z4791 u8 8),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),Z5392,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3327,(R (R Z6855 u64 64) u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1244,Z4100,Z1244,Z1244⟩,⟨(R u70 Z1979 70),(R Z4876 u8 8),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2680,(R Z5500 u22 22),Z2680,Z2680⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3582,Z7463,(R (R Z482 u14 14) u26 26)⟩,⟨Z1413,(R Z4357 u22 22),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5002,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u127 Z2827 127),Z5715,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z922,Z3764,(R Z7701 u94 94),Z922⟩,⟨Z1577,Z4608,Z1577,Z1577⟩,⟨(R u45 Z2301 45),(R Z5262 u79 79),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2970 u26 26),Z5864,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨Z88,(R Z3182 u64 64),Z6562,Z88⟩,⟨(R Z1091 u87 87),(R Z4014 u8 8),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1861,(R (R Z4809 u8 8) u22 22),Z1861,Z1861⟩,⟨(R u49 Z2588 49),(R (R Z5428 u22 22) u87 87),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3413,Z7085,(R u78 (R u70 Z291 70) 78)⟩,⟨(R u90 Z1281 90),(R Z4228 u79 79),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2029,(R Z4895 u8 8),Z2029,Z2029⟩,⟨(R u113 Z2725 113),(R Z5539 u87 87),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z559 u79 79),Z3616,Z7512,(R Z559 u79 79)⟩,⟨(R u90 Z1441 90),(R Z4408 u87 87),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R (R Z2204 u74 74) u110 110),Z5023,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2863,Z5745,Z2863,Z2863⟩⟩,⟨⟨Z972,Z3814,Z7757,Z972⟩,⟨Z1636,Z4680,Z1636,Z1636⟩,⟨(R u45 Z2337 45),(R Z5286 u79 79),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u90 Z2992 90),(R Z6102 u74 74),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨Z139,(R u127 (R Z3258 u111 111) 127),(R Z6650 u64 64),Z139⟩,⟨Z1151,(R Z4033 u8 8),Z1151,Z1151⟩,⟨Z1884,(R Z4840 u8 8),Z1884,Z1884⟩,⟨Z2639,(R Z5458 u22 22),Z2639,Z2639⟩⟩,⟨⟨(R Z349 u87 87),Z3467,(R Z7242 u74 74),(R Z349 u87 87)⟩,⟨Z1361,Z4270,Z1361,Z1361⟩,⟨Z2057,Z4945,Z2057,Z2057⟩,⟨Z2768,(R Z5578 u87 87),Z2768,Z2768⟩⟩,⟨⟨Z611,Z3660,Z7584,Z611⟩,⟨Z1464,Z4524,Z1464,Z1464⟩,⟨(R u107 Z2232 107),(R Z5196 u79 79),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2879,Z5779,Z2879,Z2879⟩⟩,⟨⟨Z998,Z3843,(R Z7789 u94 94),Z998⟩,⟨Z1678,(R (R Z4737 u8 8) u87 87),Z1678,Z1678⟩,⟨(R u49 Z2495 49),(R Z5317 u22 22),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u107 Z3045 107),(R Z6209 u74 74),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3098,Z6426,(R u65 Z19 65)⟩,⟨Z1024,Z3879,Z7834,Z1024⟩,⟨Z1779,(R (R Z4777 u8 8) u79 79),Z1779,Z1779⟩,⟨(R u113 Z2521 113),Z5368,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z188,Z3308,Z6811,Z188⟩,⟨Z1208,Z4076,Z1208,Z1208⟩,⟨Z1955,(R Z4862 u8 8),Z1955,Z1955⟩,⟨Z2667,(R Z5483 u22 22),Z2667,Z2667⟩⟩,⟨⟨(R u80 Z396 80),Z3550,(R Z7414 u94 94),(R u80 Z396 80)⟩,⟨Z1395,(R Z4334 u22 22),Z1395,Z1395⟩,⟨Z2089,(R Z4973 u87 87),Z2089,Z2089⟩,⟨Z2791,Z5681,Z2791,Z2791⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3719,(R Z7652 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1517 u77 77) u94 94),Z4573,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u107 Z2271 107),(R (R Z5225 u79 79) u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u113 Z2934 113),Z5823,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 Z3141 109),Z6494,(R u1 Z37 1)⟩,⟨Z1040,(R (R Z3996 u8 8) u87 87),Z1040,Z1040⟩,⟨Z1837,(R Z4795 u8 8),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z5405,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3337,Z6863,(R u65 Z239 65)⟩,⟨(R Z1248 u87 87),Z4112,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u70 Z1988 70),(R Z4880 u8 8),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u49 Z2687 49),(R Z5506 u22 22),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z512,Z3589,(R Z7487 u64 64),Z512⟩,⟨Z1421,(R Z4362 u22 22),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5006,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,Z5721,Z2841,Z2841⟩⟩,⟨⟨(R u90 Z927 90),Z3773,(R Z7711 u64 64),(R u90 Z927 90)⟩,⟨Z1584,Z4616,Z1584,Z1584⟩,⟨(R u45 Z2310 45),(R Z5269 u79 79),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2976 90),Z5978,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3205 u110 110),(R Z6578 u94 94),(R u1 Z92 1)⟩,⟨(R u70 Z1124 70),(R Z4018 u8 8),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1866,(R (R Z4815 u8 8) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2603 113),(R Z5445 u22 22),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z314,Z3420,Z7110,Z314⟩,⟨(R u90 Z1287 90),(R Z4238 u79 79),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2041,(R Z4901 u8 8),Z2041,Z2041⟩,⟨Z2736,(R Z5547 u87 87),Z2736,Z2736⟩⟩,⟨⟨Z579,Z3620,Z7526,Z579⟩,⟨Z1446,Z4472,Z1446,Z1446⟩,⟨(R u43 Z2213 43),Z5030,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2867,Z5755,Z2867,Z2867⟩⟩,⟨⟨(R Z985 u87 87),Z3821,Z7764,(R Z985 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),Z4695,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2435,(R Z5298 u79 79),Z2435,Z2435⟩,⟨(R u43 Z3007 43),(R Z6134 u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u127 (R Z3263 u111 111) 127),Z6682,(R Z162 u8 8)⟩,⟨Z1155,(R Z4038 u8 8),Z1155,Z1155⟩,⟨Z1888,(R Z4844 u8 8),Z1888,Z1888⟩,⟨Z2646,(R Z5462 u22 22),Z2646,Z2646⟩⟩,⟨⟨(R u70 Z380 70),Z3493,(R (R (R Z7264 u64 64) u74 74) u94 94),(R u70 Z380 70)⟩,⟨Z1368,Z4308,Z1368,Z1368⟩,⟨Z2066,Z4949,Z2066,Z2066⟩,⟨Z2772,Z5654,Z2772,Z2772⟩⟩,⟨⟨(R u45 Z634 45),Z3674,(R Z7601 u94 94),(R u45 Z634 45)⟩,⟨Z1471,Z4537,Z1471,Z1471⟩,⟨(R u107 Z2239 107),(R Z5203 u79 79),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2884,Z5789,Z2884,Z2884⟩⟩,⟨⟨Z1002,Z3849,(R (R Z7795 u64 64) u94 94),Z1002⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4742 u8 8),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R Z5321 u22 22),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3067,(R Z6226 u74 74),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3102,Z6442,(R u65 Z23 65)⟩,⟨Z1028,(R Z3973 u8 8),(R Z7847 u64 64),Z1028⟩,⟨Z1784,(R (R Z4781 u8 8) u79 79),Z1784,Z1784⟩,⟨(R u49 Z2525 49),Z5378,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z192,Z3319,(R Z6828 u64 64),Z192⟩,⟨(R Z1223 u22 22),Z4089,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R Z1966 u6 6),(R Z4866 u8 8),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2672,(R Z5489 u22 22),Z2672,Z2672⟩⟩,⟨⟨Z406,Z3557,(R Z7433 u64 64),Z406⟩,⟨Z1403,(R Z4348 u22 22),Z1403,Z1403⟩,⟨Z2094,Z4992,Z2094,Z2094⟩,⟨(R Z2809 u63 63),Z5690,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3737,(R Z7666 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1541 u22 22) u26 26),Z4590,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u107 Z2275 107),(R Z5248 u79 79),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2947,Z5828,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3150 109),Z6514,(R u1 Z44 1)⟩,⟨(R Z1064 u22 22),(R Z4005 u8 8),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1847,(R (R Z4801 u8 8) u22 22),Z1847,Z1847⟩,⟨(R u113 Z2557 113),(R (R Z5419 u22 22) u87 87),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3352,(R Z6868 u64 64),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1252 u87 87),(R (R Z4196 u22 22) u79 79),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2017,(R Z4885 u8 8),Z2017,Z2017⟩,⟨Z2705,(R Z5527 u87 87),Z2705,Z2705⟩⟩,⟨⟨(R u43 Z525 43),Z3598,Z7494,(R u43 Z525 43)⟩,⟨Z1431,(R Z4378 u87 87),Z1431,Z1431⟩,⟨Z2155,Z5012,Z2155,Z2155⟩,⟨Z2847,Z5727,Z2847,Z2847⟩⟩,⟨⟨Z954,Z3795,(R (R Z7740 u64 64) u94 94),Z954⟩,⟨(R u127 Z1602 127),Z4632,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2323 109),(R Z5274 u79 79),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2983,(R Z5994 u94 94),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3210 u94 94) u110 110),(R Z6594 u94 94),(R u65 Z116 65)⟩,⟨(R u70 Z1131 70),(R Z4024 u8 8),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1875,(R (R Z4819 u8 8) u87 87),Z1875,Z1875⟩,⟨(R u113 Z2614 113),(R Z5449 u22 22),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,Z3436,(R Z7136 u64 64),Z320⟩,⟨(R u90 Z1342 90),(R Z4248 u79 79),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2047 u111 111),(R Z4933 u79 79),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2751,(R Z5552 u87 87),Z2751,Z2751⟩⟩,⟨⟨(R Z590 u16 16),Z3637,(R Z7534 u94 94),(R Z590 u16 16)⟩,⟨(R u90 Z1450 90),Z4492,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2222 43),Z5043,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2871,Z5759,Z2871,Z2871⟩⟩,⟨⟨Z990,Z3828,(R Z7771 u94 94),Z990⟩,⟨(R u80 Z1659 80),Z4704,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5304 u79 79),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u107 Z3028 107),Z6162,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R u127 Z3294 127),Z6742,(R Z167 u8 8)⟩,⟨Z1159,(R Z4042 u8 8),Z1159,Z1159⟩,⟨(R u45 Z1898 45),(R Z4849 u8 8),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2651,(R Z5467 u22 22),Z2651,Z2651⟩⟩,⟨⟨(R u80 Z384 80),Z3500,(R Z7281 u74 74),(R u80 Z384 80)⟩,⟨Z1377,(R (R Z4316 u22 22) u87 87),Z1377,Z1377⟩,⟨Z2076,(R Z4956 u22 22),Z2076,Z2076⟩,⟨Z2776,Z5659,Z2776,Z2776⟩⟩,⟨⟨(R Z749 u16 16),Z3683,(R Z7611 u64 64),(R Z749 u16 16)⟩,⟨Z1475,Z4544,Z1475,Z1475⟩,⟨(R u43 Z2243 43),(R (R Z5210 u22 22) u79 79),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2888,Z5797,Z2888,Z2888⟩⟩,⟨⟨Z1006,Z3860,Z7803,Z1006⟩,⟨Z1742,(R Z4746 u8 8),Z1742,Z1742⟩,⟨(R u113 Z2509 113),(R Z5325 u22 22),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3076,Z6362,Z3076,Z3076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3087,Z6394,(R u1 Z4 1)⟩,⟨Z1017,Z3866,Z7821,Z1017⟩,⟨Z1755,(R (R (R Z4769 u8 8) u22 22) u79 79),Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z5352,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z177,(R u127 Z3299 127),Z6788,Z177⟩,⟨Z1164,Z4058,Z1164,Z1164⟩,⟨(R u109 Z1924 109),(R Z4854 u8 8),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2660,(R Z5473 u22 22),Z2660,Z2660⟩⟩,⟨⟨Z389,Z3519,Z7398,Z389⟩,⟨Z1385,(R Z4326 u22 22),Z1385,Z1385⟩,⟨Z2081,(R Z4961 u22 22),Z2081,Z2081⟩,⟨Z2781,Z5669,Z2781,Z2781⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z3707,(R Z7643 u94 94),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1503,Z4556,Z1503,Z1503⟩,⟨(R u43 Z2248 43),(R (R Z5216 u22 22) u79 79),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2893,Z5805,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 Z3113 45),Z6462,(R u65 Z28 65)⟩,⟨Z1033,(R (R Z3983 u8 8) u79 79),Z1033,Z1033⟩,⟨Z1807,(R Z4788 u8 8),Z1807,Z1807⟩,⟨(R u49 Z2530 49),Z5385,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3324,Z6844,(R u1 Z211 1)⟩,⟨Z1240,Z4096,Z1240,Z1240⟩,⟨(R u70 Z1973 70),(R Z4872 u8 8),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2677,(R Z5496 u22 22),Z2677,Z2677⟩⟩,⟨⟨Z463,Z3575,(R Z7452 u64 64),Z463⟩,⟨Z1410,(R Z4354 u22 22),Z1410,Z1410⟩,⟨Z2100,Z4998,Z2100,Z2100⟩,⟨(R u127 Z2818 127),Z5708,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z906 u22 22),Z3761,(R Z7684 u64 64),(R Z906 u22 22)⟩,⟨Z1573,Z4604,Z1573,Z1573⟩,⟨(R u45 Z2298 45),(R Z5258 u79 79),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2960,Z5855,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3179 u64 64),Z6546,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1077,(R Z4010 u8 8),Z1077,Z1077⟩,⟨Z1856,(R (R Z4806 u8 8) u22 22),Z1856,Z1856⟩,⟨(R u49 Z2577 49),(R (R Z5425 u22 22) u87 87),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3385,(R Z6873 u64 64),(R u78 (R u70 Z288 70) 78)⟩,⟨(R Z1278 u26 26),(R Z4216 u79 79),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2025,(R Z4891 u8 8),Z2025,Z2025⟩,⟨(R u113 Z2718 113),(R Z5536 u87 87),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3613,Z7507,(R u107 Z548 107)⟩,⟨(R Z1437 u26 26),(R Z4392 u87 87),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2178,Z5019,Z2178,Z2178⟩,⟨Z2859,Z5739,Z2859,Z2859⟩⟩,⟨⟨Z962,Z3810,Z7750,Z962⟩,⟨Z1626,Z4664,Z1626,Z1626⟩,⟨(R u45 Z2332 45),(R Z5281 u79 79),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2989,Z6014,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3250 127),Z6630,(R u65 Z127 65)⟩,⟨(R Z1143 u94 94),(R Z4030 u8 8),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1881,(R (R Z4824 u8 8) u87 87),Z1881,Z1881⟩,⟨Z2633,(R Z5455 u22 22),Z2633,Z2633⟩⟩,⟨⟨Z333,Z3463,(R Z7209 u74 74),Z333⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),Z4265,(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨Z2052,Z4942,Z2052,Z2052⟩,⟨(R Z2760 u22 22),(R Z5560 u87 87),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u80 Z608 80),Z3652,Z7570,(R u80 Z608 80)⟩,⟨(R u90 Z1455 90),Z4518,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2228 107),Z5049,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2876,Z5769,Z2876,Z2876⟩⟩,⟨⟨Z995,Z3833,(R (R Z7781 u64 64) u94 94),Z995⟩,⟨(R u80 Z1670 80),(R (R Z4734 u8 8) u79 79),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R (R Z2482 u110 110) u111 111),(R (R Z5313 u22 22) u87 87),(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,⟨(R u107 Z3041 107),(R Z6190 u74 74),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3094,(R Z6414 u94 94),(R u1 Z11 1)⟩,⟨Z1021,Z3875,(R Z7829 u64 64),Z1021⟩,⟨Z1774,(R (R Z4774 u8 8) u79 79),Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z5363,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z185,Z3304,Z6800,Z185⟩,⟨Z1168,(R Z4064 u22 22),Z1168,Z1168⟩,⟨Z1943,(R Z4859 u8 8),Z1943,Z1943⟩,⟨Z2664,(R Z5478 u22 22),Z2664,Z2664⟩⟩,⟨⟨(R u80 (R u70 Z393 70) 80),Z3545,Z7406,(R u80 (R u70 Z393 70) 80)⟩,⟨Z1392,(R Z4330 u22 22),Z1392,Z1392⟩,⟨Z2085,(R Z4968 u87 87),Z2085,Z2085⟩,⟨Z2785,Z5675,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R Z828 u79 79) 80),Z3713,Z7649,(R u80 (R Z828 u79 79) 80)⟩,⟨(R (R Z1513 u77 77) u94 94),Z4568,(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u43 Z2252 43),(R (R Z5220 u22 22) u79 79),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u113 Z2921 113),Z5812,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 (R u109 Z3134 109) 127),Z6478,(R u65 Z32 65)⟩,⟨Z1037,(R (R Z3990 u8 8) u22 22),Z1037,Z1037⟩,⟨(R u107 Z1827 107),(R Z4792 u8 8),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),Z5393,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3328,Z6857,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1245,Z4102,Z1245,Z1245⟩,⟨Z1981,(R Z4877 u8 8),Z1981,Z1981⟩,⟨Z2681,(R Z5501 u22 22),Z2681,Z2681⟩⟩,⟨⟨(R Z483 u26 26),Z3583,(R Z7467 u64 64),(R Z483 u26 26)⟩,⟨Z1418,(R Z4358 u22 22),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5003,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u127 Z2830 127),Z5717,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u90 Z923 90),Z3765,(R (R Z7704 u64 64) u94 94),(R u90 Z923 90)⟩,⟨Z1578,Z4609,Z1578,Z1578⟩,⟨(R u45 Z2306 45),(R Z5263 u79 79),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2971 u26 26),Z5866,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3184 u64 64),(R Z6565 u64 64),(R u1 Z89 1)⟩,⟨Z1093,(R Z4015 u8 8),Z1093,Z1093⟩,⟨Z1862,(R (R Z4810 u8 8) u22 22),Z1862,Z1862⟩,⟨(R u49 Z2590 49),(R (R Z5429 u22 22) u87 87),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3415,Z7087,(R u78 (R u70 Z293 70) 78)⟩,⟨(R u90 Z1283 90),(R Z4232 u79 79),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2032,(R Z4896 u8 8),Z2032,Z2032⟩,⟨(R u113 Z2726 113),(R Z5540 u87 87),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z565,Z3617,Z7517,Z565⟩,⟨(R u90 Z1442 90),(R Z4412 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R Z2205 u74 74),Z5024,(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R Z2864 u64 64),Z5748,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z982,Z3816,(R Z7758 u64 64),Z982⟩,⟨(R Z1646 u16 16),Z4684,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5287 u79 79),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z2993,Z6118,Z2993,Z2993⟩⟩⟩,⟨⟨⟨Z141,(R u127 (R Z3260 u111 111) 127),Z6666,Z141⟩,⟨Z1152,(R Z4034 u8 8),Z1152,Z1152⟩,⟨Z1885,(R Z4841 u8 8),Z1885,Z1885⟩,⟨Z2641,(R Z5459 u22 22),Z2641,Z2641⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z3488,(R Z7251 u74 74),(R (R Z350 u79 79) u87 87)⟩,⟨Z1362,Z4272,Z1362,Z1362⟩,⟨Z2060,Z4946,Z2060,Z2060⟩,⟨Z2769,(R Z5579 u87 87),Z2769,Z2769⟩⟩,⟨⟨(R Z615 u74 74),Z3661,Z7594,(R Z615 u74 74)⟩,⟨Z1466,Z4528,Z1466,Z1466⟩,⟨(R u107 Z2233 107),(R Z5199 u79 79),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2880,Z5780,Z2880,Z2880⟩⟩,⟨⟨Z999,Z3845,(R (R Z7790 u64 64) u94 94),Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4739 u8 8),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2496 49),(R Z5318 u22 22),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3052,(R Z6210 u74 74),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3099,Z6430,(R u65 Z20 65)⟩,⟨Z1025,Z3881,(R Z7836 u64 64),Z1025⟩,⟨Z1780,(R (R Z4778 u8 8) u79 79),Z1780,Z1780⟩,⟨Z2522,Z5369,Z2522,Z2522⟩⟩,⟨⟨Z189,Z3316,Z6812,Z189⟩,⟨Z1210,Z4078,Z1210,Z1210⟩,⟨Z1960,(R Z4863 u8 8),Z1960,Z1960⟩,⟨Z2668,(R Z5484 u22 22),Z2668,Z2668⟩⟩,⟨⟨(R u80 Z397 80),Z3551,Z7424,(R u80 Z397 80)⟩,⟨Z1397,(R Z4336 u22 22),Z1397,Z1397⟩,⟨Z2090,(R Z4974 u87 87),Z2090,Z2090⟩,⟨Z2794,Z5682,Z2794,Z2794⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3722,(R Z7654 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1518 u77 77),Z4576,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u107 Z2272 107),(R (R Z5226 u79 79) u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2937 113),Z5824,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R u109 Z3143 109) 127),(R Z6498 u94 94),(R u1 Z38 1)⟩,⟨Z1041,(R Z4002 u8 8),Z1041,Z1041⟩,⟨Z1840,(R Z4796 u8 8),Z1840,Z1840⟩,⟨(R u113 Z2554 113),Z5408,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3339,Z6865,(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1249 u87 87),Z4116,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R Z1990 u110 110),(R Z4881 u8 8),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u49 Z2688 49),(R Z5521 u87 87),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3591,(R Z7488 u64 64),(R u43 Z519 43)⟩,⟨Z1422,(R Z4364 u22 22),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5007,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2843,Z5722,Z2843,Z2843⟩⟩,⟨⟨Z932,Z3774,(R Z7726 u64 64),Z932⟩,⟨Z1586,Z4624,Z1586,Z1586⟩,⟨(R u45 Z2311 45),(R Z5271 u79 79),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2978,Z5982,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3207 u94 94) u110 110),(R Z6582 u94 94),(R u1 Z100 1)⟩,⟨Z1125,(R Z4019 u8 8),Z1125,Z1125⟩,⟨Z1867,(R (R Z4816 u8 8) u87 87),Z1867,Z1867⟩,⟨(R u113 Z2604 113),(R Z5446 u22 22),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z315,Z3432,(R Z7117 u64 64),Z315⟩,⟨Z1306,(R Z4240 u79 79),Z1306,Z1306⟩,⟨(R Z2043 u111 111),(R (R Z4922 u22 22) u79 79),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2742,(R Z5548 u87 87),Z2742,Z2742⟩⟩,⟨⟨(R Z586 u16 16),Z3632,Z7528,(R Z586 u16 16)⟩,⟨Z1447,Z4480,Z1447,Z1447⟩,⟨(R u43 Z2214 43),Z5031,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2868,Z5756,Z2868,Z2868⟩⟩,⟨⟨Z986,Z3823,(R Z7765 u64 64),Z986⟩,⟨(R (R Z1650 u16 16) u64 64),Z4696,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R Z5299 u79 79),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u43 Z3009 43),Z6142,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R u127 Z3291 127),(R Z6685 u64 64),(R Z164 u8 8)⟩,⟨Z1156,(R Z4039 u8 8),Z1156,Z1156⟩,⟨Z1889,(R Z4845 u8 8),Z1889,Z1889⟩,⟨Z2647,(R Z5464 u22 22),Z2647,Z2647⟩⟩,⟨⟨(R u80 (R u70 Z381 70) 80),Z3495,(R Z7278 u74 74),(R u80 (R u70 Z381 70) 80)⟩,⟨Z1369,(R (R Z4313 u22 22) u87 87),Z1369,Z1369⟩,⟨(R Z2071 u8 8),(R (R Z4952 u22 22) u87 87),(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨Z2773,Z5655,Z2773,Z2773⟩⟩,⟨⟨(R Z746 u16 16),Z3675,(R (R Z7604 u64 64) u94 94),(R Z746 u16 16)⟩,⟨Z1472,Z4538,Z1472,Z1472⟩,⟨(R u107 Z2240 107),(R Z5204 u79 79),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2885,Z5790,Z2885,Z2885⟩⟩,⟨⟨Z1003,Z3854,(R (R Z7796 u64 64) u94 94),Z1003⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4743 u8 8),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R Z5322 u22 22),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3073 u64 64),Z6298,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3103,(R Z6446 u64 64),(R u65 Z24 65)⟩,⟨Z1029,(R Z3974 u8 8),(R Z7848 u64 64),Z1029⟩,⟨(R u43 Z1789 43),(R (R Z4782 u8 8) u79 79),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),Z5379,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z193,Z3320,Z6833,Z193⟩,⟨(R (R Z1224 u8 8) u22 22),Z4090,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z1967 u6 6),(R Z4868 u8 8),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2673,(R Z5490 u22 22),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z408 1),Z3559,(R Z7435 u94 94),(R u1 Z408 1)⟩,⟨Z1404,(R Z4349 u22 22),Z1404,Z1404⟩,⟨Z2096,Z4993,Z2096,Z2096⟩,⟨Z2810,Z5698,Z2810,Z2810⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3756,Z7667,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1542 u14 14) u26 26),Z4592,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2276 107),(R Z5249 u79 79),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2949,Z5829,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3151 109),Z6518,(R u1 Z45 1)⟩,⟨(R Z1065 u22 22),(R Z4006 u8 8),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1849,(R (R Z4802 u8 8) u22 22),Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R (R Z5420 u22 22) u87 87),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u70 Z283 70),Z3353,Z6869,(R u70 Z283 70)⟩,⟨Z1253,(R (R Z4200 u79 79) u87 87),Z1253,Z1253⟩,⟨Z2018,(R Z4886 u8 8),Z2018,Z2018⟩,⟨(R u113 Z2708 113),(R Z5530 u87 87),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3599,Z7496,(R u43 Z530 43)⟩,⟨Z1432,(R Z4380 u87 87),Z1432,Z1432⟩,⟨Z2174,Z5013,Z2174,Z2174⟩,⟨Z2850,Z5728,Z2850,Z2850⟩⟩,⟨⟨Z957,Z3797,Z7744,Z957⟩,⟨(R u127 Z1605 127),Z4636,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2325 109),(R Z5275 u79 79),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2984,Z6002,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3239 127),(R (R Z6597 u64 64) u94 94),(R u65 Z117 65)⟩,⟨(R u70 Z1133 70),(R Z4025 u8 8),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1876,(R (R Z4820 u8 8) u87 87),Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R Z5450 u22 22),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3437,(R (R Z7144 u64 64) u94 94),(R Z321 u8 8)⟩,⟨(R u90 Z1348 90),(R Z4254 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2048 u111 111),(R Z4937 u22 22),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2755,(R Z5553 u87 87),Z2755,Z2755⟩⟩,⟨⟨(R Z591 u16 16),Z3639,(R (R Z7538 u64 64) u94 94),(R Z591 u16 16)⟩,⟨(R u90 Z1451 90),Z4504,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2223 43),Z5044,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2872,Z5762,Z2872,Z2872⟩⟩,⟨⟨Z991,Z3829,(R Z7772 u94 94),Z991⟩,⟨Z1660,Z4712,Z1660,Z1660⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5305 u79 79),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z6165 u64 64),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨Z173,(R u127 Z3295 127),(R Z6758 u74 74),Z173⟩,⟨Z1160,(R Z4043 u8 8),Z1160,Z1160⟩,⟨(R u45 Z1899 45),(R Z4850 u8 8),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2652,(R Z5468 u22 22),Z2652,Z2652⟩⟩,⟨⟨Z385,Z3501,(R (R Z7282 u64 64) u74 74),Z385⟩,⟨Z1381,(R Z4321 u22 22),Z1381,Z1381⟩,⟨Z2077,(R Z4957 u22 22),Z2077,Z2077⟩,⟨Z2777,Z5660,Z2777,Z2777⟩⟩,⟨⟨Z750,Z3684,(R Z7626 u64 64),Z750⟩,⟨Z1477,Z4545,Z1477,Z1477⟩,⟨(R u43 Z2244 43),(R (R Z5211 u22 22) u79 79),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2889,Z5798,Z2889,Z2889⟩⟩,⟨⟨Z1007,Z3861,Z7813,Z1007⟩,⟨Z1744,(R Z4747 u8 8),Z1744,Z1744⟩,⟨(R u113 Z2510 113),(R Z5329 u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3077 u64 64),(R Z6366 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3089,Z6402,(R u1 Z5 1)⟩,⟨Z1018,Z3868,(R Z7822 u64 64),Z1018⟩,⟨Z1756,(R (R (R Z4770 u8 8) u79 79) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z5353,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z181,(R u127 Z3300 127),(R Z6792 u64 64),Z181⟩,⟨Z1165,Z4059,Z1165,Z1165⟩,⟨(R u109 Z1930 109),(R Z4855 u8 8),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2661,(R Z5475 u22 22),Z2661,Z2661⟩⟩,⟨⟨(R u80 (R u70 Z390 70) 80),Z3521,Z7399,(R u80 (R u70 Z390 70) 80)⟩,⟨Z1387,(R Z4327 u22 22),Z1387,Z1387⟩,⟨Z2082,(R Z4962 u22 22),Z2082,Z2082⟩,⟨Z2782,Z5670,Z2782,Z2782⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z3708,Z7645,(R u80 (R u78 Z818 78) 80)⟩,⟨Z1505,Z4560,Z1505,Z1505⟩,⟨(R u43 Z2249 43),(R (R Z5217 u22 22) u79 79),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u49 Z2902 49),Z5808,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u45 Z3115 45),Z6466,(R u65 Z29 65)⟩,⟨Z1034,(R (R Z3984 u8 8) u79 79),Z1034,Z1034⟩,⟨(R u107 Z1815 107),(R Z4789 u8 8),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z5388,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3325,(R Z6847 u64 64),(R u1 Z213 1)⟩,⟨Z1242,Z4097,Z1242,Z1242⟩,⟨Z1975,(R Z4873 u8 8),Z1975,Z1975⟩,⟨Z2678,(R Z5497 u22 22),Z2678,Z2678⟩⟩,⟨⟨Z474,Z3578,(R Z7454 u94 94),Z474⟩,⟨Z1411,(R Z4355 u22 22),Z1411,Z1411⟩,⟨Z2101,Z4999,Z2101,Z2101⟩,⟨Z2819,Z5713,Z2819,Z2819⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z3762,(R Z7687 u64 64),(R (R Z908 u22 22) u26 26)⟩,⟨Z1574,Z4605,Z1574,Z1574⟩,⟨(R u45 Z2299 45),(R Z5259 u79 79),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2963,Z5860,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3180 u64 64),Z6550,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1089 u87 87),(R Z4011 u8 8),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1858,(R (R Z4807 u8 8) u22 22),Z1858,Z1858⟩,⟨(R u49 Z2578 49),(R (R Z5426 u22 22) u87 87),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u70 Z289 70),Z3388,(R Z6880 u64 64),(R u70 Z289 70)⟩,⟨(R Z1279 u26 26),(R Z4220 u79 79),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2026,(R Z4892 u8 8),Z2026,Z2026⟩,⟨(R u113 Z2719 113),(R Z5537 u87 87),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3614,Z7508,(R u107 Z554 107)⟩,⟨(R Z1439 u26 26),(R Z4400 u87 87),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R Z2202 u110 110),Z5021,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2861 u64 64),Z5743,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z970,Z3811,(R Z7753 u64 64),Z970⟩,⟨Z1627,Z4668,Z1627,Z1627⟩,⟨(R u45 Z2334 45),(R Z5282 u79 79),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u90 Z2990 90),Z6022,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3252 127),Z6638,(R u65 Z128 65)⟩,⟨Z1149,(R Z4031 u8 8),Z1149,Z1149⟩,⟨Z1882,(R Z4838 u8 8),Z1882,Z1882⟩,⟨Z2634,(R Z5456 u22 22),Z2634,Z2634⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z3464,(R Z7232 u74 74),(R (R Z347 u79 79) u87 87)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),Z4266,(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨Z2054,Z4943,Z2054,Z2054⟩,⟨Z2762,(R Z5561 u87 87),Z2762,Z2762⟩⟩,⟨⟨(R u80 Z609 80),Z3654,(R Z7577 u64 64),(R u80 Z609 80)⟩,⟨Z1457,Z4520,Z1457,Z1457⟩,⟨(R u107 Z2229 107),Z5052,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2877,Z5775,Z2877,Z2877⟩⟩,⟨⟨Z996,Z3837,(R (R Z7786 u64 64) u94 94),Z996⟩,⟨(R u80 Z1671 80),(R Z4735 u8 8),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u49 Z2490 49),(R Z5315 u22 22),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z6194 u74 74),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3095,Z6418,(R u1 Z12 1)⟩,⟨Z1022,Z3876,(R Z7832 u64 64),Z1022⟩,⟨Z1775,(R (R Z4775 u8 8) u79 79),Z1775,Z1775⟩,⟨(R u113 Z2519 113),Z5365,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z186,Z3305,Z6801,Z186⟩,⟨Z1201,(R Z4068 u87 87),Z1201,Z1201⟩,⟨Z1944,(R Z4860 u8 8),Z1944,Z1944⟩,⟨Z2665,(R Z5479 u22 22),Z2665,Z2665⟩⟩,⟨⟨(R u80 (R u70 Z394 70) 80),Z3546,(R Z7410 u64 64),(R u80 (R u70 Z394 70) 80)⟩,⟨Z1393,(R Z4331 u22 22),Z1393,Z1393⟩,⟨Z2086,(R Z4970 u87 87),Z2086,Z2086⟩,⟨Z2786,Z5677,Z2786,Z2786⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3715,Z7650,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1515 u77 77) u94 94),Z4570,(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u107 Z2269 107),(R (R Z5223 u79 79) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2924 113),Z5814,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3137 109),Z6486,(R u65 Z34 65)⟩,⟨Z1038,(R (R Z3992 u8 8) u22 22),Z1038,Z1038⟩,⟨(R u107 Z1828 107),(R Z4793 u8 8),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z5399,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3331,Z6859,(R u65 Z232 65)⟩,⟨Z1246,Z4104,Z1246,Z1246⟩,⟨(R u70 Z1982 70),(R Z4878 u8 8),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u49 Z2682 49),(R Z5503 u22 22),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3585,(R Z7482 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨Z1419,(R Z4359 u22 22),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5004,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2836 u87 87),Z5718,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u90 Z924 90),Z3769,Z7707,(R u90 Z924 90)⟩,⟨Z1580,Z4611,Z1580,Z1580⟩,⟨(R u45 Z2308 45),(R Z5265 u79 79),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2972 u26 26),Z5903,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3189,(R Z6566 u64 64),(R u1 Z90 1)⟩,⟨(R Z1094 u87 87),(R Z4016 u8 8),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1863,(R (R Z4811 u8 8) u22 22),Z1863,Z1863⟩,⟨(R u49 Z2591 49),(R Z5443 u22 22),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3417,(R Z7094 u64 64),(R u70 Z296 70)⟩,⟨(R u90 Z1284 90),(R Z4234 u79 79),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2035,(R Z4898 u8 8),Z2035,Z2035⟩,⟨Z2731,(R Z5542 u87 87),Z2731,Z2731⟩⟩,⟨⟨Z567,Z3618,(R Z7522 u94 94),Z567⟩,⟨(R u90 Z1443 90),(R Z4416 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R (R Z2206 u74 74) u110 110),Z5026,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R Z2865 u64 64),Z5753,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),Z3817,Z7759,(R Z983 u87 87)⟩,⟨(R Z1647 u64 64),Z4688,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5288 u79 79),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z2999,Z6122,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z156,(R u127 (R Z3261 u111 111) 127),(R Z6670 u64 64),Z156⟩,⟨Z1153,(R Z4035 u8 8),Z1153,Z1153⟩,⟨Z1886,(R Z4842 u8 8),Z1886,Z1886⟩,⟨Z2642,(R Z5460 u22 22),Z2642,Z2642⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z3489,(R (R Z7258 u74 74) u94 94),(R (R Z351 u79 79) u87 87)⟩,⟨Z1364,Z4300,Z1364,Z1364⟩,⟨Z2061,Z4947,Z2061,Z2061⟩,⟨Z2770,(R Z5582 u87 87),Z2770,Z2770⟩⟩,⟨⟨(R u45 Z631 45),Z3671,(R Z7596 u64 64),(R u45 Z631 45)⟩,⟨Z1467,Z4532,Z1467,Z1467⟩,⟨(R u107 Z2234 107),(R Z5200 u79 79),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2881,Z5781,Z2881,Z2881⟩⟩,⟨⟨Z1000,Z3847,(R Z7792 u94 94),Z1000⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z4740 u8 8),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2497 49),(R Z5319 u22 22),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3054,(R Z6214 u74 74),Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3100,Z6434,(R u65 Z21 65)⟩,⟨Z1026,(R Z3895 u8 8),(R Z7839 u64 64),Z1026⟩,⟨Z1781,(R (R Z4779 u8 8) u79 79),Z1781,Z1781⟩,⟨(R u49 Z2523 49),Z5373,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z190,Z3317,Z6823,Z190⟩,⟨Z1219,Z4080,Z1219,Z1219⟩,⟨Z1964,(R Z4864 u8 8),Z1964,Z1964⟩,⟨Z2669,(R Z5485 u22 22),Z2669,Z2669⟩⟩,⟨⟨Z398,Z3553,Z7426,Z398⟩,⟨Z1400,(R Z4340 u22 22),Z1400,Z1400⟩,⟨Z2092,(R Z4975 u87 87),Z2092,Z2092⟩,⟨Z2797,Z5683,Z2797,Z2797⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3733,(R (R Z7659 u64 64) u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1523,Z4580,Z1523,Z1523⟩,⟨(R u107 Z2273 107),(R (R Z5230 u79 79) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2942,Z5825,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R u109 Z3145 109) 127),Z6506,(R u1 Z39 1)⟩,⟨Z1042,(R Z4003 u8 8),Z1042,Z1042⟩,⟨Z1841,(R Z4797 u8 8),Z1841,Z1841⟩,⟨(R u113 Z2555 113),Z5410,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3341,Z6866,(R u70 Z276 70)⟩,⟨(R Z1250 u87 87),(R Z4192 u79 79),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z1996,(R Z4883 u8 8),Z1996,Z1996⟩,⟨(R u49 Z2694 49),(R Z5522 u87 87),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3595,(R Z7492 u94 94),(R u43 Z521 43)⟩,⟨Z1423,(R Z4374 u87 87),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5008,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2844,Z5723,Z2844,Z2844⟩⟩,⟨⟨Z936,Z3793,(R Z7729 u64 64),Z936⟩,⟨Z1589,Z4626,Z1589,Z1589⟩,⟨(R u45 Z2312 45),(R Z5272 u79 79),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2979 90),Z5986,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3208 u94 94) u110 110),(R Z6586 u94 94),(R u1 Z104 1)⟩,⟨(R u70 Z1127 70),(R Z4020 u8 8),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1870,(R (R Z4817 u8 8) u87 87),Z1870,Z1870⟩,⟨(R u113 Z2605 113),(R Z5447 u22 22),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z317,Z3433,Z7120,Z317⟩,⟨(R u90 Z1335 90),(R Z4244 u79 79),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2044 u111 111),(R Z4928 u79 79),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2745,(R Z5549 u87 87),Z2745,Z2745⟩⟩,⟨⟨(R Z587 u16 16),Z3633,(R Z7530 u64 64),(R Z587 u16 16)⟩,⟨Z1448,Z4482,Z1448,Z1448⟩,⟨(R u43 Z2217 43),Z5032,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2869,Z5757,Z2869,Z2869⟩⟩,⟨⟨(R Z988 u87 87),Z3825,(R Z7767 u64 64),(R Z988 u87 87)⟩,⟨Z1656,Z4698,Z1656,Z1656⟩,⟨(R Z2457 u16 16),(R Z5301 u79 79),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u43 Z3015 43),Z6150,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z165,(R u127 Z3292 127),Z6694,Z165⟩,⟨Z1157,(R Z4040 u8 8),Z1157,Z1157⟩,⟨Z1890,(R Z4846 u8 8),Z1890,Z1890⟩,⟨Z2648,(R Z5465 u22 22),Z2648,Z2648⟩⟩,⟨⟨(R u70 Z382 70),Z3496,(R Z7279 u74 74),(R u70 Z382 70)⟩,⟨Z1371,(R (R Z4314 u22 22) u87 87),Z1371,Z1371⟩,⟨(R Z2074 u8 8),(R Z4954 u22 22),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2774,Z5657,Z2774,Z2774⟩⟩,⟨⟨(R Z747 u16 16),Z3677,Z7607,(R Z747 u16 16)⟩,⟨Z1473,Z4539,Z1473,Z1473⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5205 u79 79),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2886,Z5792,Z2886,Z2886⟩⟩,⟨⟨Z1004,Z3858,Z7798,Z1004⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4744 u8 8),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),(R Z5323 u22 22),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3074 u64 64),Z6350,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3104,Z6450,(R u65 Z25 65)⟩,⟨Z1030,(R Z3975 u8 8),(R Z7851 u64 64),Z1030⟩,⟨(R u43 Z1792 43),(R (R Z4784 u8 8) u22 22),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2527 49),Z5380,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3321,Z6834,Z194⟩,⟨(R (R Z1227 u8 8) u22 22),Z4091,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R Z1968 u6 6),(R Z4869 u8 8),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2674,(R Z5491 u22 22),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z411 1),Z3560,Z7436,(R u1 Z411 1)⟩,⟨Z1407,(R Z4350 u22 22),Z1407,Z1407⟩,⟨Z2097,Z4994,Z2097,Z2097⟩,⟨(R Z2813 u63 63),Z5699,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z883,Z3758,(R Z7677 u64 64),Z883⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z4594,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2277 107),(R Z5252 u79 79),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2952,Z5830,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3158,Z6526,(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1067 u22 22),(R Z4007 u8 8),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1850,(R (R Z4803 u8 8) u22 22),Z1850,Z1850⟩,⟨Z2574,(R (R Z5421 u22 22) u87 87),Z2574,Z2574⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3357,Z6870,(R u78 (R u70 Z284 70) 78)⟩,⟨Z1254,(R Z4206 u79 79),Z1254,Z1254⟩,⟨Z2020,(R Z4887 u8 8),Z2020,Z2020⟩,⟨(R u113 Z2712 113),(R Z5532 u87 87),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3601,(R Z7500 u64 64),(R u43 Z531 43)⟩,⟨Z1433,(R Z4384 u87 87),Z1433,Z1433⟩,⟨Z2175,Z5015,Z2175,Z2175⟩,⟨Z2852,Z5732,Z2852,Z2852⟩⟩,⟨⟨Z958,Z3799,(R Z7747 u64 64),Z958⟩,⟨(R u127 Z1611 127),Z4640,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R Z5277 u79 79),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111)⟩,⟨(R u90 Z2985 90),Z6005,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3241 127),(R (R Z6598 u64 64) u94 94),(R u65 Z118 65)⟩,⟨Z1134,(R Z4026 u8 8),Z1134,Z1134⟩,⟨Z1877,(R (R Z4821 u8 8) u87 87),Z1877,Z1877⟩,⟨(R u113 Z2617 113),(R Z5451 u22 22),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3439,(R Z7151 u64 64),(R Z323 u8 8)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R Z4256 u22 22),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨Z2049,(R Z4938 u87 87),Z2049,Z2049⟩,⟨(R Z2756 u22 22),(R Z5555 u87 87),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u80 Z596 80),Z3641,Z7547,(R u80 Z596 80)⟩,⟨(R u90 Z1452 90),Z4505,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2224 43),Z5045,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2873,Z5763,Z2873,Z2873⟩⟩,⟨⟨Z992,Z3830,(R (R Z7775 u64 64) u94 94),Z992⟩,⟨(R u80 Z1661 80),Z4714,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u80 Z2479 80),(R Z5307 u79 79),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u107 Z3033 107),(R Z6166 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z174,(R u127 Z3296 127),Z6779,Z174⟩,⟨Z1161,(R Z4044 u8 8),Z1161,Z1161⟩,⟨(R u45 Z1905 45),(R Z4851 u8 8),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2653,(R Z5469 u22 22),Z2653,Z2653⟩⟩,⟨⟨Z386,Z3505,(R (R Z7286 u64 64) u74 74),Z386⟩,⟨Z1382,(R Z4322 u22 22),Z1382,Z1382⟩,⟨Z2078,(R Z4958 u22 22),Z2078,Z2078⟩,⟨Z2778,Z5663,Z2778,Z2778⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z3686,Z7628,(R u80 (R u78 Z814 78) 80)⟩,⟨Z1489,Z4547,Z1489,Z1489⟩,⟨(R u43 Z2245 43),(R (R Z5212 u22 22) u79 79),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2890,Z5799,Z2890,Z2890⟩⟩,⟨⟨Z1008,Z3862,(R Z7814 u64 64),Z1008⟩,⟨Z1748,(R Z4748 u8 8),Z1748,Z1748⟩,⟨(R u113 Z2511 113),(R Z5332 u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3078 u64 64),Z6374,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3091,Z6406,(R u1 Z8 1)⟩,⟨Z1019,Z3873,Z7825,Z1019⟩,⟨Z1768,(R (R Z4772 u8 8) u79 79),Z1768,Z1768⟩,⟨(R u113 Z2516 113),Z5358,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,Z3301,Z6794,Z182⟩,⟨Z1166,Z4060,Z1166,Z1166⟩,⟨(R u109 Z1931 109),(R Z4856 u8 8),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,(R Z5476 u22 22),Z2662,Z2662⟩⟩,⟨⟨(R u70 Z391 70),Z3524,Z7400,(R u70 Z391 70)⟩,⟨Z1388,(R Z4328 u22 22),Z1388,Z1388⟩,⟨Z2083,(R Z4963 u22 22),Z2083,Z2083⟩,⟨Z2783,Z5672,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3710,Z7647,(R u80 (R u78 Z819 78) 80)⟩,⟨Z1507,Z4564,Z1507,Z1507⟩,⟨(R u43 Z2250 43),(R (R Z5218 u22 22) u79 79),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u49 Z2908 49),Z5809,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 Z3124 45),Z6469,(R u65 Z30 65)⟩,⟨Z1035,(R Z3987 u8 8),Z1035,Z1035⟩,⟨(R u107 Z1818 107),(R Z4790 u8 8),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z5391,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3326,(R Z6850 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1243,Z4099,Z1243,Z1243⟩,⟨(R u70 Z1976 70),(R Z4874 u8 8),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2679,(R Z5499 u22 22),Z2679,Z2679⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3581,(R (R Z7460 u64 64) u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1412,(R Z4356 u22 22),Z1412,Z1412⟩,⟨Z2102,Z5000,Z2102,Z2102⟩,⟨(R u127 Z2821 127),Z5714,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u90 Z920 90),Z3763,(R Z7700 u94 94),(R u90 Z920 90)⟩,⟨Z1575,Z4607,Z1575,Z1575⟩,⟨(R u45 Z2300 45),(R Z5260 u79 79),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2968 u26 26),Z5863,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3181 u64 64),Z6554,(R u65 Z71 65)⟩,⟨(R Z1090 u87 87),(R Z4012 u8 8),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1859,(R (R Z4808 u8 8) u22 22),Z1859,Z1859⟩,⟨(R u49 Z2579 49),(R (R Z5427 u22 22) u87 87),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3412,(R Z6883 u64 64),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1280,(R Z4224 u79 79),Z1280,Z1280⟩,⟨Z2028,(R Z4894 u8 8),Z2028,Z2028⟩,⟨(R u113 Z2720 113),(R Z5538 u87 87),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3615,(R Z7511 u64 64),(R u107 Z558 107)⟩,⟨(R u90 Z1440 90),(R Z4404 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R (R Z2203 u74 74) u110 110),Z5022,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R Z2862 u64 64),Z5744,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z971,Z3813,Z7754,Z971⟩,⟨Z1630,Z4676,Z1630,Z1630⟩,⟨(R u45 Z2335 45),(R Z5283 u79 79),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u90 Z2991 90),(R Z6026 u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 Z3255 127),Z6646,(R u65 Z130 65)⟩,⟨Z1150,(R Z4032 u8 8),Z1150,Z1150⟩,⟨Z1883,(R Z4839 u8 8),Z1883,Z1883⟩,⟨Z2636,(R Z5457 u22 22),Z2636,Z2636⟩⟩,⟨⟨(R Z348 u79 79),Z3465,(R (R Z7237 u64 64) u74 74),(R Z348 u79 79)⟩,⟨Z1360,Z4268,Z1360,Z1360⟩,⟨Z2055,Z4944,Z2055,Z2055⟩,⟨Z2764,(R Z5572 u87 87),Z2764,Z2764⟩⟩,⟨⟨(R u80 Z610 80),Z3656,Z7583,(R u80 Z610 80)⟩,⟨Z1459,Z4522,Z1459,Z1459⟩,⟨(R u107 Z2230 107),(R (R Z5193 u22 22) u79 79),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2878,Z5777,Z2878,Z2878⟩⟩,⟨⟨Z997,Z3842,(R Z7787 u94 94),Z997⟩,⟨(R Z1673 u94 94),(R (R Z4736 u8 8) u22 22),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2491 49),(R Z5316 u22 22),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z6198 u74 74) u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3096,Z6422,(R u1 Z18 1)⟩,⟨Z1023,Z3878,Z7833,Z1023⟩,⟨Z1778,(R (R Z4776 u8 8) u79 79),Z1778,Z1778⟩,⟨(R u113 Z2520 113),Z5367,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z187,Z3307,(R Z6805 u64 64),Z187⟩,⟨Z1206,Z4074,Z1206,Z1206⟩,⟨Z1949,(R Z4861 u8 8),Z1949,Z1949⟩,⟨Z2666,(R Z5481 u22 22),Z2666,Z2666⟩⟩,⟨⟨(R u70 Z395 70),Z3547,Z7412,(R u70 Z395 70)⟩,⟨Z1394,(R Z4332 u22 22),Z1394,Z1394⟩,⟨Z2088,(R Z4971 u87 87),Z2088,Z2088⟩,⟨Z2787,Z5678,Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3716,(R Z7651 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1516 u77 77) u94 94),Z4572,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u107 Z2270 107),(R (R Z5224 u79 79) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2928 113),Z5817,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z3139 109),(R Z6490 u64 64),Z35⟩,⟨Z1039,(R (R Z3995 u8 8) u87 87),Z1039,Z1039⟩,⟨Z1833,(R Z4794 u8 8),Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z5403,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3333,(R Z6862 u64 64),(R u65 Z233 65)⟩,⟨Z1247,Z4108,Z1247,Z1247⟩,⟨(R u70 Z1985 70),(R Z4879 u8 8),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u49 Z2686 49),(R Z5504 u22 22),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3586,(R Z7485 u64 64),(R (R Z485 u14 14) u26 26)⟩,⟨Z1420,(R Z4360 u22 22),Z1420,Z1420⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5005,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2840,Z5720,Z2840,Z2840⟩⟩,⟨⟨(R u90 Z926 90),Z3771,Z7708,(R u90 Z926 90)⟩,⟨Z1583,Z4612,Z1583,Z1583⟩,⟨(R u45 Z2309 45),(R Z5268 u79 79),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2973,Z5974,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3195,(R Z6574 u94 94),(R u1 Z91 1)⟩,⟨Z1122,(R Z4017 u8 8),Z1122,Z1122⟩,⟨Z1864,(R (R Z4814 u8 8) u87 87),Z1864,Z1864⟩,⟨(R u113 Z2602 113),(R Z5444 u22 22),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3418,(R Z7106 u64 64),Z300⟩,⟨(R u90 Z1286 90),(R Z4236 u79 79),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2038,(R Z4899 u8 8),Z2038,Z2038⟩,⟨Z2734,(R Z5546 u87 87),Z2734,Z2734⟩⟩,⟨⟨Z568,Z3619,Z7524,Z568⟩,⟨Z1444,Z4470,Z1444,Z1444⟩,⟨(R u43 Z2212 43),Z5027,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2866 u64 64),Z5754,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z3818,(R Z7762 u64 64),(R Z984 u87 87)⟩,⟨(R (R Z1648 u16 16) u64 64),Z4693,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5292 u79 79),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u43 Z3002 43),Z6130,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨Z161,(R u127 (R Z3262 u111 111) 127),Z6674,Z161⟩,⟨Z1154,(R Z4036 u8 8),Z1154,Z1154⟩,⟨Z1887,(R Z4843 u8 8),Z1887,Z1887⟩,⟨Z2645,(R Z5461 u22 22),Z2645,Z2645⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3491,(R (R Z7259 u74 74) u94 94),(R (R Z352 u79 79) u87 87)⟩,⟨Z1365,Z4304,Z1365,Z1365⟩,⟨Z2063,Z4948,Z2063,Z2063⟩,⟨Z2771,Z5653,Z2771,Z2771⟩⟩,⟨⟨(R u45 Z633 45),Z3672,(R Z7600 u94 94),(R u45 Z633 45)⟩,⟨Z1468,Z4536,Z1468,Z1468⟩,⟨(R u107 Z2238 107),(R Z5202 u79 79),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2882,Z5784,Z2882,Z2882⟩⟩,⟨⟨Z1001,Z3848,(R (R Z7793 u64 64) u94 94),Z1001⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4741 u8 8),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2499 49),(R Z5320 u22 22),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3056,(R Z6218 u74 74),Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3101,Z6438,(R u65 Z22 65)⟩,⟨Z1027,Z3962,(R Z7845 u64 64),Z1027⟩,⟨Z1782,(R (R Z4780 u8 8) u79 79),Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z5377,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z191,Z3318,Z6824,Z191⟩,⟨(R (R Z1222 u8 8) u22 22),Z4088,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z1965 u6 6),(R Z4865 u8 8),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2671,(R Z5486 u22 22),Z2671,Z2671⟩⟩,⟨⟨(R u80 Z399 80),Z3555,Z7429,(R u80 Z399 80)⟩,⟨Z1401,(R Z4346 u22 22),Z1401,Z1401⟩,⟨Z2093,Z4991,Z2093,Z2093⟩,⟨(R Z2808 u63 63),Z5685,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3735,Z7663,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z4584,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2274 107),(R Z5247 u79 79),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2946,Z5826,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R u109 Z3147 109) 127),Z6510,(R u1 Z43 1)⟩,⟨(R Z1063 u22 22),(R Z4004 u8 8),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1843,(R (R (R Z4799 u8 8) u22 22) u87 87),Z1843,Z1843⟩,⟨(R u113 Z2556 113),Z5413,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3351,Z6867,(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1251 u87 87),(R (R Z4194 u22 22) u79 79),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2006,(R Z4884 u8 8),Z2006,Z2006⟩,⟨(R u49 Z2700 49),(R Z5526 u87 87),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3596,Z7493,(R u43 Z522 43)⟩,⟨Z1430,(R Z4376 u87 87),Z1430,Z1430⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5010,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2846,Z5726,Z2846,Z2846⟩⟩,⟨⟨Z941,Z3794,(R Z7733 u94 94),Z941⟩,⟨Z1599,Z4628,Z1599,Z1599⟩,⟨(R u109 Z2322 109),(R Z5273 u79 79),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2982 90),Z5990,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3209 u94 94) u110 110),(R Z6590 u94 94),(R u65 Z115 65)⟩,⟨Z1128,(R Z4023 u8 8),Z1128,Z1128⟩,⟨Z1873,(R (R Z4818 u8 8) u87 87),Z1873,Z1873⟩,⟨(R u113 Z2613 113),(R Z5448 u22 22),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z318,Z3434,Z7129,Z318⟩,⟨(R u90 Z1337 90),(R Z4246 u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2046 u111 111),(R Z4932 u79 79),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2748,(R Z5551 u87 87),Z2748,Z2748⟩⟩,⟨⟨(R Z588 u16 16),Z3635,(R Z7531 u94 94),(R Z588 u16 16)⟩,⟨Z1449,Z4484,Z1449,Z1449⟩,⟨(R u43 Z2218 43),Z5042,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2870,Z5758,Z2870,Z2870⟩⟩,⟨⟨Z989,Z3826,(R Z7768 u64 64),Z989⟩,⟨(R u80 Z1657 80),Z4700,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5303 u79 79),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u43 Z3019 43),Z6154,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R u127 Z3293 127),(R Z6698 u64 64),(R Z166 u8 8)⟩,⟨Z1158,(R Z4041 u8 8),Z1158,Z1158⟩,⟨(R u45 Z1892 45),(R Z4847 u8 8),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2650,(R Z5466 u22 22),Z2650,Z2650⟩⟩,⟨⟨(R u70 Z383 70),Z3498,(R Z7280 u74 74),(R u70 Z383 70)⟩,⟨Z1374,(R (R Z4315 u22 22) u87 87),Z1374,Z1374⟩,⟨(R Z2075 u8 8),(R Z4955 u22 22),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2775,Z5658,Z2775,Z2775⟩⟩,⟨⟨(R Z748 u16 16),Z3680,Z7608,(R Z748 u16 16)⟩,⟨Z1474,Z4540,Z1474,Z1474⟩,⟨Z2242,(R (R (R Z5208 u22 22) u79 79) u87 87),Z2242,Z2242⟩,⟨Z2887,Z5793,Z2887,Z2887⟩⟩,⟨⟨Z1005,Z3859,Z7799,Z1005⟩,⟨Z1731,(R Z4745 u8 8),Z1731,Z1731⟩,⟨(R u113 Z2508 113),(R Z5324 u22 22),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3075 u64 64),Z6358,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3105,Z6454,(R u65 Z26 65)⟩,⟨Z1031,(R Z3976 u8 8),Z1031,Z1031⟩,⟨(R u43 Z1801 43),(R (R Z4785 u8 8) u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2528 49),Z5382,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3322,Z6842,(R u1 Z206 1)⟩,⟨Z1238,Z4092,Z1238,Z1238⟩,⟨(R Z1969 u6 6),(R Z4870 u8 8),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2675,(R Z5494 u22 22),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z414 1),Z3572,Z7447,(R u1 Z414 1)⟩,⟨Z1408,(R Z4351 u22 22),Z1408,Z1408⟩,⟨Z2098,Z4996,Z2098,Z2098⟩,⟨(R u127 Z2815 127),Z5700,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z3759,(R Z7681 u64 64),(R (R Z904 u22 22) u26 26)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z4596,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2278 107),(R Z5253 u79 79),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2957,Z5844,Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3165,(R Z6534 u94 94),(R u65 Z64 65)⟩,⟨Z1068,(R Z4008 u8 8),Z1068,Z1068⟩,⟨Z1851,(R (R Z4804 u8 8) u22 22),Z1851,Z1851⟩,⟨Z2575,(R (R Z5422 u22 22) u87 87),Z2575,Z2575⟩⟩,⟨⟨(R u70 Z285 70),Z3359,Z6871,(R u70 Z285 70)⟩,⟨(R Z1275 u26 26),(R Z4208 u79 79),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2021,(R Z4889 u8 8),Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R Z5533 u87 87),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3602,Z7502,(R u107 Z542 107)⟩,⟨(R Z1434 u26 26),(R Z4387 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2176,Z5017,Z2176,Z2176⟩,⟨Z2853,Z5733,Z2853,Z2853⟩⟩,⟨⟨Z959,Z3800,Z7748,Z959⟩,⟨(R (R Z1619 u79 79) u87 87),Z4644,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u45 Z2330 45),(R Z5278 u79 79),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u90 Z2987 90),Z6006,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 Z3244 127),(R (R Z6599 u64 64) u94 94),(R u65 Z125 65)⟩,⟨(R u70 Z1137 70),(R Z4027 u8 8),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1879,(R (R Z4822 u8 8) u87 87),Z1879,Z1879⟩,⟨Z2626,(R Z5452 u22 22),Z2626,Z2626⟩⟩,⟨⟨Z326,Z3460,(R (R Z7193 u74 74) u94 94),Z326⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4258 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2050,Z4940,Z2050,Z2050⟩,⟨(R Z2757 u22 22),(R Z5556 u87 87),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u80 Z597 80),Z3642,(R Z7556 u64 64),(R u80 Z597 80)⟩,⟨(R u90 Z1453 90),Z4507,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2225 43),Z5047,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2874,Z5764,Z2874,Z2874⟩⟩,⟨⟨Z993,Z3831,(R Z7778 u94 94),Z993⟩,⟨(R u80 Z1668 80),Z4716,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u80 Z2480 80),(R Z5308 u79 79),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u107 Z3035 107),(R Z6182 u74 74),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z175,(R u127 Z3297 127),Z6781,Z175⟩,⟨Z1162,(R Z4056 u79 79),Z1162,Z1162⟩,⟨Z1913,(R Z4852 u8 8),Z1913,Z1913⟩,⟨Z2654,(R Z5470 u22 22),Z2654,Z2654⟩⟩,⟨⟨(R u80 Z387 80),Z3506,(R (R Z7289 u64 64) u74 74),(R u80 Z387 80)⟩,⟨Z1383,(R Z4323 u22 22),Z1383,Z1383⟩,⟨Z2079,(R Z4959 u22 22),Z2079,Z2079⟩,⟨Z2779,Z5667,Z2779,Z2779⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z3688,(R Z7629 u64 64),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1490,Z4548,Z1490,Z1490⟩,⟨(R u43 Z2246 43),(R (R Z5213 u22 22) u79 79),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2891,Z5800,Z2891,Z2891⟩⟩,⟨⟨Z1009,Z3863,Z7818,Z1009⟩,⟨Z1749,(R Z4749 u8 8),Z1749,Z1749⟩,⟨(R u113 Z2512 113),(R Z5335 u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3080,Z6382,Z3080,Z3080⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41508 ok41508)
