import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s30476 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 352291) (lf 7600959361861928157208) (lf 352291) (lf 352291)) (node (lf 46734143692805) (lf 1004406082002976804) (lf 46734143692805) (lf 46734143692805)) (node (lf 15906676933) (lf 8781496945983028166692) (lf 15906676933) (lf 15906676933))) (node (node (lf 110510650499205) (lf 1144021517400522768) (lf 110510650499205) (lf 110510650499205)) (node (lf 129205167022219) (lf 7600869293167915466782) (lf 129205167022219) (lf 129205167022219)) (node (lf 61028197556295) (lf 720654014831771656) (lf 61028197556295) (lf 61028197556295)) (node (lf 1958123) (lf 8781695117560772362300) (lf 1958123) (lf 1958123))) (node (node (lf 44531361898509) (lf 954870335466537012) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031301390908245950482) (lf 113261241024556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 581655) (lf 7010528436916257636364) (lf 581655) (lf 581655)) (lf 136905708437720)) (node (node (lf 12282159251) (lf 1008885487810871312) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124557991190806554) (lf 16643981388) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510321749) (lf 846758097833033748) (lf 6510321749) (lf 6510321749)) (lf 3408159))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 819741997224149020) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 122608297689136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 855777391849898026) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 13087473688) (lf 5033517067) (lf 5033517067)) (node (lf 33538393350157) (lf 113260301500446) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523156041) (lf 6936741458422261956616) (lf 44535523156041) (lf 44535523156041)) (lf 130857723298000)) (node (node (lf 88520417976457) (lf 13087719478) (lf 88520417976457) (lf 88520417976457)) (node (lf 29140480991253) (lf 8265069185507607035956) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023575) (lf 129751768203276) (lf 2023575) (lf 2023575)) (lf 115457101795695841518534718)) (node (node (lf 7969714099905612644488) (lf 92368640737296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33539064504349) (lf 14966390792) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 801730904363253796) (lf 1843297) (lf 1843297)) (lf 3244331))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 100060658843676) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035209) (lf 14966882372) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016073) (lf 15838576688) (lf 16712016073) (lf 16712016073))) (node (node (lf 42334217805837) (lf 1335324) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884109) (lf 102265856147496) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101206729) (lf 639588116121894924) (lf 15101206729) (lf 15101206729)) (lf 134706483601589)) (node (node (lf 15944596496403) (lf 113262784528460) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702859460773) (lf 113261912113206) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368537) (lf 6936714440123032567822) (lf 14564368537) (lf 14564368537)) (lf 3326211)) (node (node (lf 33537050976269) (lf 1116971880478769168) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 950340894765252622) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 12617777212) (lf 1892581) (lf 1892581)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 128104447385737) (lf 139646433067036) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388921925) (lf 1062972120223285308) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 107764756545596) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789811215) (lf 13087522846) (lf 43432789811215) (lf 43432789811215)) (node (lf 104465014505614) (lf 9371954888128416448552) (lf 104465014505614) (lf 104465014505614)) (node (lf 134704738771141) (lf 846764700271607820) (lf 134704738771141) (lf 134704738771141)) (lf 16712130803)) (node (node (lf 810731505810817156) (lf 16643981379) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730988573316399126) (lf 9150593969139103825978) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827037) (lf 846764700808478740) (lf 1827037) (lf 1827037)) (lf 3522833)) (node (node (lf 8191210140627843104910) (lf 86871619387416) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 950373880517230612) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 846766893926055972) (lf 1876069) (lf 1876069)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 10201169944) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 122606686961702) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 97867675353126) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261243017) (lf 878296495538143256) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350187) (lf 7379517371482252951582) (lf 33538393350187) (lf 33538393350187)) (node (lf 100949364644900102929465358) (lf 6936642379230459625480) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114718415)) (node (node (lf 26939175837705) (lf 12080021539) (lf 26939175837705) (lf 26939175837705)) (node (lf 133602945179827) (lf 136350985551916) (lf 133602945179827) (lf 133602945179827)) (node (lf 1827033) (lf 855760899175481356) (lf 1827033) (lf 1827033)) (lf 2056315)) (node (node (lf 6715326495144419672198) (lf 6198817656675055681552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916399583387) (lf 136353267253326) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241820701) (lf 1098959680723877908) (lf 6241820701) (lf 6241820701)) (lf 3522847))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 10603446300) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 14161428530) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 129753781469226) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624254603) (lf 107213926793244) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723173) (lf 139648580960286) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523123217) (lf 104462731952136) (lf 44535523123217) (lf 44535523123217)) (lf 7852679219)) (node (node (lf 720655664502898824) (lf 1008908582051905594) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524299813) (lf 123157382692916) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973385289) (lf 7674692288364302270476) (lf 5973385289) (lf 5973385289)) (lf 1148555360443547838)) (node (node (lf 972865490711117960) (lf 8264952072126085890064) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12685107381) (lf 1062972116733624328) (lf 12685107381) (lf 12685107381)) (node (lf 123709622460577) (lf 1098968479770247204) (lf 123709622460577) (lf 123709622460577)) (lf 3178801))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 1144014369366392860) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 15571083368) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150634525732254580904) (lf 936852081955274800) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81000834017453136398098436) (lf 878300893987373086) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1062952877763674252) (lf 109962437656616) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1008921229322158224) (lf 8707502790911056789516) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 134705544077493)) (node (node (lf 46731190542357) (lf 139651063988300) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675319574692) (lf 136351656640566) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711885001) (lf 936826793187737614) (lf 16711885001) (lf 16711885001)) (lf 3227913)) (node (node (lf 10478164998020038606860) (lf 116557896908816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 14161133582) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1044938478381236284) (lf 1876131) (lf 1876131)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3178881) (lf 1122313) (lf 1122313)) (node (lf 127554691580040) (lf 1144037459110920220) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928820162573) (lf 1071972722945146948) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 130854501072956) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431691) (lf 900827139132686376) (lf 113809185431691) (lf 113809185431691)) (node (lf 130854635749518) (lf 7822230229749414133804) (lf 130854635749518) (lf 130854635749518)) (node (lf 9003002018649834406084) (lf 6272631652368769122316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114783987)) (node (node (lf 954862087250813060) (lf 684626310076760080) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 855784546461073558) (lf 139650460008506) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810587) (lf 738671705970737172) (lf 1810587) (lf 1810587)) (lf 3375385)) (node (node (lf 10805829785) (lf 92369177608216) (lf 10805829785) (lf 10805829785)) (node (lf 12752224416) (lf 10738098224) (lf 12752224416) (lf 12752224416)) (node (lf 7047258149) (lf 1071946878650023972) (lf 7047258149) (lf 7047258149)) (lf 3457353)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 8265096191712208519192) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026930679425286276) (lf 1062972118746890278) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 127554489745446) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379454317793297612932) (lf 900809545872900120) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 8264979101420431556638) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300559) (lf 882793497022201864) (lf 114912858300559) (lf 114912858300559)) (lf 17114718443)) (node (node (lf 10035389073414974177288) (lf 878304194132918326) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929061901273753084066) (lf 100067638165556) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728711) (lf 1062926485121531916) (lf 1728711) (lf 1728711)) (lf 17114816699)) (node (node (lf 1261056275853262868) (lf 8264852992934283558928) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 7010609527555859234970) (lf 136353669906516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 129752305074196) (lf 794719) (lf 794719)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3228003) (lf 4630618117) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 837764092583575580) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485877828) (lf 950363986925699122) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257865) (lf 8560136020396645777450) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476885643) (lf 107214597963804) (lf 11476885643) (lf 11476885643)) (node (lf 95119232770189) (lf 98967321215016) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 134149546344456) (lf 53331750395921) (lf 53331750395921)) (lf 16577880243)) (node (node (lf 936836693155217544) (lf 927851485340483656) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11363716799950764670996) (lf 7379535399074901999670) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8120967257) (lf 9002857861673805905932) (lf 8120967257) (lf 8120967257)) (lf 25770836088)) (node (node (lf 3959676955) (lf 8264961079325340647440) (lf 3959676955) (lf 3959676955)) (node (lf 103916332548268) (lf 116007872364556) (lf 103916332548268) (lf 103916332548268)) (node (lf 1013431976714698912) (lf 1062942981286101034) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3309873))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 1144016568389681180) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 15973736558) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 1098981670956531760) (lf 7449960491) (lf 7449960491))) (node (node (lf 79174300680324) (lf 900827138461597726) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040419495) (lf 11274911784) (lf 16040419495) (lf 16040419495)) (node (lf 1728707) (lf 6936642381429482881036) (lf 1728707) (lf 1728707)) (lf 1103514964915290292)) (node (node (lf 83418980840616371656237060) (lf 14227767363) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1499191) (lf 109963645616186) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 7674692289463813898254) (lf 761931) (lf 761931)) (lf 3244301)) (node (node (lf 10551960965571011592206) (lf 139647641436176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 1071972719321268238) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 91270471270436) (lf 1892515) (lf 1892515)) (lf 3178813))) (node (node (node (lf 40134926016521) (lf 107212047613968) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736873683535806474) (lf 7379454321087469649950) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344827939109294114947084) (lf 1099008066416705644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726061) (lf 134153170223166) (lf 15906726061) (lf 15906726061))) (node (node (lf 13892722831) (lf 954857689941966892) (lf 13892722831) (lf 13892722831)) (node (lf 1369121227708629008) (lf 100067101294636) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9003002017000365523092) (lf 7010501415318493364236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577781943)) (node (node (lf 3691175955) (lf 7379382255796850196496) (lf 3691175955) (lf 3691175955)) (node (lf 1107989974220062870) (lf 116561655005256) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728715) (lf 8781388850795878055956) (lf 1728715) (lf 1728715)) (lf 3522841)) (node (node (lf 15100813471) (lf 7379508360984463310872) (lf 15100813471) (lf 15100813471)) (node (lf 1597507) (lf 104464342736958) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 114360215797796) (lf 7852564549) (lf 7852564549)) (lf 3391821)))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 123155503644696) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302198343) (lf 1099000916034355242) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 8707709970787567370278) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 954870333587488792) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 109961766567966) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297806) (lf 6936714436824497684488) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16040927441)) (node (node (lf 114908697059469) (lf 1008906383028650038) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (node (lf 2023647) (lf 104463000387596) (lf 2023647) (lf 2023647)) (lf 2089087)) (node (node (lf 88520954929289) (lf 6862945479326081286160) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224218816401005428890) (lf 139654620758136) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843423) (lf 7674728321559367811092) (lf 1843423) (lf 1843423)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3228009) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707719) (lf 954857684640038940) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147913) (lf 12751364158) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 12616958000) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944059559941) (lf 13086851100) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125901) (lf 7600878305864728363048) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858284177) (lf 8707709954294892953608) (lf 114912858284177) (lf 114912858284177)) (lf 66528306045013)) (node (node (lf 10403094675) (lf 13423108168) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 109963377180726) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901657) (lf 8707745985290935238668) (lf 8120901657) (lf 8120901657)) (lf 3227907)) (node (node (lf 12550660251) (lf 102264245534736) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705567) (lf 1004410478438940684) (lf 69823216705567) (lf 69823216705567)) (node (lf 942181) (lf 129753110380592) (lf 942181) (lf 942181)) (lf 3227955))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 113254932774940) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291179273090748661770) (lf 950373883201585212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 104465550524466) (lf 15906726091) (lf 15906726091))) (node (node (lf 94567664820356) (lf 1008895937332641822) (lf 94567664820356) (lf 94567664820356)) (node (lf 12819161231) (lf 9371873823335123632168) (lf 12819161231) (lf 12819161231)) (node (lf 64327135043605) (lf 738678309214519308) (lf 64327135043605) (lf 64327135043605)) (lf 8121147447)) (node (node (lf 99516071190661) (lf 15033720928) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578662) (lf 1144016568389828666) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 679963) (lf 738678309751390228) (lf 679963) (lf 679963)) (lf 3293455)) (node (node (lf 86441664369572064459407374) (lf 1143997876691763224) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819325087) (lf 116008409235476) (lf 12819325087) (lf 12819325087)) (node (lf 1990851) (lf 6936741473815424745508) (lf 1990851) (lf 1990851)) (lf 3178821))) (node (node (node (lf 92918464454791) (lf 107212048007184) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772000427) (lf 92369580261406) (lf 15772000427) (lf 15772000427)) (node (lf 44535523139599) (lf 630578717843881992) (lf 44535523139599) (lf 44535523139599)) (node (lf 1648386740300103782) (lf 8707746011679214305340) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 7600770206283894702214) (lf 878301994975412276) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 6936723446222775697420) (lf 729111) (lf 729111)) (lf 136905775554793)) (node (node (lf 10671562903) (lf 774698303697944592) (lf 10671562903) (lf 10671562903)) (node (lf 34638576115755) (lf 139651399532616) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 93468420816916) (lf 1663131) (lf 1663131)) (lf 3473693)) (node (node (lf 15100813457) (lf 7600878297068635340824) (lf 15100813457) (lf 15100813457)) (node (lf 1663171) (lf 122606552743972) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 7231970443788607258660) (lf 16443580645) (lf 16443580645)) (lf 3440975))))) (node (node (node (node (node (lf 90119) (lf 3424597) (lf 90119) (lf 90119)) (node (lf 417827) (lf 7822320290746845429784) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 1004407181514620964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 6936741474914936373286) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001391241) (lf 107212584484888) (lf 92919001391241) (lf 92919001391241)) (node (lf 8633913990596238000266) (lf 8264952079822667284510) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028197556239) (lf 639585917098639368) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114718439) (lf 8781713131959281877052) (lf 17114718439) (lf 17114718439))) (node (node (lf 26939175854089) (lf 1008905283517022260) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031319405306755432466) (lf 8265096202707324796972) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 974871) (lf 8707628891700623392780) (lf 974871) (lf 974871)) (lf 1121531563521933528)) (node (node (lf 10671546503) (lf 1116971880478375952) (lf 10671546503) (lf 10671546503)) (node (lf 105016045559987) (lf 17046683724) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510321741) (lf 855765297221992468) (lf 6510321741) (lf 6510321741)) (lf 3440927))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 86866519113756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 116012436029488) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1062942977795948586) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 1144021517937393688) (lf 9597722763) (lf 9597722763)) (node (lf 59927477755949) (lf 116558836432926) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750412365) (lf 9127198728) (lf 53331750412365) (lf 53331750412365)) (lf 15973843152)) (node (node (lf 114908697043081) (lf 1144021519950659638) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412517) (lf 113261777895476) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002143725928598) (lf 130851279847436) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 140204578889967)) (node (node (lf 972865490711134356) (lf 9371702673355143708688) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 33539064438813) (lf 1004407179635572744) (lf 33539064438813) (lf 33539064438813)) (node (lf 12986944728738600517712) (lf 11007164452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260715))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 1008906378532012060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906121) (lf 14161674320) (lf 128107668906121) (lf 128107668906121)) (node (lf 16712016041) (lf 16375513136) (lf 16712016041) (lf 16712016041))) (node (node (lf 80999653353768227677749252) (lf 1597468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846771849111306380) (lf 9371783751342576058408) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085524113) (lf 78074720927756) (lf 123709085524113) (lf 123709085524113)) (lf 136905641205973)) (node (node (lf 46731190509587) (lf 116561319460940) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859460757) (lf 116560447045686) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272265) (lf 6936723447322287325198) (lf 15101272265) (lf 15101272265)) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 9664299024) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819325087) (lf 1004392886386851854) (lf 12819325087) (lf 12819325087)) (node (lf 1925349) (lf 12751994942) (lf 1925349) (lf 1925349)) (lf 3408183))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 92919873962120) (lf 13825064988) (lf 92919873962120) (lf 92919873962120)) (node (lf 42336231399437) (lf 1071972722408276028) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 114361826410556) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961593089371192508422) (lf 1144021518340046878) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130854635782310) (lf 136350717116456) (lf 130854635782310) (lf 130854635782310)) (node (lf 134704738771093) (lf 882793497290637324) (lf 134704738771093) (lf 134704738771093)) (lf 17114800375)) (node (node (lf 954846693886673028) (lf 16644595832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 123157785346106) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810643) (lf 882793497827508244) (lf 1810643) (lf 1810643)) (lf 3424531)) (node (node (lf 8191210140627843072142) (lf 9371657641756916432920) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819341473) (lf 1062965520469164052) (lf 12819341473) (lf 12819341473)) (node (lf 7315726437) (lf 855774093315014692) (lf 7315726437) (lf 7315726437)) (lf 3375433)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 1143997876692156440) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 14161330214) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 103365233573926) (lf 1892455) (lf 1892455))) (node (node (lf 6198790635083801870468) (lf 878300893584719896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941055131661) (lf 8264961087021922041886) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929432590) (lf 87970057420808) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2089199)) (node (node (lf 44531361882121) (lf 12080930868) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602810945683) (lf 139649520484396) (lf 133602810945683) (lf 133602810945683)) (node (lf 1777863) (lf 882782497342357516) (lf 1777863) (lf 1777863)) (lf 8523833403)) (node (node (lf 1253401) (lf 6346391609265000529936) (lf 1253401) (lf 1253401)) (node (lf 138001394393259) (lf 139651802185806) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241755165) (lf 97866467393556) (lf 6241755165) (lf 6241755165)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 810740295393411100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 14966734898) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757367775272) (lf 134151828045866) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10403045515) (lf 98966985670684) (lf 10403045515) (lf 10403045515)) (node (lf 59926403915789) (lf 94569274638376) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412305) (lf 114358336749576) (lf 53331750412305) (lf 53331750412305)) (lf 16577896691)) (node (node (lf 936828446616682632) (lf 12483584058) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325524299797) (lf 9371954894725486215220) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120901717) (lf 8560136003903971360780) (lf 8120901717) (lf 8120901717)) (lf 1148555359906676926)) (node (node (lf 1269787) (lf 98965710602256) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 1098994316682887176) (lf 12685107373) (lf 12685107373)) (node (lf 1013431976714764496) (lf 846768000148668454) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211569))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 1008908577555300380) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 15839420524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 1044938474622779440) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743115) (lf 819744752982736926) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763625100) (lf 9371846801737359360040) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 696403) (lf 720657313635139596) (lf 696403) (lf 696403)) (lf 1117027414004498644)) (node (node (lf 46732801155093) (lf 13826023502) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319574676) (lf 139650191573046) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14564270233) (lf 103363622961166) (lf 14564270233) (lf 14564270233)) (lf 3293449)) (node (node (lf 85837127663780156267462668) (lf 123154966773776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325175) (lf 14966439950) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 1062952876890751036) (lf 1925351) (lf 1925351)) (lf 3391803))) (node (node (node (lf 22541666164743) (lf 3244417) (lf 22541666164743) (lf 22541666164743)) (node (lf 127554691563656) (lf 16643981340) (lf 127554691563656) (lf 127554691563656)) (node (lf 59928551661581) (lf 1071972723750453328) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639370194860933196) (lf 134153036005436) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 9731956871) (lf 11275624488) (lf 9731956871) (lf 9731956871)) (node (lf 26941055115281) (lf 98967589650476) (lf 26941055115281) (lf 26941055115281)) (node (lf 8117540287063797563540) (lf 738667307924226060) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880247)) (node (node (lf 1237015) (lf 5829855753602429288464) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 13422395464) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827019) (lf 90169885884436) (lf 1827019) (lf 1827019)) (lf 3408153)) (node (node (lf 123705863954585) (lf 7822194189957278826520) (lf 123705863954585) (lf 123705863954585)) (node (lf 12752224416) (lf 116010423418930) (lf 12752224416) (lf 12752224416)) (node (lf 7852630117) (lf 97867541135396) (lf 7852630117) (lf 7852630117)) (lf 3539273)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 9150539907251877609496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 14161362986) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 7231970444888118886438) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399558) (lf 900827138058944536) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926403964965) (lf 9150422816960100646942) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717199) (lf 936836692550746120) (lf 131405532717199) (lf 131405532717199)) (lf 17114718415)) (node (node (lf 10035389090457605734408) (lf 900827140072210486) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929043885775664726162) (lf 9371765743541136310324) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023635) (lf 1098955282677366796) (lf 2023635) (lf 2023635)) (lf 16846315707)) (node (node (lf 1261056275853262856) (lf 86871082516496) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9224227824150620029098) (lf 139652204838996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 134150351650836) (lf 778319) (lf 778319)) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 12282306727) (lf 900814488306286620) (lf 12282306727) (lf 12282306727)) (node (lf 99135164195684672269221896) (lf 1071972721737187378) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915977) (lf 8707709972986590625834) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624500363) (lf 102265520603164) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125925) (lf 6863008542915004121128) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 7231970428395444469768) (lf 53331750363153) (lf 53331750363153)) (lf 9224480056519836713138)) (node (node (lf 3422724115) (lf 927851487487967304) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995749) (lf 8264979114614571089974) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288921) (lf 7231979437793722482700) (lf 6510288921) (lf 6510288921)) (lf 25770786912)) (node (node (lf 3959644179) (lf 100065222246416) (lf 3959644179) (lf 3959644179)) (node (lf 1564735) (lf 14966423564) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 1310768) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326257))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 109956263641116) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302231115) (lf 16376291444) (lf 5302231115) (lf 5302231115)) (node (lf 7181262891) (lf 1062957271447273520) (lf 7181262891) (lf 7181262891))) (node (node (lf 774698310208405636) (lf 107212987531294) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819193999) (lf 1144006672785178664) (lf 12819193999) (lf 12819193999)) (node (lf 1990867) (lf 7231790286609372577804) (lf 1990867) (lf 1990867)) (lf 1117027413064843444)) (node (node (lf 99516071190675) (lf 14228676692) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307680295) (lf 9371846811632964010042) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007709) (lf 8560136005003482988558) (lf 1007709) (lf 1007709)) (lf 3293453)) (node (node (lf 10551960982613777399830) (lf 774702701744455704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325111) (lf 1071979316391034894) (lf 12819325111) (lf 12819325111)) (node (lf 1990891) (lf 6936723459416915230756) (lf 1990891) (lf 1990891)) (lf 3162431))) (node (node (node (lf 40134926082057) (lf 878288798419763216) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884532266470469812234) (lf 756691603917439006) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 5239505895649074839560) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 134153572876356) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671480971) (lf 954870334929666092) (lf 10671480971) (lf 10671480971)) (node (lf 167129056116752) (lf 7822257251347178405932) (lf 167129056116752) (lf 167129056116752)) (node (lf 729171) (lf 8560027917512914272268) (lf 729171) (lf 729171)) (lf 2039929)) (node (node (lf 2080563207) (lf 83572547584016) (lf 2080563207) (lf 2080563207)) (node (lf 1531963) (lf 9150593976835685220424) (lf 1531963) (lf 1531963)) (node (lf 2056403) (lf 91269397528596) (lf 2056403) (lf 2056403)) (lf 3375389)) (node (node (lf 10805780625) (lf 7600869289869380583448) (lf 10805780625) (lf 10805780625)) (node (lf 565315) (lf 114359947386960) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 127554355527716) (lf 7852564517) (lf 7852564517)) (lf 3457357)))) (node (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 99517145063557) (lf 136349643374616) (lf 99517145063557) (lf 99517145063557)) (node (lf 6912860231) (lf 1826864) (lf 6912860231) (lf 6912860231)) (node (lf 15638257831) (lf 8781496947082539794470) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 10200834072) (lf 2885787659) (lf 2885787659)) (node (lf 33538393350181) (lf 9371846796239801221150) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125265038) (lf 91268592222216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 15906709713)) (node (node (lf 88520417992841) (lf 1008913531129298998) (lf 88520417992841) (lf 88520417992841)) (node (lf 33538661834789) (lf 9371846808334429126708) (lf 33538661834789) (lf 33538661834789)) (node (lf 1826967) (lf 107761535320076) (lf 1826967) (lf 1826967)) (lf 8523833455)) (node (node (lf 88520954912905) (lf 756683907336044560) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 630578720192692232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 9002893894868871446548) (lf 1827023) (lf 1827023)) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 11543085084) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035269) (lf 14161526846) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241449) (lf 12751192112) (lf 15638241449) (lf 15638241449))) (node (node (lf 24740957921293) (lf 116559171977244) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460010125) (lf 8264961092519480180776) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206735) (lf 8781496930589865377800) (lf 15101206735) (lf 15101206735)) (lf 66528305913909)) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 9371846809433940754486) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272277) (lf 9003074034455920082956) (lf 15101272277) (lf 15101272277)) (lf 3252619)) (node (node (lf 12550627475) (lf 9371783738148436525072) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672799) (lf 1044957718492545036) (lf 69823216672799) (lf 69823216672799)) (node (lf 876647) (lf 11946688562) (lf 876647) (lf 876647)) (lf 3277107))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 92919941079177) (lf 123151745384476) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278987) (lf 1044951124644003900) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 114361155321906) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 16040583335) (lf 116559507521576) (lf 16040583335) (lf 16040583335)) (node (lf 102762974726248130400632900) (lf 765699906978791436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986896951)) (node (node (lf 117108257235077) (lf 15033983072) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578646) (lf 8265069188806141919290) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007691) (lf 87970862727188) (lf 1007691) (lf 1007691)) (lf 3375377)) (node (node (lf 105014166282391) (lf 6346391613663047041048) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866527) (lf 14161182740) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990819) (lf 7010528450110397169700) (lf 1990819) (lf 1990819)) (lf 3195205))) (node (node (node (lf 110510650499207) (lf 1008913528579162128) (lf 110510650499207) (lf 110510650499207)) (node (lf 12550758539) (lf 7379472335485979164702) (lf 12550758539) (lf 12550758539)) (node (lf 61028331806791) (lf 76974940848136) (lf 61028331806791) (lf 61028331806791)) (node (lf 1648378493627318350) (lf 8781532987974186729532) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1187857) (lf 878304193998700596) (lf 1187857) (lf 1187857)) (node (lf 32439284441139) (lf 954857684640301100) (lf 32439284441139) (lf 32439284441139)) (node (lf 680007) (lf 765688905688498188) (lf 680007) (lf 680007)) (lf 136905641238745)) (node (node (lf 10268893319) (lf 837748699420655632) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 13825065036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056347) (lf 8707628896098669903892) (lf 2056347) (lf 2056347)) (lf 3490077)) (node (node (lf 1008894837821472912) (lf 100065759117336) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 14161313828) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 7674692301558441803812) (lf 15638241477) (lf 15638241477)) (lf 3457359))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 109961363914776) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 1062965521542905892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 11140464678) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187435657) (lf 734173610880778264) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 98966650126366) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 6936615357632695353352) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911055) (lf 9003074060844199149628) (lf 16040911055) (lf 16040911055))) (node (node (lf 44531361898505) (lf 1116991674574110772) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816619602099) (lf 116559775957036) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038938879508502) (lf 9395634188) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905708339416)) (node (node (lf 12282224791) (lf 9663905808) (lf 12282224791) (lf 12282224791)) (node (lf 105016045559979) (lf 116562057658446) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321693) (lf 1062930883168043028) (lf 6510321693) (lf 6510321693)) (lf 3473695))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855906) (lf 1008893184392282140) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 129756532932656) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 97867943788586) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403029131) (lf 107212987154460) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416781) (lf 123155906297886) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523155985) (lf 846751500763267080) (lf 44535523155985) (lf 44535523155985)) (lf 15973810384)) (node (node (lf 114909770817677) (lf 900827140340645946) (lf 114909770817677) (lf 114909770817677)) (node (lf 64324987412501) (lf 9371873829932193398836) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 134149814779916) (lf 1777753) (lf 1777753)) (lf 140204578889919)) (node (node (lf 972861642219094152) (lf 7379472327789397770256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33538661785629) (lf 950367282642059272) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890961569) (lf 846766900637040676) (lf 123709890961569) (lf 123709890961569)) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 1116992771199516700) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 14966980688) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638012073) (lf 855787287454646320) (lf 15638012073) (lf 15638012073))) (node (node (lf 81000834017446539126980612) (lf 139651063988252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877763674276) (lf 900812289551695912) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027399313) (lf 6936615359831718608908) (lf 14027399313) (lf 14027399313)) (lf 136905641205941)) (node (node (lf 15944596496389) (lf 1335372) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322458773) (lf 123157516910646) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950553) (lf 6936741461720796839950) (lf 16711950553) (lf 16711950553)) (lf 3547567)) (node (node (lf 10478164980977407000588) (lf 1143993478645645328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325179) (lf 122605076348942) (lf 17114325179) (lf 17114325179)) (node (lf 1990885) (lf 15570567272) (lf 1990885) (lf 1990885)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 127554691580068) (lf 14227767324) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928820162629) (lf 1062972120357503038) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 127555966140476) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365067) (lf 878300894658461736) (lf 87420906365067) (lf 87420906365067)) (node (lf 130853293572238) (lf 139649252048936) (lf 130853293572238) (lf 130853293572238)) (node (lf 134705007206549) (lf 936836692819181580) (lf 134705007206549) (lf 134705007206549)) (lf 16712130791)) (node (node (lf 954862087250813074) (lf 17046986878) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015642841239) (lf 9371954898024021098554) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810635) (lf 936836693356052500) (lf 1810635) (lf 1810635)) (lf 3227925)) (node (node (lf 8191210140077751713934) (lf 6715371531134182948888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12752224416) (lf 1062972117538930708) (lf 12752224416) (lf 12752224416)) (node (lf 7852597349) (lf 1044925280483147812) (lf 7852597349) (lf 7852597349)) (lf 3408201)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 113259898847256) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276696404162) (lf 14966636582) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449944167) (lf 104464745218086) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 878301993096364056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 100066161770526) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858300615) (lf 10738532360) (lf 114912858300615) (lf 114912858300615)) (lf 1958095)) (node (node (lf 44533509398541) (lf 13087703092) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213631667) (lf 7600878312461798129716) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023641) (lf 936825693676109836) (lf 2023641) (lf 2023641)) (lf 17114816755)) (node (node (lf 1261021641035644936) (lf 6641539514444890226704) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015911211163) (lf 9150593983432754987092) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 103364025614356) (lf 15101305045) (lf 15101305045)) (lf 3195173))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 11274616860) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 950362887414054962) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757233557544) (lf 7231970447087142141994) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11476787339) (lf 107214463729692) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723149) (lf 810740297004122152) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750395977) (lf 127552476479496) (lf 53331750395977) (lf 53331750395977)) (lf 16846332147)) (node (node (lf 936836693155233932) (lf 13087752250) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64324987297813) (lf 136351522422836) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 8707709956493916209164) (lf 5973385241) (lf 5973385241)) (lf 1148553160883421374)) (node (node (lf 2080612379) (lf 6863008529720864587792) (lf 2080612379) (lf 2080612379)) (node (lf 103916399665325) (lf 1004384090159480844) (lf 103916399665325) (lf 103916399665325)) (node (lf 8302034753247350751392) (lf 93469226172458) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3244337))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 1116994970222805020) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 15839518828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 1062952873400696880) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743109) (lf 878301993499017246) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819194023) (lf 927833887450169384) (lf 12819194023) (lf 12819194023)) (node (lf 679955) (lf 666609713886167052) (lf 679955) (lf 679955)) (lf 1117027414004498612)) (node (node (lf 46731190509573) (lf 14227767331) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098977826827436180) (lf 7600959380553625829434) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711884953) (lf 104463134605326) (lf 16711884953) (lf 16711884953)) (lf 3178765)) (node (node (lf 10478164998020038557708) (lf 9371954874934276915216) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564831) (lf 1004407180038225934) (lf 1564831) (lf 1564831)) (node (lf 1990887) (lf 1098981673909780540) (lf 1990887) (lf 1990887)) (lf 3440955))) (node (node (node (lf 22541666230281) (lf 3277185) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 17046683676) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1062977070374420584) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1639370194860933164) (lf 127556100358206) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10671497359) (lf 13087604776) (lf 10671497359) (lf 10671497359)) (node (lf 1369121227708629008) (lf 6863008545114027376684) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9003002018649834406036) (lf 90169349013516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783975)) (node (node (lf 2080579607) (lf 6346364587667236257808) (lf 2080579607) (lf 2080579607)) (node (lf 1107989974220161174) (lf 113263120072776) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056415) (lf 7010501419716539875348) (lf 2056415) (lf 2056415)) (lf 3424537)) (node (node (lf 10805829777) (lf 8264916047727113371672) (lf 10805829777) (lf 10805829777)) (node (lf 1556640) (lf 1728672) (lf 1556640) (lf 1556640)) (node (lf 7315693637) (lf 103365099356196) (lf 7315693637) (lf 7315693637)) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 116558433779736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026937276495052932) (lf 14966669354) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 7674692302657953431590) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454317793767399556) (lf 107212584878104) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 33538124898317) (lf 102265185058846) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092566125297862) (lf 738665108900970504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040960233)) (node (node (lf 79724190736521) (lf 107214598144054) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061900174174208146) (lf 102266661453876) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728663) (lf 97865930522636) (lf 1728663) (lf 1728663)) (lf 16846250171)) (node (node (lf 1261056275853246472) (lf 6641584550441164013584) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9224227824150620029082) (lf 136354475212896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1040479) (lf 8707709960891962720276) (lf 1040479) (lf 1040479)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (node (lf 11342766215) (lf 94563100622876) (lf 11342766215) (lf 11342766215)) (node (lf 99135754527527676485877768) (lf 14161510460) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915945) (lf 8781496949281563050026) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7453250302387237781643) (lf 107214866432028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 7379517376979811090472) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573321) (lf 7674692286165279014920) (lf 123709085573321) (lf 123709085573321)) (lf 2007157)) (node (node (lf 82814444134824463330082835) (lf 954873083104755784) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915996995733) (lf 102266795671606) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901705) (lf 8707718963693170966540) (lf 8120901705) (lf 8120901705)) (lf 3187075)) (node (node (lf 10671579283) (lf 9371765723749927010320) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148511) (lf 950362884863918092) (lf 34638576148511) (lf 34638576148511)) (node (lf 843877) (lf 103364830920752) (lf 843877) (lf 843877)) (lf 3162419))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128485) (lf 1117002666804314140) (lf 57727649128485) (lf 57727649128485)) (node (lf 5167996939) (lf 16376389748) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 1099008059235991600) (lf 16040960235) (lf 16040960235))) (node (node (lf 94567664820362) (lf 927831144039825438) (lf 94567664820362) (lf 94567664820362)) (node (lf 16040583339) (lf 9150512894450206359592) (lf 16040583339) (lf 16040583339)) (node (lf 1728659) (lf 7674512144379207122956) (lf 1728659) (lf 1728659)) (lf 2023543)) (node (node (lf 117108257235091) (lf 1144030866671910996) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258023) (lf 1008908577555447866) (lf 65424633258023) (lf 65424633258023)) (node (lf 761883) (lf 8707709957593427836942) (lf 761883) (lf 761883)) (lf 3326221)) (node (node (lf 10551960982613777399822) (lf 83567984214040) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911309471) (lf 950349691261059092) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925315) (lf 765702099828031524) (lf 1925315) (lf 1925315)) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 878301992559493136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550774955) (lf 7600815249972386922526) (lf 12550774955) (lf 12550774955)) (node (lf 44535523139655) (lf 5460866824533992112136) (lf 44535523139655) (lf 44535523139655)) (node (lf 130307833233580) (lf 134156257230956) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671480967) (lf 11544059948) (lf 10671480967) (lf 10671480967)) (node (lf 167129056083984) (lf 102266124582956) (lf 167129056083984) (lf 167129056083984)) (node (lf 729159) (lf 8707601870102859120652) (lf 729159) (lf 729159)) (lf 8121131113)) (node (node (lf 3691241495) (lf 9371630615761105649680) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399019) (lf 123158724870216) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728667) (lf 6936723450620822208532) (lf 1728667) (lf 1728667)) (lf 3391773)) (node (node (lf 123705863905425) (lf 98966247473176) (lf 123705863905425) (lf 123705863905425)) (node (lf 1614019) (lf 130856044986478) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 129753378816036) (lf 6778560549) (lf 6778560549)) (lf 3359055)))) (node (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 125906229469349) (lf 139648178307096) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893181639) (lf 116011093688368) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 11408900138) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 10939990040) (lf 5033271307) (lf 5033271307)) (node (lf 26941055082509) (lf 10603823134) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092016033906830) (lf 6936723444023752441864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 130857723298000)) (node (node (lf 114908697059465) (lf 1116992774085738550) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538661834773) (lf 1008905279020564532) (lf 33538661834773) (lf 33538661834773)) (node (lf 2023623) (lf 114358605185036) (lf 2023623) (lf 2023623)) (lf 8523800639)) (node (node (lf 119307817394313) (lf 7600815242275805528080) (lf 119307817394313) (lf 119307817394313)) (node (lf 1548349) (lf 1004379691844468744) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 765702107344224292) (lf 2089183) (lf 2089183)) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 12282290311) (lf 1144008871808172060) (lf 12282290311) (lf 12282290311)) (node (lf 114912455598217) (lf 14966833214) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 13959299120) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42333143965709) (lf 116561319460892) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884133) (lf 100066832859176) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085573265) (lf 7231979435594699227144) (lf 123709085573265) (lf 123709085573265)) (lf 136905641320661)) (node (node (lf 12013756563) (lf 1144024267454660680) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573461) (lf 12214435894) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564368585) (lf 87970460073998) (lf 14564368585) (lf 14564368585)) (lf 3285391)) (node (node (lf 12550627467) (lf 109960827043856) (lf 12550627467) (lf 12550627467)) (node (lf 1432213954964701238) (lf 1062965519932293132) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 942187) (lf 846774597218435122) (lf 942187) (lf 942187)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 136347495530524) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 1044957721713770556) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 129754318340146) (lf 16846282987) (lf 16846282987))) (node (node (lf 17043571204107) (lf 1116982328389730334) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040386703) (lf 9371900844932887904296) (lf 16040386703) (lf 16040386703)) (node (lf 102762089264516544363790356) (lf 87970325856268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523800631)) (node (node (lf 117110136316053) (lf 16643981347) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512780695877238806) (lf 113262180548666) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 614427) (lf 801728704534691860) (lf 614427) (lf 614427)) (lf 3408145)) (node (node (lf 8191075032088930599054) (lf 6641539518842936737816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292319) (lf 14966489108) (lf 12819292319) (lf 12819292319)) (node (lf 1597603) (lf 8707628904894762926116) (lf 1597603) (lf 1597603)) (lf 3227973))) (node (node (node (lf 84122371432581) (lf 10939924496) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772115115) (lf 774706002426953758) (lf 15772115115) (lf 15772115115)) (node (lf 44535523106831) (lf 6936606350433440595976) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718443) (lf 8781587031169715273788) (lf 17114718443) (lf 17114718443))) (node (node (lf 9346855575561) (lf 900827139937992756) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439150206995) (lf 11543347244) (lf 32439150206995) (lf 32439150206995)) (node (lf 679959) (lf 93467883945996) (lf 679959) (lf 679959)) (lf 1121531563521933528)) (node (node (lf 12282175639) (lf 900799095143366672) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 14227767372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956932425629850) (lf 9002776801278559600660) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522845)) (node (node (lf 303139) (lf 102264782405656) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 14966620196) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 8560136017098110894116) (lf 15638241445) (lf 15638241445)) (lf 3539279))))) (node (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 9371846792941266337816) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 1071979317867429924) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 846767993437683750) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261177481) (lf 878288798956634136) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131685) (lf 9371756724247253647390) (lf 26941055131685) (lf 26941055131685)) (node (lf 100948774286038799349235726) (lf 81372987424776) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1958119)) (node (node (lf 44533509398543) (lf 1116999922052169780) (lf 44533509398543) (lf 44533509398543)) (node (lf 100617462112403) (lf 123156845821996) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777875) (lf 846753699786522636) (lf 1777875) (lf 1777875)) (lf 136905574121688)) (node (node (lf 12282159239) (lf 1143993478645252112) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 123159127523406) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820749) (lf 1071938082557001748) (lf 6241820749) (lf 6241820749)) (lf 3490079))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 8412490009117514285188) (lf 1116979577059786780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 130856849883184) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004648) (lf 103365502009386) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11476770955) (lf 94568939094044) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 136350046027806) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412361) (lf 103363220307976) (lf 53331750412361) (lf 53331750412361)) (lf 15839592656)) (node (node (lf 114909770817673) (lf 107214866579514) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538661720085) (lf 116560312827956) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288981) (lf 7231970430594467725324) (lf 6510288981) (lf 6510288981)) (lf 1148555360443678942)) (node (node (lf 972865490711134344) (lf 94567664025616) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11658617006051033448476) (lf 1044957718224109576) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123709890896033) (lf 1062939682751217700) (lf 123709890896033) (lf 123709890896033)) (lf 3326251))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 12214255644) (lf 26940786663461) (lf 26940786663461)) (node (lf 7969930299079227113608) (lf 15570985064) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835670185) (lf 882808885621522480) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 81000834017453136196747268) (lf 810737553727979550) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062944631225090188) (lf 7600959370658021179432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206673) (lf 7674485122781442850828) (lf 15101206673) (lf 15101206673)) (lf 136905641074869)) (node (node (lf 29139004497941) (lf 1597516) (lf 29139004497941) (lf 29139004497941)) (node (lf 846776247694688404) (lf 9371954895824997842998) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101272217) (lf 846754799298150414) (lf 15101272217) (lf 15101272217)) (lf 3178761)) (node (node (lf 10478164998020038606868) (lf 113259361976336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564855) (lf 950357387439915022) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 16375873652) (lf 1876163) (lf 1876163)) (lf 3506487))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044928033423917192) (lf 15033171996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 1062972120760156228) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 129754989428796) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956875) (lf 878304193193394216) (lf 9731956875) (lf 9731956875)) (node (lf 130854635782286) (lf 7600869300864496861228) (lf 130854635782286) (lf 130854635782286)) (node (lf 134704470204565) (lf 1062937482385784844) (lf 134704470204565) (lf 134704470204565)) (lf 16712130743)) (node (node (lf 954862087049461892) (lf 17047249022) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322675) (lf 136351925076026) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056413) (lf 6272631656766815633428) (lf 2056413) (lf 2056413)) (lf 3326229)) (node (node (lf 88521357598865) (lf 7600815246673852039192) (lf 88521357598865) (lf 88521357598865)) (node (lf 1556668) (lf 1071972719723921428) (lf 1556668) (lf 1556668)) (node (lf 7047258181) (lf 1062939679261065252) (lf 7047258181) (lf 7047258181)) (lf 3424585)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 9371873814539030609944) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954873085387358340) (lf 950373881725190182) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 114360350015526) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454313395251101828) (lf 878304192119652376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538124898341) (lf 7822257243650597011486) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967755) (lf 846764700003172360) (lf 131405666967755) (lf 131405666967755)) (lf 140203773485263)) (node (node (lf 44533509398537) (lf 1144021519816441908) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945163411) (lf 8264961099116549947444) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777815) (lf 1044912086343614476) (lf 1777815) (lf 1777815)) (lf 17114816747)) (node (node (lf 10330573011789929414664) (lf 7379409277394614468624) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528610987) (lf 123159530176596) (lf 138001528610987) (lf 138001528610987)) (node (lf 15034196180) (lf 127553281785876) (lf 15034196180) (lf 15034196180)) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192706764834) (lf 819749693805658140) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729259970569) (lf 855781791305809970) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 7674692304856976687146) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624270987) (lf 100066497314844) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059301) (lf 7600869298665473605672) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388905489) (lf 129751499767816) (lf 44535388905489) (lf 44535388905489)) (lf 16443662515)) (node (node (lf 936836693155233928) (lf 109964249628744) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11363716799950764785684) (lf 139650057355316) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510288969) (lf 8781496932788888633356) (lf 6510288969) (lf 6510288969)) (lf 8523817057)) (node (node (lf 3959660571) (lf 7379517363785671557136) (lf 3959660571) (lf 3959660571)) (node (lf 12685058221) (lf 1004392886252634124) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976714764448) (lf 11409817642) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260721))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 12482723868) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 15973638254) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 1071960072789655600) (lf 7315742763) (lf 7315742763))) (node (node (lf 774698310208405636) (lf 900809546275553310) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11476983951) (lf 1116985074618302504) (lf 11476983951) (lf 11476983951)) (node (lf 1745107) (lf 81373255860236) (lf 1745107) (lf 1745107)) (lf 1117027414004367540)) (node (node (lf 46732801187861) (lf 14228414548) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319459988) (lf 8265042167208377647162) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761939) (lf 7231970431693979353102) (lf 761939) (lf 761939)) (lf 3195149)) (node (node (lf 1302559) (lf 136349106503696) (lf 1302559) (lf 1302559)) (node (lf 2089151) (lf 1004417075643023374) (lf 2089151) (lf 2089151)) (node (lf 1892547) (lf 936856485370658884) (lf 1892547) (lf 1892547)) (lf 3506491))) (node (node (node (lf 40133852274697) (lf 878285499884830736) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994520700901422022666) (lf 6641584558137745408030) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100344237589254090412032012) (lf 1071986468652433516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 129755123646526) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113810124972175) (lf 1144021519011135528) (lf 113810124972175) (lf 113810124972175)) (node (lf 167129056116776) (lf 7822239236948668891180) (lf 167129056116776) (lf 167129056116776)) (node (lf 9002984002601856041108) (lf 6936714439023520940044) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783927)) (node (node (lf 3691192343) (lf 6862873421732043227152) (lf 3691192343) (lf 3691192343)) (node (lf 1107986125593821334) (lf 9371873840927309676616) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826971) (lf 8707601874500905631764) (lf 1826971) (lf 1826971)) (lf 3473689)) (node (node (lf 123705863954577) (lf 94568200896536) (lf 123705863954577) (lf 123705863954577)) (node (lf 1540256) (lf 1826976) (lf 1540256) (lf 1540256)) (node (lf 7315693605) (lf 104464611000356) (lf 7315693605) (lf 7315693605)) (lf 3375437)))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 9150593950447406153752) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1004410480452206634) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 8560136018197622521894) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 927831143637172248) (lf 1138699) (lf 1138699)) (node (lf 59927477723179) (lf 9150485867354883948574) (lf 59927477723179) (lf 59927477723179)) (node (lf 8191291231262545068174) (lf 90169080578056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16040960209)) (node (node (lf 88520417992845) (lf 954870335600754742) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929061901273685835922) (lf 8265042163909842763828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827015) (lf 103363488743436) (lf 1827015) (lf 1827015)) (lf 1144052310303654074)) (node (node (lf 88520954929301) (lf 6715371526736136437776) (lf 88520954929301) (lf 88520954929301)) (node (lf 9224227824150619963546) (lf 139653010145376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778271) (lf 8781496937186935144468) (lf 778271) (lf 778271)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 15503532199) (lf 927836086473162780) (lf 15503532199) (lf 15503532199)) (node (lf 99135754527527676485861384) (lf 14966816828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16712016101) (lf 11945787440) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 109964249595932) (lf 1155085) (lf 1155085)) (node (lf 130304812884139) (lf 819747496258879528) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027448521) (lf 8560136001704948105224) (lf 14027448521) (lf 14027448521)) (lf 66528306159701)) (node (node (lf 10134659219) (lf 954873085252239432) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460787) (lf 7600959378354602573878) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973286937) (lf 7674728317161321299980) (lf 5973286937) (lf 5973286937)) (lf 3219847)) (node (node (lf 10671579275) (lf 8264979093723850162192) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705591) (lf 855760900584882188) (lf 69823216705591) (lf 69823216705591)) (node (lf 876645) (lf 104464342564912) (lf 876645) (lf 876645)) (lf 3195187))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 57727112224777) (lf 13422362652) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181295691) (lf 950367286131720252) (lf 7181295691) (lf 7181295691)) (node (lf 16846266603) (lf 103366038880306) (lf 16846266603) (lf 16846266603))) (node (node (lf 94567463469188) (lf 954870333990141982) (lf 94567463469188) (lf 94567463469188)) (node (lf 16040419471) (lf 113260972589096) (lf 16040419471) (lf 16040419471)) (node (lf 1744981) (lf 8707529812508821061644) (lf 1744981) (lf 1744981)) (lf 8523817079)) (node (node (lf 117110136283283) (lf 1117015863829921888) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437260579116744491030) (lf 12482871354) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 680011) (lf 8781496933888400261134) (lf 680011) (lf 680011)) (lf 3211535)) (node (node (lf 10551960982613777367054) (lf 10200776728) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866551) (lf 1004396185324437524) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925283) (lf 93469494558756) (lf 1925283) (lf 1925283)) (lf 3547567))) (node (node (node (lf 84122371432583) (lf 900827137522073616) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234443) (lf 8264898036627138740254) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806795) (lf 720652915320127496) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 8560172059089269456956) (lf 1957999) (lf 1957999))) (node (node (lf 13892837519) (lf 13087637548) (lf 13892837519) (lf 13892837519)) (node (lf 1369121227708629008) (lf 7600959372857044434988) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 974937) (lf 91268860657676) (lf 974937) (lf 974937)) (lf 13872496543863466164312)) (node (node (lf 10268893331) (lf 711647907975233552) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 136352864600136) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056395) (lf 765693303735009300) (lf 2056395) (lf 2056395)) (lf 3440925)) (node (node (lf 15100813465) (lf 7379517368183718068248) (lf 15100813465) (lf 15100813465)) (node (lf 1630403) (lf 1004393987374891044) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 134151425392676) (lf 15906709733) (lf 15906709733)) (lf 3408207)))) (node (node (node (node (lf 1335443) (lf 3539291) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 774706000279355420) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893165191) (lf 122608163455024) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 846770192460939306) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 10201096216) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416805) (lf 1144001175227039774) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 93467615510536) (lf 1712209) (lf 1712209)) (lf 15973843176)) (node (node (lf 114909770817679) (lf 12215148598) (lf 114909770817679) (lf 114909770817679)) (node (lf 64325524299827) (lf 12080218164) (lf 64325524299827) (lf 64325524299827)) (node (lf 1630359) (lf 127552744914956) (lf 1630359) (lf 1630359)) (lf 8523735103)) (node (node (lf 720660063086346376) (lf 8264898028930557345808) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33539064504365) (lf 14161084424) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826975) (lf 90170691289124) (lf 1826975) (lf 1826975)) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 12080021532) (lf 15503646887) (lf 15503646887)) (node (lf 128106595131529) (lf 14161576004) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 15570108464) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42334217707533) (lf 136350381572124) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739076749) (lf 9371765736944066543656) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448465) (lf 720654015100207116) (lf 14027448465) (lf 14027448465)) (lf 136905641320629)) (node (node (lf 1220629) (lf 1144024269602144328) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 1144014369366573110) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885013) (lf 738668407435853838) (lf 16711885013) (lf 16711885013)) (lf 3293443)) (node (node (lf 837756402512576650) (lf 9371846788543219826704) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819325111) (lf 1099000914021089292) (lf 12819325111) (lf 12819325111)) (node (lf 106994141370981130044981282) (lf 1098976176351641650) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506485))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 622620) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053955576127045770) (lf 1062965523153518652) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 134152364916786) (lf 16040943819) (lf 16040943819))) (node (node (lf 17043571204103) (lf 10940039198) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040583311) (lf 123156577386536) (lf 16040583311) (lf 16040583311)) (node (lf 102762974726248130400632852) (lf 10738565132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986798647)) (node (node (lf 117110136283269) (lf 16644333688) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503480342) (lf 116560715481146) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608356753915930) (lf 10738630676) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457297)) (node (node (lf 8191210140627843104918) (lf 7379409281792660979736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833759) (lf 950362885400789012) (lf 140200551833759) (lf 140200551833759)) (node (lf 8929278100447367282850) (lf 11006246948) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509))) (node (node (node (lf 92918464454789) (lf 13087408144) (lf 92918464454789) (lf 92918464454789)) (node (lf 15771984011) (lf 94568603549726) (lf 15771984011) (lf 15771984011)) (node (lf 61028331806735) (lf 7674476113383164837896) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943823) (lf 8707908141265799938108) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175854093) (lf 107214463926324) (lf 26939175854093) (lf 26939175854093)) (node (lf 32439284424723) (lf 1144008871808434220) (lf 32439284424723) (lf 32439284424723)) (node (lf 778311) (lf 6936741460621285212172) (lf 778311) (lf 778311)) (lf 136905708437736)) (node (node (lf 10671546515) (lf 79169937702928) (lf 10671546515) (lf 10671546515)) (node (lf 94905178115550791936065562) (lf 15033172044) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810525) (lf 9932505108) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 319523) (lf 9371783742546483036184) (lf 319523) (lf 319523)) (node (lf 55531042054213) (lf 950362886474530852) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443613413) (lf 8707709969688055742500) (lf 16443613413) (lf 16443613413)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p30476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c1134fdb810a067a7bdc41d1ef53f662a58085026204bc05180d7008a0104223851f03411d763ba875c900f20ac40347618fae1d823fac85f0fe906560398ca8831b065427c818c9f5316640f58fa89fab16747ea4fd7899614ac0a786bb0b12137a7eac68b0e553f4e28785210e013f46372862f0df93f3e2e780229f3f14b47cf40e582f2167c0f381dd034e068c07281531f6d3f360a481c69d533db40c8476d8b1602f43b68ea903893f2e0af815700453f262cf8185037207927e3c1af0742051c0e34fc5817a07127e1c77303910dae0a785890d763cd21b4c3690a420daa7e0c17d0a82068a7dfc5670ad20e527dec5991f513d662b485611eb13eee0428eb09f7316647cd4fb780fa01dc0114fb583623ece1ad8fb186f61f0e3e18faf90b61f2a7d6c4cb07fa136a7d5c03901a51f0642f87c09f53151c2d746918d223e9a405c85f101614127d3c6e90dda177a7d2c2f906b53e8e2cc84c10a8616aa3fdc84f0ff53e8603781929f3f05240c84f9d8db23a3a7cdc4c70b613e6617d83929f2b1c4c7ca4f9789a615f27cac3d3072a0e5c1868f489f2712fc24d4f918dce1c027c7c501031d3e36037818e9f1717f41124e918b3e3a427c4c52f0966168a7c3c5190a423a461e18e909f0b19dc1734f01899e3c023c4c7d70f113e0e3c1835b0f8b21543e24f81904e3dfe42a876c9efb1b9437085de973702f429b806f08322e6c0c985050ed2217c4054f7b8d1212527bcc59d07a2077c2bd87289eb705bc1da8f768eff3d6c3bf4f778a6616440d88f6903a53dd6387870d0bbd3dce02081610032035a7b8c591095a168a276c4cf09d913a626784e89edf071c7b6c7750ed53dae0d6816d1e4e074a7b4ce9b032102562ce83e10d161cb2049c093000e0252797c6371e5d3d9e31187049ecb1afc36285de9ec7052479ac4cb1e693d861e883e88cfb19f47afc6830bbd3d762a681a29eb7217c4114f59830a077a7abc54d1e5906de0db80e503b93cf629684cb1e793d563738f538a923d46320870490bb217c42e4f4f81fa07127a6c6e7030a3d2e182836c9e9309f42ef4f1f8c821a921ebc3d71e3d3d1e05e806f18ed3d1626085b29e8710dc400c8011e83216c3f24f318a9a3cc2401c85510053cfe19b836c90c3216c4304f3d89be064479dc80110b61daa79cc7110dc616741e287289e6f200442d87809e6b137c799c80310aa1ddc0e34f3183d205e40d14f2f8dc6167431785df0e1e19f43934f2d82fa068a795c4cf0d86197c2ef478790561e1a794cea5038d1dd642d87749e4f071c792c77f10be1dca761c5991d853c8e3718f218d8e1e5629f87008e8f14cc2d14213836e077a01bc0370425188603a879510ae1d1a30fc6210c3e148a78fc7111e3b1bbc3944065840e18840324f1b8bee19d278cc04101ad3c5e05380ce8ee31dc43c5479f8f3e21643d582f29e2b1e3442c87ab05e13c4e32d80a705720a0a423c8470f193c462ff867481b302c42be40d581aa002406c4f0f8a9a0692786c6b10e013c2e235866e9e0b082c7824f098c0a1b32783c6511e0516a6285850d0b513c1609d833d1d953c0e04f82709e0316342764eff8a92191c38147df90421f7a77ec7990f1510161f984d908093bee3c6884705dd3be6326866c9def026407f80c29d6b14f429148398ce2177a032c06504851c1e0248eb48dff1bfc2868706837b214441c41bb837a06ec0114ef584020dd41d3474f90b21d3a779c7a10e763b02778c0ff05d91cde02180d68cd71cdc420866a908721444214eef9db20bd2203c3f30be213642034eed840a011c19f822a9dd70a1433a47b5814e035a3b8c8570f691d163a287709dd30194291441587ea1052773c66d05de211c4204ee58c063b8e32d86749dc3081402182bb04451e7632782010f393b7e3a7884790b21eaa3cec09b08d619bc39ac83f0e6a1e7413847438e86211a3ccc8570f291cee39d8798906b16fc3a188349dbb1e7439a87a905dd3b6e1778ed98f2a215c3d44ed7840a181c357822b00160c4a3e8c7970f7721643cf473d8e7a1eea1d3c1c101360a541d3826f1da21f4276aced10e993b4e1fa804b0c121042768c8570f391ede3cb88590f6d20de3ca8735106e189a3a9c8210ea53b3e3a88ecd90a21f72765c6af06293b26102804b0c12089a3c7c8510f1d3b1e2f7803304293b1633280b3050520c639d88310b7d3b0e2c6853b0b593b06100805504613afe42f877e9ce714143c18855101d32c6658842f1ce53af6029860f04613aee35785f90d9532c637a8cb08b5316642d487270aee12523f4c84f0fd13ae62cc85450b5d1c562cd8ea08e271c5438985de9d6f3a4c0f2844f836e008a224c44f0a16112275ac3f509ce181420a465f8cbe19742be4eb38a960692758c54b034d3abe412862d90b62002315c62d0b6a18aa756c58909ba0714755c8031d5321543bb4ea78b0a07142d18ea58eea216c4124ea388a611ba392c59d0a461c942be4ea1883a126a74fc7110e553a760c98e9b8efe217c3b44e998a9a069a74bc787105621921c9c1af07420dea0d4c6650af9067e0d4850f033d0e461c9857b07213a56327866c9d2705fc0da81e49d2306e40ef4e8f85f60d6a746c51d0a1a241e044844a920b241c48285de9d1705d40e940a9814a02a42be4e8982760c4a743c1fd0425) (ReplayFast.packedGroup 6 0x3aec1a750b38a42069a858c7fb105142be0bc81a6a15742ac26f50ad89ba42ae31690a9904a168a853c501090d42961da81b1206d428e2ae81d09d6f14ec75b50a180ba099284fc543098216ca84ec77503893e067c0902aa137147424e507d817a41f284cc16f1f3d3d0e1fe85871e86137284bc3b9200942560228410a12705b4070818f21233dfc835508f8146034a846c52103bd422e32186fe9f1f10640708f8f20d540fe81f84de9f1f1f5c21a4437886e10d426c8f8ea113150c2d7508788661f5c835485782da038442b508587b64202841c08d00260582840c7110e5141fe3fd87849fbf1ad47ef507d8b161dd43f881c50aba11ba83dc041019d41e679d818ca07b0f7481e50778a0a1fa421a50758bbe41ce22d867f092941c600c8160a0df10dc400c80109b541b63f6906b8f061fe442b50699f4e1c9a249c65f0926117a833c16f0325419620c8486a0c700fc20750618146035a42dc18710b5417e0b681ad03a141764118ebf03a1416e79281d0a0b30d04135505787fa137423690558fe62012805c58707fa402c26e50538fda218c39050518f2620743134f358c0a1042369c62d0fae3dfc26f818f0d6a140479a46cf8da61714367504f8a8a16ca826c55d090d412e4008432a0931e3c743504789e23b4c1a74f6b8b1605247cf83fd1ed541163778728a087150c2d550418bf6104281fcf3b031d40f61198370a077163429d85aaa073012c304822aa05f114c242502b8b0a40d280ec30506d13e4e28e87049f1301242084f7b8d8e1bfa7b5cf3b09b93d8e11983689e6b40bc21a4f2b8cd21a7a781c5fb08193b1e39c87509d7b10742224eb78b1a16ba756c03b007e13aa753c18710db017c291485f808e13ba42dc1810045216635e8f2a90af164c81548558b123cd2429c5971ed521462c48f62874f08041d3484f8b3e3ada426c4cb1d59212e2c88ea68f3b0a643ce432b86564072424c4b71ef521062cd8f92907b16447c440378bea00da419c1ff1e0520be1288ebc905707f476341d58b2e0752180c20306010c0e1018302846307fc118422f83fe08ba138c20104e109be100826e84e70804139440387e6100a108c1fd042108560fe8214890f164c24344df8996137a26dc4cb09b507662cb81d883a3165c0e841d78b2e075a390c5950e41122e2c9848a890b164c24244898b261222107c1fd041d204e41588128ec720ac3b1477b90561dea39cc8510e711d9642887648e9321443a447db90b21f6a3c6c8590f19208642c88408fe7213c3f9475f909e1d7a3f6c8550fd904d642a813490232154429480f90b6203a3f8c85b0fe11ef642d87bc8fab217c40847c990be1f2222cc7d508b1207e3ea884c903b1f5441e47e18faa1f823acc8210eb11d2e410874a9037212c43645bf90ae16fa40cc85710911f4e42b87d28b7f20bc2df4817906616fa2afc81f0abd205640d855e902720742af4811902e157a407c8190abd14164088504901b205428247ed901e14123b1c8130a091d06406850488b31fb422c41358ec604d2002c74100091ce639c80048e6b0a5c32782010e6a3a5281bc17503a7165c0e950358a66168e2c885a2a067006418a503182f2077a800c54d20013a8625b8ea08427167c1094fb983f23ee2203c035080d3c1e1008f069d97082c7654ed786763b5a74fc59d1d3d08ae102822a84530814114440d87ea1032209c3f508251ace26986b2844b08141124227840a089a111c2050445090e10382428b6316642d845af8b3216ba2d6c5990b5916ae2cc85aa89e3133c27844eb899e13aa277c4cf09dd117e1fc845e881f0fd4207441187ea104224bc59b092d16ce2cc85b288430fdc210428384120a0a24cc59b093112562cd84948937166c24d449d8b361272393c59d0e4d1cae2ce872a862b082c18a431784160c5a189c20b06250c4610583109d13082c7444e9982fa3a620f1c59f03c507762cf81dc83bf167c0ef41e18b3e0782394c59d0e511cb62ce872c9f930f547e44f1384123c4a762c2091d893a4e2cf8e92834305dc0d0502f8c461bfa341c70f0e1a1a0c7978f650dfd07962cf81e4a05b0ecc802502b83a21574243502982de1d1e299859103263e043a34f7782da3dda813c039011540960938092a04705bc1af50218b1a3e8a80fc59b083a148a80ec32d1bd9406e37187010e0a406635e8f2ea02f3ebc3c050158dc602520dbc59f036d404e1ea818506d93cf60b78f3c9e8b16642a48f4490871b8c38247dd90861f72808c6b50dfd3d0620c8ea308663d043f8500f82fa0692806c6e30e021c1435f8f2ea017200421850099ede0632803c1eb034540162cb816d03a53e2e2538ff08fcf08147c547d790aa1f9a3bec7d70ef9269603989a49d431a3475050038c461a923dcc8510f7121863bb8f7f03191f2e43087caa0031b9c3824fff8e160edc7cc4ffd817a33927cdc59903de3e6a78ec59f07be3c727fdc7f50fc53a862cf80f71d41137626584dc9ff302f40e44ff7828e162435d8f3c9feb16240a48f3c9fe701c40894ff1883210d27e2c58b1f893fbe2a687009e6b053c79a4fed8dc61c027f5c3fd08613fa60a781c69fbb0d247ee834a8e7f0014410873e9fcf17dc2ef4fe582da06427f1c085098a04ba7f0c06d03253a2e2cb83bb1d150f5e2ce83d69fbf132c09f84de9fbb)) (q (ReplayFast.packedGroup 6 0x1fc03c80229b43010c6e64d5d9f023e7a348c7290d221caa3edc4b321251d5e25b86890d4911f640e879280af05bc36c8581099614cc2c88149213206b43b4876b1efe3afc40587750c5a209c0e881c509ba444423e8057013200c4080842508ce038c20187db0ead35666ae8d5906420c746d24d5d9aba36f41938da0a32f405c1bd417f836a05fc0ef519587660faa8c9c31f06b545de26281308f8f0ed40ba917703621f1c3c381d8a3230304425483b8a4e16143c08ebf0eea18b441181c509ba119c2d147bf9fae053c1d082fb0f7d1d2e31480750e9620ea824c2f70bde41243d64ea9828e16147548fc6a31f00e4068518d817a0ff46694d61a2ee3584852518b84ea0e42869c54321a546262bb872a81db03b40f05187829214b40d68f689f630bec1da8fb122ed280e2958535140528860b7816d144146161e680ed03c5460e8c085af0a1a143c7bc51818ad2159c1e8908d07a21ca28bfc68b0d3d45f62a184c30b6541de2c9841920ed45ee0d69004a2f314e40379066a2ef05d48bb4d618f0e1f1a6accd61063635628bbc3b51f393da60ba8f69206d284620c8a108f7f1efc19751758f1e1d428b9cb690e5e2d8a8b6d16d22ea45cc70f82a719f545d6143829d053633fa8b9c28f0522341a8b6d16d1bc233ac14a8dd4a2db45b467482a11bb145c6143829f053638ca8b7c28f052639328b6c28b051233ba8b5c137031145a602391678c0e08aa30cc5310c3145960b68f69200945660248414a2af03c4097509380de1d1a829c41920a5284603790928c3314ac29c8a108c2f186430b8522971b455c24b4a13942614cc5c6515785be12526d4cda922ae0c7c8ac4dcd8c060afc1154dbf82de06426d4cdcd1b5236fa8b1cb9907762a9a8b0c3fd09b9457e35d89aaa2bb0384640515b93a21cbc4e54da9863636a28acc3291b41455e8ab8dbc8b6312ec2d8515786463692403c3c104ea0e5a3dfc8070f7d455635d8a149a7b05bc3e1c2fb076e1b747ff87c306b51eee3dd87aa990332fc64081091a79454e20e84b708991b4e3698b04a29b19047a986ff0a3a1b1422691270889451e0a381908da71b4c4f74fbf877e0ea41828fbe93171dd40e446d38da607c40fc898b147544f639086770d3d29ee0b68b030f063dfc7cf49a59ede063a4c5d14d227a262c53f852d228e06b40a48589134e2c2435d8aeb134a40143c0877522a607124d2c3b9225e2bd24c5c52d0292151489f86e70d6a3d4c38286230c862aac4d2898b14fa29ec03684af1e85269629681490b1205b47a789a5207d44f689e8a7ea2a702f457e514da29a2c2c8a8c6ef0796453e345872ca29b29fc8a68af121321da475f90a515e9453688e8b0aa23f1dfc888416980da06320b2c169001605927adc4b1017a212a4f6cebf21cd1b4e51d8f5b13de27b4583914d15e2447c58381490b121b9c7a98af90da6269c0f68a7f22a206b40b6914707661ad40e986ff0f06190c8a746d380de20f425986d2a2a305242c48a7f035a05b48a383e70d6a0e7437f81c70c861ddc8a7caab1efe01cc0c7514d960e165436e911f02de05242c48f9f09961da43b58f7f101618b4413841709ba168c1fd849f084a2be48a5c5490c82111288dc3c307cd3d6e7ad89ee8d071b8c39486830e593d6e4f68a3b0b123d6c5838b0b0b221bbc1eb83cb0e521cb457a87090d1206bc580911b0b46128c57e511b8b12132c41187d508a62bf27adca3b029227b42c48b0716162bc484c87691efe3afc41385a31eb629fc0f69119134d3d6e0d68f5b200a2bd41d9911aa2930ea41f35147835a05242c484df10a21ffc1ce8ebf205b40b41f351459d3642928a1c30d060a1b428a0c009011944fe2a28f909e9f05b40d6852d0292162481f84df0ffe202475f877d1e9e074282bc52920ad3cde0e98f3709bd44f6578913ba1323a6c8735139815a008a89bc3bf07cd44d607b849ca2670e741f3513189761a34352512f8752444a896c5650b5544ae1e383e68da720943698826a2531f043b45127807e1052892c3f90af944868908b06a247181c36551219616447e3978b08a23b0f1488dc68b1d3d44662588afca22f0ecc1f3511582d60db2889c3c107cd44462c085a2a21f1a2424a463f8c7e1bfa886c3cf0d261cb2885cebf2149442630a8f74a20f14840f25105847a008a881c7290e5a3fb4382870f0e1a440630a85f90bbd3d2e287850d077e3d2a87fc043045543f610e8264a1f708d413150f98bfe43de32a85dea1eb08cc134481780da1d1a3efc8170fbe100a851c0e121461222879c6470e0943c60708110a12f03840e84b038362425a4f6c9ed13d614cc58149ed8a5a149c4f650ef80da40a2876c601082143ae36c86f6a1d30ff40a7884ca1b71c9c39486770766436c24550e7835a3a2a872c1ad03a5438e2108522a1c3038483250df8b0e3a8c82a84daa1bb1f543f750db8ffa1e240ea50d98ee63afc3fa90a7a14e074286bc5cd0d994356302840ca1a71914260844ca1a305f40d350cf883a1252866c1ad038d432e22987d4a193011420750c78a42068a862c0e103a9430e20c902ea183153485fc6430e0903ce07980f5004542f63bf85a2a177020c0cf50b98dc61c9a22cc083034d001622c800488931914262844904d60124304c609082942de0448eb2a16b12c42d14ebb868e) (ReplayFast.packedGroup 6 0x2f2c60a809f0e692ea61228bef18062f5c324807b97ae30341268ba100b201ec2208bcb1752041c6224c0380220b3416d82c90d4604940684bf9875e44aa5fbc9670e5e256a5f2c56d0ad631825ebcc0d049e3122120c5cf0482008a5e9c03900ba022c12180cb1f9d2f3e34a8bc505ca2f3630d8242978b017402c82e4978709dc8824bbf983630341238bfc8f3b17b43ce4bbb8c3601741214bb98c9e09c25d6ca6b14da1cbc5334ba98b3a16645d3d15b139d2e8e2ce8599173b2d245a2872f16952b6608d83ee95ab2b6456a8ba695b309646244ad584b22e82569c03b011d2b361bb83a6932f2b8c3978ade908f3a5c3904001875e000405b88470586085c10282c90ce2265a55bc1c11459211e0008285063209dc5668ad3042e2b5416982cd05aa211c5fc8bc518122adc6134ad59842166c2cf8c0323d61e343d58ef105da2f3407d810901f201645d1484785a60b3416a884715aa0bbc5fb87ad0f1e47aa423cc0717a647ac4238ef095ab0bbc3d6878f0e7647ac55f8bc295a709e456948e780aa239a569c209132f16742cc8adf132e2b92567c5610a120ce419d84ec959b0ecc563c3af07cd2b0e07d81fa956f47ac77e8abe94eb0b34161437580a629ca108c59b0b3e028c1084001850a0dd460d8a7506320004177460d8f261d0c33644e78ca209c2108c11523dd00ce3068628800307f414287ad0f521e3c7688037041e08440008029006617842db85e90be617bc55b82b904e2305c5eb8c1909ce456255bcab718d929d660d8375050a0c645618a75158b3bec1074a758be62efc2f48bbb0bea2ee40148033173a29d45d64ac386323bec1084abf80aa29ca55cc05d00452ade5d48be518e2319c53ac4e7082508be76d822e94e7184c118499f824209aa4cec5b50b763b9a1bac37517f92666090826286eb0dd41588bb2932f1cbc4768add15c5239e3098ed88a2f06b42c281c486eb2ecc1ba8c1a872f208c3bf437585762fbc10b8375072e239c28b912b132d26261e383708a2f26644c4859b0a2e14240ba83bb0e5e075c3c28ebf0ff6208c4cf899d15aa2b340908125022e2f3c2568a73158d267e53a899b133e160c22985a309ea121a53ac5170a1204840928117179e129c2518ac5159e29ce320844c9333166c2ce8ad91346049408b899915a526262cd859f14ea26240928117133229ca4cbc59b132e2ae40928117156e26662518bce91cf085c561439786ea0aec15f8217040a26641cb88e7157e2b0a56ec5190a122ace55987049587166456f4abf83620ee40ea878910ce1c2c2b6856b0a3214248958abd0dba1cbc39086770cce23b4571869f15671c043178f6491cf1674572477f8a4e44421cbc2bb042e166c2b7856d0b3a16642b0850911ce2b8456c8ac309560e641cb830506720cec1d98abf09da05d43bf8adc91cf085c2cc8adf05760afc10b8221040a15bc2b6856b0a32146c60883b307760e5c4738ab306da0dc4184823f0bbe3186340866698232b042cd856f0ada15842848399060a0ce419d84ed15ae2af456d84ab02ea1dfe29391110efe075a4ccc21718c10dd660a8bef042e0dd40908999182231862cf8a789823166c0708ad693330aec15f899886eb305404f82bb057e0a1476e80fb23ba0bb42dd864f0ca21eb43d48c6118de1cec7688ec104de30441ba82db18c93b7660a809f05760afc10b82851332040c5d4864f1dba09c24ccc09f050a15bc2b691dd05da201c2dd864f0ca21eb44cc8c610e760dd476091ed18c947c608189a0a3df016407c499f8b3616644cf899d0946266a8f6cc6f05b630428f5c02f041d47a66248c1b04aa2ff21acc54d0e090d5e1ac850306ad479e2a4854d012147960148e86a3bf026c8ef51e3805e3a1a8f0ced3082200fc13551df8ca2477617887bb04e1476e02a91da9dbf0bc476f80c4a3b7183c76cc2f11db208c218dc31b1b160c9c6f5431b863a0c6c6b540ed879a03b28ecc419094e121a8ebc54703ee068a076c1ed01d9475607b8fc8a3a7148439382db0e5147463578312a39f00e408a919ca39b37d41908e5c882710fc2fd803f082543c625290f0815704e40558022a39713d428085a30efe074a312c6d90c4a1bda6f2cd071bc20aac7264d0f807e17ec21f84108e6f0ac439b4cf399e637f4695829d1c9533ce6f28d0f053633ca6f2c2a7054237928e4c34f02760c5a8e3c0090032058a8e2c0070026058a8e1c24b049e37828e0c01d001e035a8dfc19b011546f601e91bb8c06089a855c527215546e60f481dea23f149c88f51b787422152089c0bd0225089630382249317262c3c051b581fe04348d9d0bd03a146c6143828d051637ac72e8da11a2946be75281c8a1531dd485451ad82de3aa62998ea8a35700640b351a98b0a051c8044e5f9cbe362c1968deaa34f14ac1b551a58c0608920e6c58b0182072a0e1c1c30aaa07328d1c4890aa315442d151a18dda3dd28a9c64522a5467e022919d814603428cdc0a701a14666023804b09d542760ff820306b9424e05480d08aaf1e143fd87830b2e038420c87ed0aae121a7c0c781017a162c84e4dcd8a7206426dec68b0e5a1cac28686ed0ace13ac27686051ee9113e05e84af0221078624d84990a3e15e40f241838082011427540eb82fe078c0f08183089d039e7d3872c80ff039c075802280f3))) (q (q (ReplayFast.packedGroup 6 0x15dc22d863920d1482e1e28e9ea1434284135520996f22c0c5a85207a2aa27d22d6c4b70b59481632290f4a4070f2c1f352018f920df28ffcbf9042e4286850808ca3fb0f141f451fb87960fa25e1c2e917860b9a8fcc3c507cd03a620e80e8a3ef0174047504789da14f482351f5840a0d1a5e5c50d0a1e2f2a8f9c45301c2074483f8486a03b0f4c80e51ef9bce45bc71151ed842e098a8f5c2830b8608aa8f4c3f709a2148a065c0cb019a008a0d0c54102aa0682689cd1309b23332863c50d218d455e25f9156a3bf082c103836ea18b05f486281a69ca3391c72884d91b0142767238e4908ca3932638c085213a31c28eec0590072023a8edc4cb0b0e203a45dc8bb117a008a400c8b1115e008a218c801086123361a783470d5e0c5a465c8cb119a008a38ac8df11c2008a2d6c68d0e2915e625e85ad0a16143c24b857903b945862c39160a3b3093c8ed4fb183623ec27fcc58b1ff1451e0b79146a3af14e47f04f438a523d0a805c529201546fe29c90ea8483081c12051bb807646fa855c581215545be143916e9427186450950cd8a72419a266c585219904d62668134a223167488851b982f246e2501c539140546160f69184909315147f641fd8b3a212201bc1fd006d460e0a585330b02137c3ff8ebf200942b6293858121593ad60bc8eb4979f14ec5e7516b83e2460a8b4c34522d1456e0be91d6872b0c1410e821b072945660fb8eb69d6b07a474846ed8dda1ba47ba867d0e55124e2678eb4890b129c20c8484815f15f40578492a2970d3c1a386af0d95079e0f38179034e06dc7db511f88a64762888c4d107ee15343718522a20b399c68b846b1cc14316286836e9f9f3f3c486509d8b9e171c63086489f9f1aec4a94f37879e0faa778c53b0b1a13a276ec3af07dd3b6606088789d7b1b8c1ac4d8b87ea17642e3854109d613a40ae86cc99a71c5c2be4c61898a3182638c3f507ee152c2254c6f8c8609a21c6c38d0af931b66338e29053e3872633c28705263902483c54b07ea0fdc3228906981b16246064c65817a334a4a0c3b9218924ce4a084a3095a24ca4a0c941094e24ba630c3f507ee02142a5844698ab12fc6244c519a0a34841468cfc98930fe41fb910e988b0fd41fb914a988316048d7877e987b06c46084c2b835e2142613c53f09d530862a684d107ee1b9c0be8522983305e47ae4c17874206bc0e34c15a0563a947e34c11a23e074a606c14f035a3cda604c14b1b15300e0c2837097f3085c1354bef8a9243ca5eec54d1fd92f5e1e083ea88bb252449f83fd12a90e561b48239047606ec389839481d303a422e849697a712dc75e4bcf8b1a13aa5e5c23307a60dc25dfd16b026e001c0b048518a5a21425ddc6150cba177a5d9c6e322052bb61dd83b915d92ea61e08f1297470114300841493771a1c34085de8e6f029c39b49b593760ed44da4997932e2b925d0c2db04d120be0ff882e8ee31dc41814add80ba022a56ac209050617540114acf801a035a566c043237529862fe8043044d296e60d82a51899201e35483028e6b0d0c38045eb836240122b7c5fd04c215b601e82268a33097c5dd45098516477a03dc61d0485000628c850900f61c142b782050a32142403d8001048a15b42b58ac7078e17ac30d82cd05b6090c00b8735057e199c7b287008e6b17ac56382cd075e30dc2b7807b063214642848bb30e020cec1a28c2b182a2b345ee45eb800217ac1d78ac7078e15bc10f807b048a146439a82b30d2a2f3c5e283ef02363d4c0474735800231342f583af0ade087c10285190a1201ec12283ef0e021b1c2098c411ea61cd46228699024e023c00b8bc504f22b7239ac59b0b3211945bd8b7f094e2daa2f5c5eb183515be1d78001048a15ba03dc3af0002091403d856fa3d22efc30d856f0d67017489582428adf306c5fe8253174101ee1d78001048a0a1418c821f17f230dc03d82b3057e306c60a8bb3013615bc5eb8ad500ba090c30e8c510ca209c476887a905e603ec07f808b17962fbc0cd82d917ba3bd461e456f982a026c34a8c510ca209c476887a905e603ec07f8109021a2f2c5d08c4500b20846220808e80f7306c03d83af04220b242b0c2cd07cd084615883af0ac20cec2b78c370ada201c6158c1506ee302203dc561068a00041d78c370442087c5ee8ba30e6a1acc2f58bd7048a0ac410882e50c2a19241f7812100f6022a39ac001075e087c2b083450a362e8c5ee8c370a12068c0f986b30562313462085ed01a2025c39a8c148d673104626859d0b322ecc23581c114b629743978a608bd730341268ba08ac300041d78bf9044208142b685190ac214242f58acf09d213b435983f502ba055c60d83e7174609142b6856b059a0b6c164866717a6177c30d8ad497472f5c606824d1a1e2e822f5c001075e087c1108bf907ce0ecc60d8ba9174615b42b783af100e3134305859d07de30242f58c03172530262ce8599180f45cc5b34c03989a0ebc1f7860b0b3a16642cf85eb15522e5c85286870d463afc24f83968bd716642cf85eb154a20fe3978aa68bd71b743858c550bd60ebc000828502ea42943c187891efe1f14433835b06be427439082f90d520934326834b174219b409f819b107e063444f85be975330dc1228ba904862f5c62a8649181a313412685eb1742110435182df05aa) (ReplayFast.packedGroup 6 0x14401380fd00e914067eb814f10121df40e143959bca4b3a1c8c0af220d0a0627c8501086908e61df8395060a0e441b48347069208ec11c8fcb0d921b0414085de872b0efc1ca530f8cc60a0a61ec17518794c3624f8c10a6170bec704530987920fa25e9c50d0a3a1b843728af90c822f4c25b86ff07ea41cc30288f50bbd4c1e3978b28a60b1b4461386cca6070ccc157838725ca0c5400c91eaa60300b40e080c2a5ff026406252fd80aa08c297dcddf1be6093c6e852f99ad60c946fb4de5a5f2379414d829d1a59379697c8d11054e379297cc2a905560a7c68352cfa5f24b3c67582ad1bc94b3e15192cea5f3379c67a82a11bfd3b7e04c82a508d63b7a97bcdb304aa371230fc61f21c54bd636e835ea5e726ec34f52f1828e214a977c17903d23ac2976c5930b06432a975c4cf09a61b42974c4fb0902203a2bcc0ef0af207bc2b28569092e147c0ee52e78ab207620ebc82303ad4b960058009070e0abc14185d306290ca66c68d93065235aa971c14f074a33428dbc1af236d4b86263904e81cb03940da81e6a5bf1b8c86051df82924592891d123069518f60a488528c6705f437391de8aab18f43198f7483af075c0ea84f90aa94aee3fa8ebf2575468e19b86d089eb1e148d187fb09ea122a851c0e11d7e1fd47ca83b30e5a19dc851457983de15e2312c5350c493f561e78fd4a2c314a48b051dd822a477221bc537086d0e561028394a29b15248a645578952155a837c52920dd3dae2968f6aa1d314a4874503f8a5a40fa7a0c4a11e81426e371923a9283426c3964551877206c407084ab1282472c2a852d78a5e12cc07092d6a5bb1a047b252db86764b6635786d09f27142c7c9439789564b541cb528b81c24a2c24452d788321542381c6370e054b562558f94a5a7052c85552d18d1642e2967c2a519dd4b363728704a59717f4023822a9a9317fc3684cc7998e04246a44bcb8dce190c5e58702a05301cc814504d8c6e1bfa7cac7f51d7e038425cc1d703aa1404826423f87a608fc7ca40e9897203a2962c63925894b260219264a58f14c47f252c58c62177a892c4d122494b0e2538b00a583066c1345123a2460d1a753cea7011d47d610591f4a57f191422252bd8e5e287211fc23f05d14aee07090a3a146140424545518f0a3afc3fd88230aa2121a95cc4ab0b06168c4118ebf0fea429a85ac583216915562aa85a2a56f2cd495ac6ef07961cb2853c45301c2429a959c06f0221468e3c28ebf0ff6208c8d152b188ea203a957c9b909562d72887c4bf221d4ab609286a6a557107442052a9874a0732953c1ad206d3a5e74b81d8a54b0e7426652a385f20d82859c50d2165137e0a484de9fef05b47fb4129816e04a2950c00d003e058294fc3a324ed13c627684f10a7a3b4a94ec5c506294a6e0348434903f0aac6dc479b903e1e6a94cc4d50af94a5e02382229f070be47c14129825204c406d849f090d0eb618283aca52b06b40a39164a52709341ba484181e21a3442048298fd220a2948c419094210ca030c06104854a3e30085ff09d14a360208162a5171ff43c481d0a5133db47f25287816e01a4098528587960fb2212c42510154a0e3348c5105320a9470e528182da3a740e85017a02e0df293fc4c5088d49f60b6817513f549ee5328a5707fa297a925cb5124962d5a93cc9c9137a0ff44e152778b1603040e4527580ee032c096527385f20d322dcc5e904290c0e18185b9042949c60d88940a4df1dd48c5c0bb03910eb61e983ad2315136e1fe84db218549b60c180d0a4d716a434484bb0aca159c24a851d0e4d430e25090c29d87130c7614f0989d63c24276525187f64942923c4c50d4d4366070845321b2072226dd24709b549a61fe84db8a56161c26d5267887609a292ec0e108a64972932c2b11e2d498e300840ca4c31a3425d8498a4bf12ec81d52538d1a1262208ced324a6104292ec1d720fe495a92dc66508bd49662528ea2a4ab01a492a5257894a121a870c4af08a64382780c53b1e0149562a1841d096a111a929c60105894076119901ca4a304fc5e7524f8a76060c79a524d8c0217dc222524b87fa2d7a2d8c23304c516a634484bb0b6216a42d552498b2e114c07084a523e6074427d880f0f01188641780530c413da60b68f69206e0c747c152478ff62012817c4530fea1f5427d902ea48b17242ed86cca48701cc0c952418086485286bc5c121ad0c9e73583271bed0c6e18d8ded1cae0c846c6523f8c3e090a669c5d90baa0fe4669523d859a099291dc3cf229d45de1b883690dd60c52304c08522ed012e0258608a4731fb440a5237808e08a291ac08704d10e061008203070148ce10b834ea39347241a4523182760c5279ac53b1e023cd45e7522f887a3ab4208522d8cb60a0a915c20504120b0a914c2170585489e10b82caa08310ec82052258c0608a2911c50d0a1e0db2356c6ad0e2d26d62e185d30d9926b64da83b9077626b2910c059011541161e59044a43f170c2e986ca83030da41b88181062947360b6909686cf47346c8436586ce0d94291521d8dde1cb290dc23305c148662ff860109e1454e29e91528893021c22452178c0608aa90ac60704511d5e3448756a4271e0c7bf91d6a28b45148eb52118d1a03c424c520f8b361074249520d895e10648f950698c463caa3abc1fd0eae)) (q (ReplayFast.packedGroup 6 0x1bd42148aab1cda191457c46f78d6a1b2436086f70cfa400a9c6cf6d1f3d11660f98458a7171b1c0b05389802e00840c491e8a70f14fc38253858dc615242aa8704a707384412a8e04a703074441184f90b454a160f992849cb70bec72d51098dc616f488487289d5b1b8c7568358a2071b8c881537f87fa3d02207c049081d07d60fa92e0a6fb27bc51d8af515e234f4575537ba13e3e8c2c686d2a3bf06b429691dea6b30eec36e816f0e160bec9ac53798a66451a9bbc5331fc305bc7f0508d87a23f5404a857b21194dd63c390a4a6e7007401081bf2249433e25b90ce9e8701cc0a48f42a6e312c4877536f82de14cc7f08f7f104e06dc57e536d80da4022574c14715d14dae2c28147035e0e84804536980da4a060d89280a6cf162431e53658b164362574c14915d14d8e25d8b009f6b0bec7da5361893e1a929acc1b126b1493692686a6a6bf06b48b2535d89ee3eca2d4c5a90d12159c85c535b8b06168a9accf691f654d5e8159355893e1a8a9a9c5fb21294d460058314a69f0d0c1d8534d824603526d7cdaf051a36ca202c035080943b600880ce900f04cc40348378c1e20da01fc03f21d9371e2e986d094bb26d433a49c1938202ec05f8a5c9b8b371c37a8dc49b3b03044e149c1938203044c14cdb9b3a336c1438cd89b3b0a741458d9ca68f4d0c9a38cdea6970a149a4c6030ce94d1e6d9828b1b5d4d162e9867489c33bb41a093410da24c142709198a6870a1406a53418682459a427c0f3109d4cfe76484eea3fb07dc8fe533d83ee0fb225cc7f70f0212e2879c5490dce43ca99bd33722c104a620c845302523a8a99dc3cf07d907660ba86dd07760762808c64120214ce60a484dca66f1ffc3fa90c2a66b07e475c51898b12137a430c14710c2070a878c693128346244a0475b817a15e43ad90f0a6670ebc1f2533180720234997c01101a14cb62c48149038949662c580bd24b14326371908481cb15340724dcf83ea1ee2672c42307fa12bc67290c91b9d4bbe37f8fef0c464bba7f9c2eb1fe543660d680bd094a4362995c5790ee547f61d491fca2070f3c2a69102a20f0a9465c502d835a40b2226c549089938366f78e0d048e38ea760c607220d22fe105820706d120ce3098651117d16ee3cc8ed11d8216ec4194837906e08c2993c4ad0efd4c8e373854d20021c042fc92d882a705dc0a98f5ca5df431c859813f00d23d0a973c3bf07c94af607e818ea4ff45bc54245578db205d41da853501c206c40ecc55703b1465e17d91969f9f3f3c4b1516f954e1aec5514c8b99ba03f46454ecf9d9e031a436c17b10d936b66d68d9ea2bf0a646ea4dad9b5a0a4466e4f4d939e457c4e4448f840e0824172445f8cbe123c22f4f458dce43021eac3d51e993a9e3738f209d3302f47a045639d3205f47ae803b0dce151c2cc92e11d7243047a285631d4d3bce861852f0b063bca74ece9d22e245bc70f4e9d9bc237fc1468dd8931714b40d6814f22c90cae87380bb13150ca6036852d1d3a17aa193c32906560c9a8cfc67f219d43161ac85f917b93fa62c48fe8a1631a6475650a7870e0c52406c4190a7220343a287c6a0f31b9c1b650439eae3a6401d81669fc71b9c1df817d06da15347c890010bf2450a0f1c3cf07cd02ae1e881e902f246e405581e29f434c8c0f14ef3a162168a761c5970ff21ff43f6878925cd3ac6164833f058d210e2a288429d5b3cbc38690b89b530b7c352473f8e7e1e926acc58d1d5a3cd2638c5f70dfd1f7e1f987de92af0bbc3d6873b157d24761e082828ee33bcc41945bd8dc61cb22dbc5b70b7a1dc410a47b98a8e16ca181c7a10f1e1ee418148ab887e22aa052c0cf014a077248cc0110012023a482cdb5048e36aa46ed2bd14352366008800901151d667238df9048e384a180c6a90601038e04f8f0701c61d643d248c7801209dc11348bf8462000c13848b3a33e473c22348af8af60792455c5fb0c91130e26190428f8f14dc7d041b78b0612c481a40ef81de12fc0db41e78d1a1a8a0dac179034e079c08e81b503b918260fb8fbc8ba341e48b045798fea3afc0d690a6897b12f42bc451f8bf21be4366444988b6127220ac139037d06860f983ec8197032c0f98085034211240cf40cb882a07cc638851f02ee05ec06586088a3f07cc7dd4415834207cc2e4800d082a02142a58eb10a3e49fa0d0c1f3010a068410582070c123f8c05b80db11b23ac40cf92ef218a05ac09f815d0ba222ac45f83ab11be416c45787c7116522ae463905b115522fe2ed82050b92082c3668da88ba3176c2eb82050ba21724105891d120a237445f81ad02ea16140e8905b0f0204fc3ba8d59073a072246cc1f31fc6036c04281a11d86255c103820b033e4bbc862815d11b2246448187c7264a24a20d0cc61034122c645a88b1076a22920d0c1f3010a068499380cb02f63eea994c58b16fd416e0d6905b0a2d46ce0d685310b0a46ca993c1f30c114c961d583ee9fb707cc7ed52f7a5ee368a7bcd2250592088a055cf790a1a02aa991c54d0157069c0d18059007602aa990c03d263f17f4114531d83d20fb298dd0bb01063bb41315319a60e2caa98bc4d5099e059a98ac72f165d4c4e0f48fb6a6231abc1884fb787920fb20dbc179036e077409781b51f6d4b3e0d88175076a076291bc68d05cd441e1a292369bcb) (ReplayFast.packedGroup 6 0x23c657e88f116151136222844d0c0a449a478c32f0b520cbc2a286e30e0a21245808b0717a62be425088f51e461afc47988f11e5d23d619785450dc61c143218aab109217e42cc92eb044a23dc47a8be59f0e1b8c3828f752162383c8e9861f9dd2187a5e9c32f0a8a1b8c7a84b0796020cbc42485450dc61c1431186b50b1610c43208af8886314a41fe84a1083210c2428c1ad10a12bd6010800f02c23cd2024d03b1e023bc4024904095e30bec569d30b1bd6091c71b49ed835a133479281d28a2f3a947fc431d835a02f436e90e702ea0eec3c087830eea1f1428b8ff9063a0d6a3e5c6dd0e163ffc3e58720835306a41cd49899e0a0dba197c32f160d1c1e13f82e48ccf0f041f6463d9ba20c84704435f878e0fb2197c35f065e44842a68b0b0c7a2f4c57c8f871312199c1ac90010a422bc4121805d0e0d199e71e89890a9a3e1c57c88f511ee199c57882430a3205ec383c1a703e628ec4d385850e0d199e34c869b0c6e15347c3817d0dce3e441e3823d06da0f9c35783370bbe4bac1d88713070e0b9c5f286670922187a4c4ce3d15f227b44d38ad3147616143838af102fa1b9c4c44ad395f238f44f689a7093e15347c388f511ee0fb41d98af51fde1bfc28e86e1218e42cc31b86990bbe2b4c02c84491602075c80d8a7e95eb0fb41d983ef15562be4038849f1f06406c53f92f70c462bf42c1883d1046209c75f87d714760a0487241d781c24b5c96a81d693db127c55581f307de0fb457e89ed1f062bd24f6cfef25de431c582815d13d92bd625f8b0103e60fb447b88f50a9a06d453f83ef0a5e4bdc311869907660e740f9849f07822bd438581b1269e067c034811d1fe20b943f1826d240138f62a68f8715f22aac71e89a703e63cfc1f783ed1d1a3d2c7c18e0e9f0f1b9431787049e9707cc1e38f4a9f070d041124f4b84860b6403b812e9e7f2be42568afc9d1b0fbc47a88f70a9a3fbc37f8f911fa2147437090c7216618dc2ef8eed0a3241cc9618e0e9c7b2be4555854d096601c471e86ff1f223a345558e0f0a3232aa71ec8f511ee38f41ac8eb38dca1b842044e3d95562be403884b301f623d447b86370df23a346558e0f0a3208f40be83c7011e0db41f3800b0d5e0cdc8538a3b13761614173883d01b62bf44168761089d383e71e8e0f048e37c2746c56f19552f4e47a88f706be44847a986410dca1b8437f840906be448432086ff065e3d4c2908b0b1eaa2bc42118bd31602127c26289a715fa3a347ae91690c7a4bdc5554e8d8b0607a451d8a7f035a05d41dd91cb23e518f61af9121065e430484586430c7a2be4197835f22421534860852108b2269c84586e715e22c2c57e85830e0e3d741f783ed068627b61e083b08e0f07a441e8a3b14fe27b4411463d8a423a3404487071d65102635390f90d490cbe1af8b0713de44841978b0b15d61024578863d14fe406c0b786d303da1b1c51d89a70dfe161432087db15f118f62048af10dba05bc47a83bb0c7a0fbc36986c70dfe422c51d863721ce3e0c7ee463d87760e741d48a3b15ea16140d690e726ce214c3858781160a04fc7d7853f0d8e13bc1bd908b1d9249ca204c5330dce3d547908af9160a1b4c2c084091e7e29fc31e8f4a9e7f01a40398aab2116190c82c83ee88131b9c79086d3079206149848f3f08113d2e0b6903f031e1ad43b48f911d7e3d2c5818af48f7b3db40c7432f86be2c2c1af8b0713de44848c08aab063214cc7c3862f0c6e190457c8073065e2bc40b78a3b26fa419c2c283c10ed21f6c75f89a721ce39c453f432f95562be403988f511ee1b9c1e383ed07ce1b4c3ca86b50d7a177c1ce88f511ee0c6451d83b1028e46a4389827d031a06ac1cd876b05f21ef41974f8793de1bfc18c8a3b028e3e1c29f87050dce3fd45784f878da63e1a8c0c9ef0a66422c32186b514763fd457886e70e0a14fc58286d3236e0fb41df8af49feb23d447b86b502de4de47fa8f7f160a209c29f86bd0d8640ac382849f0dca1a9c87b86a4a2331ef43b550839946326c1238c96a0370f341f644098dce0f243ca84089e933d24173500387920f9a7c3c1651abd39c60f683ec9b8b00ec841497987724bc23dfc1f307dd1bde0f9897888531aec3df435f960e10a41af463d829228ea214c4d71b8a1b4c214908d14fd10a631e89a722a210a4578463d89ae371436989ef0b021bdc1f783b307a20e7453f863d147537168a88af111ea23dc0558a7f0852269c61cc1f3267510a62148175076a06c488c8c108def0fb40d086d288131b4c1f6435fa2a22c1c51d8585160a23d447b8af106be29fc1e880ab0dee27bc791816f1612025428686ed0d9230e46e281ed134e1f6c57c840909d239b62b38fd4987317ec31d84e9155646049b781ed134d1bde5758af11476161447a88f7015627bc29993791efe46b44138af5210a3e1c0f68c39134d0d7e99d8a3b160e2bc40ba8585160a23d447b835f0dee3c8c0ae8b090a6207cc4d38c3910463afc87283b31b7930e688c85a28def2c14578835f0a8223d447b8aeb20362c246b0842886bf0d7c214d11d15e90d7e58389ef0a6628ec0ba8585160a23d447b8591076a42943c087831d7e1dd44088f7f0f8a208c7e3902b15d6127c7918b090db23734866835b06be04fc37b842905f20f8c1a54429987238ec73887ed049a)))) (q (q (q (ReplayFast.packedGroup 6 0x3ba64a58ee9128d3cfe22981b10b26161c8ed8e990f022c0c4404f3588a606c42c9889910de228c8ed878124e13ba64508f2f004200740e78373037e114c0d8859909a23ba47468cd30afe3a6443f4ee982da06c40e785450b321b8c77493890ace4ad42d58677093e4a2c43f4f2f83f24b82774c5450b321b8c82293889d3305b49244e919d7207e443f4e8f83f221e2746c70b12cd31164a584a7093e311449d47e9922e21d441a89148edf003c010801d002e200445d8871117222dc0b7852d0f8e01bc1fe876f0fd24a4271ec4c1188938864a38e0989464d6a6fbc4c51889121e03784869b9f0fd40078021179e4e2c7784d37835a3dbc7f24cbf8dce32fa68ec53f0dce47a2680c53f0d8e13ba4b6c6c712d91fae0fb800f0042456c3f5816699ab0ebc913496d8a8225b2666ce5f1b260c846fb4cbf8b3215148f44c7f84c24c8263bc1ed1f6d31d60fb83ee96131b9c2cf818523d12c1e0d68f8121c92c162978f8a96032c0414e82911c412c0668482871a012bf61d1918a95f30ebc1974af78b0a3052579d289038523c60b688f095df030405d89c495db049406a4aeb95d61bd471f8df3053a347a575ce431bee0a7469248398ce620e23aec75d02252ba6023833f04452b9e30392da94ff0abc199838723d529f616983e6947703fc63b4a379a0a33b41438cfc890f10641fe845325223fec2434835835e14dc1fe80bd029221323fdc34124291d0610682eb1bbd14162c9812989421064265858707fa1d0440585050fe21f8c3fd812883ff07fc3098834946732641268dd29463190c3534a1f85f20e4a4f7c6e710ad276e1e586ef270a1ca24d3c16f1d1d0c36375830d06d925b60ae84ee90af151485f475b894a1d6a3fec7ef08e11fde0bc8e908fd70ea49734433897616ca197c433065e2be49bd855983ee427a219c32f086615643f5818b1602497c36947eb8ab20cbc0fb89ee8ab328ec2ac8afd065e3adc21189ef0fd6276c20780fb017a1f9606a8ce28ab32bf41978a3b08662c0475b84bb0ab2269c25e83ed07de0ecc1ce8a7f26ce2c122acc0fb01aa12bc7fe44338832156429a896d0fee28c4254806f08661f8c3f28ebf0fea1fc442b87fd2036287c92c8a7c8ffb1ff41974129a52201a40944a318fee0cbc51d89a703f23adc57e8b050942162c229841902924cdc80590570cee41a23fbc7f713de276e19781f70f72131c4d349d3898e373a3fbcafd0fee04fc4e9896d0ab214d4197860903ee15fc0cf8a3b00d23a624e9c0fb15fa0354229896d0832156429a832f13a6162c05e92591e821fbc03487f521c2495c3fe810319151fde19787f714623adc51981f113b528ce8ac832e94632bf44b685590a6a28c419786090afe28ec58284dd20aa4962518c4a915fa25b420c85590a6a27ac4e9900b017a1bd486f47f792da28c457e90e10fee1fc4316925922c228e2518c32f0b1a12a44b68afd21c218243fb907d13a525b619783fb0fd63adc2c6903b179e127c09f8afd03f218243fe8a3113a634744b64a31865e1fac75b85590ffa07e41fd8bcf027e40ec24f85351422269a3fec1f114fd1fae58283fd15f9137e0a485890a6a1fac7f886f5031a3cec26f47eb8fd61d140c646058b1214dc82593388ba331fc8318d368ab31564584832f03de17443fe832f209e127c75b844d15fa28ec57c89a7160a32fc4f792ef017a18123fec32f03de17440f589ee83df07bc97045d18ffa0cbc2268afd14762be44d38b0500de05242e847fd865e07c475b46058d6a0ff429490de8b530614373903c8ab32c2453f855915f9076607081d88ab3156419785a90c0a1ff40fa89a68ffb1b4c970896c8c0b16a4197818b0da64b844d345a9865e2c1c75b40498d8e012437f45598b52165419787fd02da1814518858d2076127c51b80e11f4628cc29b841924ba47cc835871d0ab21fb251bc32f207612ec51b4a318c0a1ff40b6818b065e1b4c51c904f146214b424f8a3701c21304519806f08320ff484346058ffa062c1978605093e40ec369904e8c0b16a43fe816d09f602f40d68aeb0f021dac58190e703a243942d483b302da062c1978605027e2c2c57386d302ca0fa41d48343227e2bb2573c32f207616347d184bb15ed181607d80d503160cbc2a28ae7199633542d386d3179e3c04302922f18ea040c6664ae7865e15140a38ae920763c0436384bb15cd2ba60a4818b065e1b4c5748af315de3efc2d74aeb817a1dd47fc8fc5265a0e7409f8147065e2c14575858d0d8e411a27dc58b035a165422984a523e6425c94584fb0f021c6c40747fd865e11343fe4d1d835a4cac7e2444d8a8a3e8c26086411ea6163437f851d08991ff657c80fb065e12bc3fe80d5147602f458084bb1a3932fe1979363209d28c61978a2f8976413a3fed0e10ffa1e243fb87750ff2038420c85a924e228bc0d68ff903aa0e7488b4a2f865e16a42ca89d3146245647f18a39145e132c2948be58dba05d43f64bd38dce42fa585c5371f192c1e0fc89a6947b0384254841902da28d684887c691eb07dc99d440f881e418c0cf48f3817a32fa478c53700de3e3a454c207040a0992453c5891f9916a647888f3065e21242a286e30e0a17e42cc88a9114e19042d486431e5e403451a8a33146e2aac11284d309422f9200ac015003603e424748f3947a) (ReplayFast.packedGroup 6 0x1c941b285a526e615fc450894702da06c43f48315116d1fa689990d910fd169645087090b4a251c0d8859308a61fa48ed878122a222322d2c8ef0b4a3cfc3f4c8bd139224dc037875a8b4b22e44a48a7b12850d961f183b303f223a41b981cf0e4a280c007802102c600740df81b10b32176426883f7002e1fa49018cd30afe16941b291231f9e200480287810eea18b448388b7117249a445d4907a3123f1c48047e98bb2171c3658a03001e00840b18017011a0dcc1fa8317111a448c3c18fcf102220043f48cb110ee24dc7a788b69003220c44c91b711151fa60078021003a005c8df88010fd2244a392c01d004206fc2cc83f507f213441fb80170a762f3c778858d15ea0d0c66983e7079606243924315a41a21c2094c315001e008475b8163213e073c4a583f5003a005c09480f9011a4574438886f10f221dc4e483fd11f305246b14129862a427c75b8a03001e00840b181d706e6252c2ec85c7002e131c09681310d9602441f683c71b520c5c130834d0a3604a447c4315801e008475b816303ae0dcc2ec85c723821b2c1f7839d05760ebc18a83ed0a360ecc456888b26ce2402194c16d065123be79a8894911b4294446871710e904a62c986d902ea251c4a98129127523a61fa800f07ee005c2a187630982022c22348db8a724da2465cbcf22d23bc23fdd0dd24b11d8e1fa83f70a86130495f435587be3c740c288ae83eb01bc03688e883af0d540eb81f512961fec3b188cb065e0ebc1f783e7079a2b0a465c4ab1142230c464c1af0b0a40ac05d83a3235d21ee450806f12751fee0fa895b129607d40eb8355095624344508f51182a230a38bc1b123990d561aa909b12cd1b7e1fa813f029234044aa46db87a239c228dcccd1cbe0c8c97c4477904638221aac6db0a3611dc1aa81f512963d440078021003a005c36f8717079a0f1c4654717801e008400e80171ce232f445288cb0dce3d541f388d1073a129c8158c15104a23243ba8f21038e052446b46df90ea21cc43883c7030a3d542cf81af07ce347443b839d1392129c0a48f290efd1b6e1aa851b08ee21fc36d848511491b6e0fa894b0e1614cc36e83b71ea205bc2c981af188a40d4411882510ba1c84974880b07e207b42dfc3cd17e1146e23b81f510f6236c242c1ed203511de1aa81f51ea22c0c75f882312b6311481a43559142075e25c81d708ee07d41aa894b10fe3d4424283f102ea32f44ad84ab239647cc4a3447783c6426c23b839d06e632f40fa8f5103ae0d544a584851d1a16fc28d8edd07e242948cb890c8a3717642ea8717003a00840df83f5076225b41a18f5d0a36163c89245cf8c82023a2dfc5d906e63a34242839d004232f41a883170b260f8c2df83af121a0bec1bd8c2f0f9e204c3c38453214a234a2dfc373001e175400e8283019e4d04197855b9602378c6ed828b19e111de7e986ff06aa156c1f184768ab72f740eb848506e600842ec8351062e156c1d7890d05f639622adc373003a1bfc0eb801706aa03e41a885d50b9e0a0c321824305c112161da83b711c511de2a6800f002e190c320808f034d075e23b835503ea252c0078021003a005c7a2891b10ea12ac96f89070972248c48988cb0772075a23bc3550a9a0dcc00785d90042005c23b84b9090a05f43738f551f220db40478315067a069225cc1e92035121643a894b001e008400e801701f2232c24283b92136248a242c0e11a9911de1aa81f51296003c010801d002e0ecc1e3891b10ea12ac23b852102f23d4c46581d7122511de1aa83c710ea07d448d83b31296003c010801d002e4444491870b122a0ffc1e688ca87ff160c22984ab0b2606c407084b9257213cc407435586aa07cc1af8920870342f4872435583e60fb41fa8355070211641ff896d12a50ffe00785c704520ffc1e7890e87ff0d442e7801704860dcc01085d9062e0bec1e78ad311dd0e061c08c6112750e060fa8f510ec6230c4a5852f094e0f341f890bd21cd0d561aa81af11850d563b183b303ea3d441aa870b07fe021403484d703e6003c0108c450702059c49d83ef06864bbc4a343818a4e132c0f9894b1eba431c0b583590702188c23b8c1887ff07cc2a690af034e05ac1c083f1801e008400e80170e290e066228c1086ab0d544b384d7001e00840f9819f02ce2f741a183ee86ab252c0fa87631ea202141aa909b127d0d5626b83810c460ecc1aa816b02ea44441e688e2870307cc007802106b21bfc1f790c70686059a1aac4a706a2173c00b8083048601a429384cb03e603ec1f8800f160a41dc3f186d50fea3fbc35a83ef20de0e743fd83ff06aa156c38484850cee42e474643558f921b7c36d85930faa0e041be837b08ae16fc1aa87a91c0a374414382f28ec707d44ad44778dba10642c990770ec61fb4432881508ee1c8222cc54d2182148422c4f519ea2256a60cc1f3033e306404288d09ea316144614cbd836206bc45241f5928e32f40fa894b197a07dc30485691dd2003c010801d002e034407c871511e7230c43f80e111e53ba61e691b8997b373c4a98ee9001e008400e80170e2a252c7748545128e3d44007802107ea007400b916b16123e0440088c5076e07bc71e8871011a22dc1fe806f079a32f27c0d16b1d1a161c26584530b2606bc0a488151006458471e893a9ea3221c7a5c1f12035)) (q (ReplayFast.packedGroup 6 0x13ae1908dba890f06148bb444b873a0fba1d6c3e10d2603dc4a041c58a9a07a4857414d87420bec1da81b102ea4bc49af855326b902e62c480b9029a07120f7c3a9001e17642e38fbf060a362c3658349203a0eb4113412983de04a45fb911d1001015e35c805687e3085c75d414182821ce2094c5d90b8e07bc37981290d9a44bc400412987e20fd4778895307ea3bc44618801129607bc094844b0fd6164c265852b1276106449086d902ea202c3f687ff0f063f5c873890d23fa259a225c93b128e0fd4778800f0042058c1fa895307fa112c45081f911f111de2548a1088bb02ec76c44478516389a094c4470252256a225c8a110fe230c4a98947127621ec252841907fa1812223cf4b11c10d16274834509d504a6094892d03de1cbc88e896687e3150c1fa800f07ee005c84f87630982111c0fc81f7011507be0f783f108ba200423b896312963ce446281ad090e38f44a4844b127e10648f98f2f1101121e0b58175197e248a22ec80108ee258c22e84870b1a17642e3913f1f7e1b42243c963100211743b7848708ee07dc2c685a71296112c889800f0042058c2ea85d90b8e0eac1d4867504561b4418986a70a36422c311888b115a23fc47e89011e8623923b7c66710011b7e0fc917c890f11dc71e8962889715141fa800f07ee005c24f904f03f207dc24384450896111a243c4871d1e12a44974487894a128443b445d92c611dc4a593350c12373c22e89c9113205b445e84fb128511764b184770a8a16ac24f8609266a252c22e888310e214b407088b91c7a121c45b445d88ee258c74881ad08ee258c30485450b56127c4a589470af202f43b9932d11410c560d681d483eb0eec36e884721cd07be0fa895b03de258c094894b001e00842a28b090fee07ac6e7816310de0c5443a85451612252c007801d1c7a03443b7901507ea252422e86df18c921d645190c9111d0c562a28b0903d621bc6e783151106226471e8589112a224c05e83fd0a5221ec7a043159b9e151458488b50a8a2c24437800f0042373c0b183f5003a0c5448b8e3d0292034448a918d12250c562a28b0910de05bc36e8dcf0b26003c00e80171c7a0344046831512862e6c49b431582de1b742c984cb0a5a3e7c3b48315101521be6e78875139221bc438887902de38f47b588768fef07bc4b18129125a1514584894b0fee24844508e3d1d7205bc75b8947127622ec7b589529177163444188b59c7a1dba444c1f10ccd07be4b181ef08ef256c0fac129125a07d423b8873837203b223bc3f1129604a44b181f51bee24cc23b8df7111224bc4398924911314bc44489271c12208c4128ebf0fea1dd488f80db1176223c45a816d0baa007445890e511f60ecc1f382e7075e0a0a45dc1a1078e0ecc48892a71169222629788bb1c12208c41288270fea1dd43eb911f01b623441e081a105ce220c8898275035a0e7493b888891a317542e383c105ce09d433a869f0c46190c582807311d922ee29788d690e7160c45d44779bee24cc094894b0cee11dc43988d31de62342439cdf710e624bc297893311af16841e081a122923d4445c889511fe168c41188251d7e1dd445848739bee24cc439894a91770f040d09149112623f481a8823104a3afc3ba88b71163051c952902c90e719dc7798df7127511de49389250a5e430c3fa847683eb04a44a5801d002e21fc0fa80f9116219dc4a5887307e122c6470892d128e160c1e082e7229209d448688f711860e9486c488d905a1d8408841f592c6251c4008eb511420f0c4a5887f0956160c81a8823104e1fd47bf81f51242452448693791185112e323808a87ab152422541f58b3e252c43f84ab0b42003c2ec85c7002e2c241ea8fc9184214fc2a486d101b613240468bcb195607d444a911f1125221e1d583e690e7075c4614801825224b23f4c3b321c91b7e0a386df121d13d61df83ec83af16140d684ab01c213d495d93808253075c09489628e2f07e475b44df8b0a3f32094c12912b6137c4a588c30e2e22842988e210b0a06bc41188251d7e1dd47e3872f121a259c3f4839d075e0cbc93b89468fd3480c49090a511c207b47b0471790fe230c26f894b0e5e161429884ab0b46208c75f88a11192305438b896711c2243419785a587a22b1a26fc8c30b4a137c4a58c390fd216142988c610ff61cbc471893f1246429425390bc8ff707cc1af47e989be1c960bc91848b4b04a44ad44df8252256c1b9894b10fe12e42d2872509be454445847258b4a12ac29885850b46208c39288e1076a428c37789208e4b1cbc4b345a5895614c446185850b46208c7ca88e089bf1cbc462436587a246e218ac419127504a6007801d025207dc3dc84c701a2251c304856903ee252c00e80171dd203e447988e08253252c0078021025207e48be84c71d6e058c450894712a624ec1fa84a107fa36640a488c2825304a44a5859311d20c544418887112a224c43781af0b1645ac0f8845311463adc385889909960ff43fd431591d2003c00e80d102520dcc4a5831506ca07c4452887311a220d439288d686cb003c00b808d07ea008400e8eb702c60d9445b88bb10e20ff40378c9086cb0d944e48f47126d0d961fa81491ac6332c1fe80bd10ed0c5645c88d3125e21e40f8806f09523adc26f8942825316640eb83731296073c09481f911d2) (ReplayFast.packedGroup 6 0x8560ff8bdb00d6304c267839d0542070410a82d717920f9407f86f70da5085610484d309a208844dd41ff80d60b54609415189a6134430a85fd0bbd030e157832e816b01ac60986610412054405a834d05a2030c13981ff11fd02d61c380b483ff134c26885ff137505460358c130cc208241a782d1018609cc14e82a117fd030e26984d1220102d626984d50a26145418b82d105aa0dc2035c0b702a2030c035826d042a02d20a8c0c303fe0544035427384ca092c555415186660a2c1368150842b1a5c16440c383fe0a2c13680b701860ccc10a891684df00bc0168bd4842b07fc061833300d60c645ed802d1886082c4918c47042a09545fd4215821a0a2c5fd8f150b71030e5ed828b04da02dc1818c4303fe01ac06181c11869030e04d802d021a0a2c06187530f6202dc197820b1246195413684d309a20b0c11085df0c3a311c17b824f181507fe0ff8c2882a302dc34b891680d707fc10a806b066630a2035c1ff18520854035828b013609b418c84cf067602d410b821f186a2f6c6278c0b18a6139c3d087a50e761d4c9499301173e04340a8826e84e3314c26c8c3e842b01ac18c8bfb051600bc10a878b04e2083a10ac28b01363b442738c4e80d72f6c0ff8273185201ac61a833718a501ae0ff8273185209b4267821506c60ccc62d806b0096315a1b1c02d0516026c18c8c4f09ce1e843c7836317f508560168c290516026c18c8c350666313c2f284e70f421e3c10a8bfa86c717cc10a427383fe0c645ed827306e60e9a139c1c106323bd4016828b013609cc6198c3109ce1e943a98ef705b22f1a139c3191dea134c26a831706c630ea0ffc1ff06ee09cc5ed430385920cba139c319074d09c61238c0a84df012c61f41ff83fe0de461d8c3507c62fb2100c221065d07fe145809b04022fec5ed8c35068207fc62942018516026c18c802f040204cc5ed42018b6e0c0c13941ff900e1cf43d1826e818f133c0ff406b8bfa01ac06380b718260a2c1008eb10f3908062678227008e2f6c0ffc9251895031e6098217016b0a2c197406b98260a2c05a809b040a248c035824504ba2e7c627838f181501ae102892318260a2c05a85f107e6026c2fe820109a613440358bdb189e011c19c865109ce089c3058c2880d70a2c01883f30136133c28a8507027e13640d280c706660af44f58aab04022e7c6148c4f00d604cc39f84e6818f0a2c04d8c35173e313c08484e71daa4c0205acc1301360c64102803d0ade098414289431292248c05a8271018e119c0ff815189b200c4609809b03820e643f084050846101c98087510e9a1d94768815109ce062c635902517e9101e07d8bc5011d0e6604d87550ece1e9c77b815109ce2fd45e8818b125d031e018809b080e1f643f08ed10eaa139c06381c118c509c60188c1d038209c4767840684e3119c1cc40b5929217c41f9827108ce02d21ccc69b184502d605a839883ff1a6c62c40b58ade0a1401e8205016a0ce434d8be0816b304c04d80b70aea15c426884d50a2614540ff805d0a32008c1b682d9016907fe27387a70ca207fc3548c2883ff07fc34d8c0e87330814491869b18d509c61028949124615bc4a1828504c200f42f88c13013620c41cc803101362f9c5ec865104e21e843d28ecd0ea6100c062842301f603fc047805917810e661028949124615bc4a1828504c217c40188c13013615d42b9833907322d5c1bb8c330ca209c43d087a51d9a1d4c20180c5084603ec049819b17d520c61028923050a17c41f9820109a613445ef8c630672194461682710c171aa43d088310c1620e24a4c9430ade02dc16449438ade0cfc15e856f050a304c3cec09b1292250c3ce8be2929311ac6254943880e1f647688bb9189524de267804a926705244fe492f82364882493c60f25f9248e30a8922924b13642358afa9247134c26885f721ed246e1608aec922f0b1c19749158f3619ea489c2891a590a66489829919f60a5c6834299855a0a6470f49139a22388c14a8e4c92234a0c628828b1c51241e9418e409203240414e82a505163772480c90119ea0a1c6814901851a0a7c67448ff853a0a9460248fd9da63b0427448fb8d861c4a47cc3270706146a47bc5291f59211e01b88471cf10e3e328838e8fa3194404d838f86ea1f44138438d871e0e32479c13b02c523be6898d0a91d328dc4748ddf0516375a474c29d05223872472ccdb1b5913fe27f92e891c714e47f248d78a7236fa218c587086111de29b84768f970edc3e548d38b064dc2468c52d2671231629d8d58917b1b8c862409f851a027a45dc8b514fd201e1928806917314b48c448b788b6467a202c5f1080922d619992e48a3f1aac28f48ad8b0a4ca2451c2bf159902ce059925a91333124094448f98aa04a211fc48f047d22562478bc29127164c817488f894a47ca445c58d249d220e19f804702c122067928ff890f70f1c28c45cd8b8217343728635270e1b421c0c585070121e60ba89ec90ef00e4847487581b609b47c24871872a0b2c197486f9f064cfa423c5ef1d0d027e04f8bb890030a7c1528cd88fef093484147eb9bea0a94676476f8ede326c70282591c211dbe3b7824d049e32b23b7cca304a238fa125c76f04964bea3b7d3831ba1092e123824b1c7d1d8e1a98dea8d9b196c78846058b86371a2a9c5ef23c9))) (q (q (ReplayFast.packedGroup 6 0x209c286928f26ad122629981470e220ecc1e5935f06772a54137d1ad1519076e0ef8095038e051c345871103b62d8c552814d256a2d120edc1df012a071c0a3868b0e221c2495a848903f2076c1d08a95137206b40b6826f076616f424988e30ed23afc0e8909701b625041f9426f82da0cea0edc4890d164ad40ef8095038e051c13785bd07c6076c6c6426f83f24ad40a387110e12124c29c83cf098606b40b68fe50ed23afc0e880db12820fcc84b826f1371130e29c8711152a2a344c981af228e1dac3ba8ff91539124e0a38b67154e05345a444898d16077c0e380950ace3ae475b85af02ca1b3c28685250e5a0ecc0a3935f22de364a0efc1c722d6025434581df07a21222245cff916fd12263888b630b7a2e540a392b5168a235c3b58775115a3f1a0efc7110b0a12243ba8fc703be209c7bf9379256d077e1e887110af615dc815849f0e5a148428e81df092a07b495744898ed620949bc902b093e15ec2bb83d1256a1cb4290851d03be12540f68b41095626ca0e3c68b012a12244f0916b143216148a889fb038e20948b58a1907a216f450d85310af615dc2d1849f0e5a148428e81df092a07b450684ab12e5071e38889fd091227841e885bd143610a450a916b143216140d783a10e1a159c3ba81c7027e3c24286872c89131c444fe8709256a27ec10ac3b5042a3e6222bc57b0ace14fc3ca87050c2a21621cccb63154a2e541cc8b44883714c42938b9087e72d745c48b4115420e661d08fb086772c1c5ab426f829a26ca0fec6931709079645f891e812b1c442bd87090b3a2c544848a3f121a242c0d783cf04de2a148dc916b13ea2ca42c2833b13560254377818503ca036c1cc867707e62c644ed8b2d03fa2c8c255902b104620943fa88930eea18b42458489082e106c22b8493164e02e445c88d10d6e1ae43ef41fd947e0f3c1378a85067602542bd91b913ea45ac59489ab030a07941f98b190aee07f21f9c0db00de0e9c4168761089e2c7a1ccd2b5012b26ac2bd91b913ea45ac594870d0ace2c4404a85bd07323dfc41381b7163d0e66596917911ae42641cc8b18812b1c8c04a433b8af609bc0768a8484df0f3c51f8711162a15dc19d8b1907e6130c4fa816d0a6e09bc58883b509a22ca41c084a71646443c344851d0e5913460fc83ec898730e41f9c33b163228fc3888b150ace26ac1f9860916520e9c25988231d7e429458886ef221a428c59144078016023a1f9c1cf079e0fcc202c1fb07d90fce19d8b1913ea26ac0b6926b164612a420c80e114690cee3888b15147e06bc38485670676150c2618609163e16ac4d589f50b163a6425a8b2287cb07cc0be8fba873304fc593853d1e110cee3888b1506760ed48a88b1086772ca40f18a3f0b0a0f3c485890d0e1a159c1ce8399135606844fa816d0a664d9c4298381164e04fc24f853d1e1216f42aa833a87331c4458a81af0ae60e642f590a5062a074c4fa8b1101c205ac2a586ef203e2c8a1d3c58510790e663c0877506f33fe458f405580aa20da181c5f90e09076e371870d0e1e15cc2b3859d02ca4a8429f83030f2a1b0c2ef87050c2e44240ed8bbe86c73d7c073433b8e1a159c33e92190d4d0c5e2a08f088607008400783f502c2309a180c17903d6077a16ec2c3055f45b41974273858a3a74197427184320344161426f8dde453a110c2dd243908569ba87ce841f32941288e4a83ff15347c840998c3e0dc2035c2fb1cad00b618c802d013201ac1378ac503fd080e21e906283ff01ac5fd409980d60a745fd406b805a02640358bdb156e30d205ac2a518bd026610b806b03fe30d2035c06b1826026462582af1dc90266267804b054a0d040358c13055e2f6c61f84cf08d609c457d402d80d6304c101802d026602641238bfa805b02641238bfb04060264127824d016a01ac609820909a213541078bdb189e312c5cf8c47005a070401e856f126e30fc2f680c7108a09dc3a980231dee01645e4420f8132093c126806b18262e7c61a82af0ade311a101c2a518960a1404c824d048e09145fd91bd173d04ce159832e8133026460540c78c9a3c2a04cc0b500d6304c18c84cf17b600b40638133059e186c10188ff17f6094c5cf8413189620ac107879117a231a43a9809901fe11ac062420f899e104c18c85ef105619343c987430cde11ac61f42038412134c268820e8267031c099420197fe095462d413397f6095462340c7826608040358c13042a09cc5ed8245186a0abc7648c53189630fc15280c684030d0461a413380d6304c10a8bdb048a082409982010c0e231c1018b9e84030704150820909a6134410085df118e080c5d582790441080e26884d5007a2ae2099c27306020704150802d067630a41018133059e24dc5e48c3f0132014477b83f31d8d0c062678937187e312c138846b16f909ce10484d309a2196c30185de842b186c10a8259188d085610a8b9e8443133c7648a3909b22e9210ac24500d6304c2e0803d044e134426a820900ba09dc011420f8cb63f9a05ac0b500d60b5c60941ff85420cba0a8c24f124d02d60a8826f063202d40ff828517f62f2412380ff1e2a083a0ffc06b18260b4460540b5816a05460358c13041219840a8831909a62f6c62381ff1876085461a930306820b5c1688c2918a62f24605813306a6093c49387b70601) (ReplayFast.packedGroup 6 0x3da49784acf89662322388c0bb074a072229ec82d0ec214f21c8c71107212b361e3933c88ef190c22b43db828e11da1c8c1b90b3e0f6c84283911d3d2b167ce91291b9923f62a2900c868b23f47698344958702cc2be48fda33223f490a84f080f3368403c812b007a3de203cc2051b4201e40954ab9848e382a55bc043263d2aae039936a87b304bc01c812c83c30f6434681e08c7b18f46b94a7f895a2bda52dcd7f1c860c9471b4a398a5e0e0251bc1f3217528d60928da4924f3bbc4934a17800e004406b474b80a6183c3a54a1382420fba492c3f9124928466508e3514074a4c70149eb98fa34bc9498cf893b7248c17149bb87ee0fe424a8128855304941f742979d3a0aa414b82890546377214bcde7052e3752154ce9d22e20aa48f7429985320cba4aac955137634141518d2093770ab41508e4092ab38e468b82a51ccd18c634386310d49238e05388e2929724741f349498d3e0b44132494385aa0f9a4a0c801065d1fa60b688b90ffe0f9c75f87e891ef161c47b49378a724a52147c28f1bda389c1438e38851f0a3c70e829b1bad0a3e14782891bbd24be35186150d4d24961fb88ff0251248e34681291375245e0d6816d271a4cb2489c01b159d24463c08775265924262568380920f04ac16b86a285330a6448389090516244a484c9071c660a84681490785460a941468cfe9203006400580d6905720ac6b448ff897e125a0a6c147029920c62628fd88e1b20c4386436f90f60dba479c013000e059a463ce371bd60a7c72e40eb81e603aa386c70d1bbd121e1198486903f36bc463881f1b71238e01c80d6918f36bc6d8481f850e369a400c81f1002369c14e8ce6903f367c40f8cdc814b00e443b80a48527240414948bd851635fa45acd791c560c94712488da1fe1f6494e4881a42e21623c8c791116a08aa42cc911120d214e11287e70dfd21161dc9366827b04f40df44e980723c5a149c4e905260aac8af429399d60a4c67d483198da375c1468df490571bdc1468d6e900f296c4038bae86cf0a7c1b3480d853e3482403cc1b053e3132323c0890c8e09aa3f5c6170c911f860a38d6a8fbf33b41298c7a8643377c6bf83211c6d1f6600c800b019d1eee93b8ea51c111ede7a980928d6f1adc68447b1801246aa3d3c0a71e311e960be90788f471fac6ef47a1854a37d2196c32d1afe1e761438d788f23170c2e2903305051db60d8901721491d9e2fe8eec8ecb181c87f47539c7639bc14f8dee8e9b09743f3473f9fa641e239ec03d04451c8e1fe84ad21591c3e1498d848e1b319c70e46f79af635dc14f8d668ddb051c29c8af28d73043c0818cc68d6f34d414f8cf08d530eac197465f84ea0cba310d3330c1518660b68533070116762ce8ab08c171b8c04a872880fb07cc03e819e8be738fc1298df28bcb220487345bd83d205e47d090308b5f15042d745b9875e078a2dbc6ff1fa60d2c1a686371e1e0ebc2b645af86960d341d7886e8b3b28b45608a7915be2af41d091ad02ea08541da89e90e1627b4572814f15b623b44758ebd20322f722bbc1f301064c6c13185fd04d115d624a84970cee036c74b87208ae70c4498886b11fdd15560a4876d1f3d14f605d8ff28a4b05d41c04507911a1dfa276c1b702da4172274c9011bce388c1488d108987059447983488723144c1c844939c86377c1918e368913144c32f8f7c88af422c759870487e73bc47c48f0087333aac8b0436b8bda00c420143638bd2095c743435d84a2009c31042bd8c060af4776433b851a040c04f87bb05e10c7e36484ec862f284c30c85270a5a285a181c20704120b8a13bc70d0e1e0d8a11dc14726d9077e11d837083b700248384095a2a202520e3c14b0d76364a073c3031f2102561e780e7038e275c3888a4f012a1c341888a4705f6076c0ef85bd0dc62304461859d08ad076e04a80e7038e1c443868311149e291c17d827713ae29ac0ed8a671ac228a42c886d902de0f3c2bd80ed130a0c5c286853d0e5a295c3ed854f101a1a24531431781ce1c4452783cf0e1a0c44523809505f6071c13b88c11186159c345914f04821bb213bc9d703bf05946048a6483b7039c5238711149e02548b58d611451071e1e780e7118623040e3857b06ca28a404a871122a229ac5278d61148d071e38685bd1d7a22f45dd40e78af6071c1b281c70d16025407387110e12159c95a86090732256c4ac910281cf0f3c04a871103b62a5447088df038e1a2c38785670b7a2a9c0ef8a8d08522a8c2a080e704834a3c34f85fb0bf213a20efc5bd154e14c43888a95035e0e8438685670dde05f41b69231062e0dac55141db838e1a2c04a92b5079e16f42c287110aee1c240ed87730eea3afc41281df0b46127c396851d092a0fcc70487110e122cf410a8b5683bf13e429890e516ce0ed45a441db8b7a161438687110e12159c0ed839d07420e94496892b16ce2cd4197853102ea1b640ef85a32366208c412882701b61f04316881105d20b9c7eb822d04ee2d7c1ae8317063e056c0aa90eb0482188c7ba86730d3d077e24f85bd0e2215dc384872d07d614740f98495137212ac1f941db835a13347f4813f062e2e445af8fb11685071e0ed81df038e1a2c04a871109124ad419d4489891205b475485bd028e1c3c3888567125a24ac5b392c71fee3dfc5af872d01ce)) (q (ReplayFast.packedGroup 6 0x4582349c6dd0b2a439c0ba8e728cfb1b9c0be8bbe8b7b191492345b7896202f462045a5851607222bdc5891f3e3cec46843df8dde0f7c60145798e5a1cac29088ae89a329bc4ca8aad155e12942bc4489807224640684421858a490416443ff904a1dd460b4365812a4b42180c20b001a007c102816306990a4634981290cf907f67ba90b8836b15a40ee41679f5215a4180414597d612bc3ae40e5848e37ea06eca65028a03740728eb5154505160a280dd01ca2df40b381b51e722d0c0fe89c9225e2c9c18e8b9283fb059c5a181ad03e60fbc1f6839d07560ecc19790371e4a49da0dac0e5174a05120b3cfe3175d051606e80e5171e07dc333413987820682077c21719aa466c16240e596be06bc06e81fd03d22df414883ff06ca134479881c5027e00ec07289c9017a12c4425852f16862dc41f78bd90c820d0c37f40e581ba3cc40e2803b0a9a3e1c2d0858f03d205e42cf8fbb00ee03940b385b7262e007c010813901de06d421081450a4618dc370848910721a8a268c36501ba07f41488b9a8837056403e436581ba07f40f48ee90ad20d921ffc0dd03fa0a442cf83c9117e0ffc5cd8c210b790ffe0f483c91eb20d967de8b8e85230d941e8857b0e561a24094894f015507f65af80dd16fa07f40fb909f0f72131c25d89c905222a8c5c98b71170a438483f9270852323d406e41fd8b4a2df42c580dd052227240fe8bcb15462e4c5c78597077212c41ff8b8508362d0c5ea817503ea1e241c0867709e614bc2af8b7108a2433a20dcbc3173507f614889c90b4a2df42c58b8f213612c4551841b2572168c0fe8823256a3afc5ea429181ba07cc2688bcb15462e3c5cd835f05222d0a44cc4bf24210a4610a8291164d134661c80dc862f07cc76e40dd94ca285418b80dd111213423fec6730c721a9a268c7fd01ba0f041f3831709761a3435191310bee13444e48b7d017a03741e0858b073a0eac5518675035a09f40e482e70ee6036c75f905e8ffb13444e480dd07822e141f38b7d073a4d94551475b8756444a2dfc007265d134606e83c109a20c5a2bcc0bd0b16114c2bc87fc889712d42d94141874225e206ecb7d062e03740f88a1516be427c5b88683139212bc037814109762e148b58bcb035e2e4c0f8858b0b7e1dcc2258ff88d073e6c2b480ec8b7f16540f884530d061f5438f85be82833ff49988c9281bb2df42c583170b4216944a68951142a2d7c551816d0eb61bcc7978733139221ac05e8899170a49ac25d8b9316060ee43c28b070ebe051c593914d16e212bc037811101be03740a0489982da114c74c84a525161c245e5867721711d6e0b6858b172214e444c89c90eb62e1493584bb17262f2c58183b90dae1e043c18789160e1dd47bf8867027e051c7fc8afd23ae1c84593839d065e2b6c33b83f10d491d6e5c8816d08e603843ad888f17c6236c034841721a62b6a44cc1f91f72131c8be85650ace16cc5b8850b11322e149358b930dae2f8244cc59708a610642508bf31faa2e4c5e586d7247121ce371910c8d07129444945a5835a06bc547439181e23b14173431794ca285418b8b7d0b1e2e3c2d283c3072221cc4e480bd096206dc413882d1efe1d843418b4326f24524593468397363f247aa80db25662dc22d2cb8f0a662df42c583170b4a2e945518b43035a1a0c5848ad3164d1a0e3419149076618622d2cb8f0a660c5c5be83bf175e3d548a48aa307ce2dc459381ad075612b40a39191065d0c5e5328b5f142a2e3c18b89530b4a2fd45e445a58a6606bc5be8bc70b4a2d0c0b786832056208c41287c10eea2fac19783af1dba2b1c0f683b313923d6c4698b93027e2b6c36e8643042e09941a3822d25451a0e5f68b7c8b4b2df42d2832f17d61dd4412902b093e12b444c914d126a1a0a5e3c3c91eaa2b1c7388b71065e272425688c892a72e3c18b8953178e2fd65be8b271eaa2bdc2568b7092a72df44a98b4315460ed430c8bed893e12b48a68b7092a72df45518f5516e212b48158619104a0ecc3ba8ac717d60cba18bca6516be0c5c5c78953178d2f265e48b4292a72e3c18b8b7d0b1628545a1816f12a6272425890ef0fb623243a38adb16e20cbc034864517f1254e5cd89532056208c4128ebf0eea2f545f583d103da4ccc1974953929e254c25684a316e21d5c5c24317862e2df45c78bed17362fc604a904497db2e6c0d783cb256a2b1c0fe832f07461eea5f5c1af253d087610e826a828b05141ac4be7879a16f25f1cb71147a2e125f0c1b10e160ee42ba4bdf81c2106425490da97b7051c585469181b6417a13bc2770d2128de1e3907881cb253c4a980e48b6f07cc1d883ee86f702547ea4291a14a1e047d78775076a06bc2c283ef1dba0e74197876d099a07241bd8afd05220a2c09f82f91392367c51b83410b6d2f665e5813f0b0a2c9c0b38c1702fe1dcc1d987c91f312f565a190a515452bf60d78afc97a307ec1f74bcb8e162e4a22bc6430a92115a5e4d1ad164d2f1e5938b43235a28525e1c3c702fa153437390791f220f9c07386af23452f0604a90b8977f4c8c1b64bbb893a04a25d7c3d717352eae1e281a0974b44745cd4b9f8c823d4c0a2ceb30dfd05060a2814097372e4c3978b908d070f443414b09a23a2e4a580cf7d0a452bee7bf937895eb3df47a94af38176070a569c6dd0776) (q (ReplayFast.packedGroup 6 0x17f4324443b8cda32d40838c84871f00f456e421188d611a47238c051c9101160228e38812f010c39b80d501a2387c1428097071d031e4bf83e680eb2a9c3978aa8808b011434f405f82ea2efa013c02700e9016e02d808b03320fba022c045018e15bc63f800104c200f42fe82050d46017c0938edc80bf11042738713011e024c1f7805f00b606740fb84c9089212742b8886d1efa1faa0f5c1271b8106d60f581b4818f1a8c21d80450422131476980fb018d00b60168bb48193349c73d8cb31cf2353c152824d11cd031e68b8955194e39a473391051cc2009c06485ed0eaa1d0c063497f879e2eb221dc99b12fe10ec351499b808a3b4c4bfc211053225fc1f38c27059a266c6534c2785a63052025c04b087640ea4cdce0b220a09344cd4c2398fa04346554c15982a31f407f8c8492ff084402286451da6345c6539105021225fa14cc2c90531306e8838c7c982b040c0848cc4908f042465d42118d3e211c1088847008a098424484410d45304e04780930a9a21b2423c8470d46300e0928dc0957309741724847808a010c932884714e7034405182e4946b09641268e169467329c1268e0a8d631ac41a54833994232ec64e82ef0f5a1ea439d8ed11065225676d9292908f0114021884701aa03440088019003a028c48a8245179a0f1c44a49159cca09646534847808a010c93280d101460cea3eecca11972027c642433b994e352c733833b1c4d1e667188cb71cfe0cec6a94045808a38e2306c29f1cfd084609186a2808b0114438860d04222ae46f642118d3e0844351460d9bda01141298ca68beb28cc12982471939011635188710bea0114652803904e6029c3064045808a1a8a3cbc03918291e3655f8d4e808b17d41398871014e011465d80390c1b048c06840458bea21c402281250246323a022c5f504e621c4053878d050a03440128039008a326465c88470c9a17bc306478d865e3c5c01c878b99320a7c65c466b8cd61e5a2fac69f10e217d4351466d821e040c6a84613822e0fba2fac5f50cda1e2c3ee43758c2624541ba478b98260cbc14f8a348cdb014c5e182850cda37847278029108e1e2c3cc8a728cdb0a143368c188aa74a4c3cb87990f1a1ea42a98c031a8130667418dff252600a477e88468cdb0a1460c8df91c0217b432692930f2e20843364c19850a00a477d88468f271e4c6e945f58bea306451aca3501a930662fa87dd065e0a7c609c0d5024a372a3eecaed1b691e4e703829f1c3117d66098285178637b460d8e610bea00dc3c987430fba306260dcd4f1a8e3bec01b4c199c9a3be47274c15a33609ca609c28504e60b3c607ce071ba6386477d85528fbb00dc3c687ab180508fe3ee8402837717dc104805d0a320b3c01c8f13037608fa605c6071245139e02c84e68423017412f821098130afc9a64c0588763b4a108c03902460842601c10305e1139e08e808e8137026c2734bff8c024252282c5290a09112e2a1844a836b05e40da4bfb95320ff4551482b90562e0a5fac5e3106d20ae5ab83b915391c3e05d8d9c89e30d0419f84f08def20ac37b82870e1d2fce3ec928c97db151c0bc90068f430a743d04be3850a0ec242fc22510be088a5ecc5c526892f568aa8a1a97973c9c82f40a9899e02a21b7c17d0dce434433e932306de4002163c119058d2f260a4884e978f0eac89b4487879a121a5d2c6bb17311bc671c829d1bd9077e37881de90b7216c9074ae9994a39242168e46918b087c026479b994a03f46a346798c2608c43cd8678911f1a64393488b842e099243bc58917491cae0a4872a90df114406d9260825f49d409741b5836a3ea20edcdc51189060e29d858d030603440ed888a88bf06b444741e18ae2117a07bc0f703c1039e37380e68f732ba443747a787ee1ee215ac2b50f4d0d8e014836286d711ac1b546cd822a21da15bc2b70d9923462c488d09787011482048b7896e22da5dfc3b51f69297626b8ce488bf159422f44e18c0e138215dc2bb01a928ee2ff8a5c91e312a447842cb9902322c0818a3a858b163429d82cb058a029c93646eb8de21baa054c0a924d91bae28e86eb20e915e609f8c1687c340e446540f387c21a2c6de80f30af12eee29b935e975f11442af4b7188a62dc25b9c7c716e51ee62e385d90f71055e25888c881e7057c0ab80f28e270fdc1fc8bba88db19a423641a98e2606a42ef4ba58b162df25cdc1270d4d2e4e09484bf13751c0e29f86c30e052e464918f48970b4a242664b71894241925afc53f17a52abe3638aae968722a449182db21f92abe7e98aae964f3d948454b0980da01bc56589ef1675187e30f8eca95b708346754aaf8d8e2aba569c1af04752abe0ae896d1e1e343c37f4aad9a7a2ca2549c4ad2051125e24b812890bf40e442f4a8f840e0824170472b8b121caa537c5930ee5285605e90e88b27164c865472d8e5a0d224cac1ad035e2a4a2bac4bb0ae9254e0be86e707a60db24a8c159043e0d1a4a7c385070e0db24a6c69b10e124d625d81e691b73df455946e58dca1b8441c440da1aa413420648af82920e62427c0bd0731187e30f80f71d251ee649183f9226a04a2089c4af00e2044a1ccc39903850f762338b82847b0b3413141a787ba0db41b88307047a213a03bc17b00ee069a3aec7d7050110de31184368e5b3f7c1a3472b9e66) (ReplayFast.packedGroup 6 0x98c012c025006a1a9c02a80350d3e093c0128045012623642a4918f0cba21c201ac025006a014c1b5856f18fe0f9c76e82d502420a621b5c87104e6048456e4053804a093c01a8641012601161f3854d0cba144a01ac24f004a00d402286a300a6015609383ee80a7127c320809307de0f9c0f4802b87660f1c53c8adf157a2b240ba8a38805300f490a4025804a154c92380fb006a0dac23286f30d021a1c2f782f50f5a06f40158c9d1c2e00a43158ed3085e384a015c2f50f5a1cec3c786f300aa20bc0298e7f046216d42f18ed30bc239dc16b87370056354c76f8d2a8bc737f430691e48aa700d4012836b08ca268437986810d0e154c2f786271c32327470b81090206178c67c8d4300860b5c8478e03050a1852313c6f300aa014c08185e105ae354c5fa8d548bc31bcc14c804304461d5414285e105de20dc3d58e7f1c62208474a4055997232dc30785e30c4e015440e8c850f660b5c177828d194117be7268e07194a392c0298bf48aa709cc16b85530bde32740818d428bdf17bc0818d411aa6355414f8c328bdf32e464c8cb70e8632122a9ce4d1c0e329472580530bc62e82232c025006a45fc4cb443f9c9a32947258e470bc610bc015874a88433b6c417436b8d3e009601a836b004a1a6470a8c9d1c0e043c01489a107ce0fbc21082d5053100a67038e190f2600a46e9436b804a381c01a80450d46093c379836b0f7e025c4f4436b806a00947038c9d06d61e4c607441395ae129c30c4025806a093c012841307de30c471c8699120e1086530811705620cea209c4130d3211944368c3108422982209cca513420f9c34c8e49020a0b7c6a34025849e1bcc01a80450d4600943df89e91c72025e07d849f07de0f9c0f683b305ea1ebc40d8a790c321cca012c025006a025c1b5c03507ce26841b58c2705310dae0218a61056229ca04bcca51c9e3934029836b1c8a025c14c8d07087e2682012c6a310e20aa401a8e3910e20f9c01284130bde47c42a945ef85a609ca2a9cd411aae0a7c2a9402590e209cc0538cb9004a0342232c469134110fe07e82d31a8d104e3518bc3268630621b5c64d0e3e19e2127c035049d00a60149048804b009464c878b0bde3bec743424f87ce2b8c56f872f079e2b9211fc24f1cc9083e6228de0822b083c127824d196d00d601a8e0a813f2c7c0a38a08806b312401a8c451c72093c7328ded1cce15bc04f829907ce0fbc093823e813f0a1407d82b1022a389c6a5879f013d08fe16a86a2833b1cbc5c140359c16311c01a8c491c72093c01e83ef186a30dc7328c7f0c82024c6098aaf03361be406e84131b1a39ac26c8e60806b311c62480351c72093c7328299007a016c2fe856f18fe0a1400083e707de345c7338c3514fa352c07f83cd05e607ec3d6819d1d9a1fac211843f06d6398201acc49188e38e41278e65007a016c53085fd156e0a14158800107ce0fbc7338c351c4e193c1e681fb033a066c30b87eb1b1a22ac21184411cc2398c2f68465006a08fc3374c499c7209346534c479c1637b4622c2471c7109262fa82491bc1009e029802684a309446d54c438c0e1bfa128cdc904a2323a3dbc3590f6d2c0631b854d160131067838d40987f3a047838d528993132465d4c3b998a350c6a9847d1a810d8e23e860f06c631f22f4c5e91b5530ce3078362985f37b47328257194d17a66708da508fb183c2f4862708fa478a1b1c5e904ae41441b144c999423c1c64243d5893a0f542644c2d974e2dac2598b7e8ee3010c39b80d501a2387c14280a30c9e1dc46a34c238a760d12022c0451c712e868e1883684930924652479b8f36341a519c1051a8d06660ce81990a4521b6102820904e512260928edc889330bc06840458892011424480fb10da28b45d089430532010c111828505e61ea47688a330d4e4ab4091811907d61f7416d8a34946701145d089430532010c1118ab71dba0f9c09082db14652e861398ba115b9241e4838298974309cc43882d11859239e35e879490db122422480450c8628c41f781270ae1122622480450912239c2a28c330cbb081434681290d021a1c1f382d5053221b437f865d0e01239e02284890892261451682eb065e30c410284218d1a04a4340868707ce0fbc16a83cd084207ec37f8fef0cbb18dc7be4489889201141f385130912011422483e70a26422c1f78c0b079a1b8486081fa8a270b5413944898c861a9c25d812910ae422c47385130dc2181c330865d0532010c06a8c3b042e3adc3684449986601145d084891846131c0fc86a7213e1122611cc23008912265d08c33008a308c516898507ce0fbc16a82db05be07dc14c8c3f0d4e1dbc2608488987f010c34c843b11b20342611c68b17592e8661980450d162eb41f781f9130a0f9c1f782d505be0a645d086a704c210ea234c46918452e860fb869909824cc45d04c3b8b32169c8494c3384e6250c0224c31928609ca617c03904c530b609085f4985330a4123824f1bf930a66e982551c2d302e1028c0a8447298411182270d8a1bfa5dfcd43048e350256ec2d507d517362e686fe933715247c3497f9cee353c8ec8e1291cf081437f88570c0e3df2436c2051eca49023aac205044e1bfc48a88ed08433d9421047438bde0152306c60d1bf918563278ee68ae32e841f34469821e042469444498c2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c14282b91a1e023c12286430c8a29f40a880e501f600bc17987ad0f1e1cec10780371ba6380455f8d40841f384c3c68e7a805f37841088d471c8e00bc01b917525fd03965d380e50333043407f8d5081cb08446168e48811f06643df80270412000c32d869b137617dc04680a3050a0ae46878199011e18bc2ef8f7d01f6009c53e83ef07ce239c0a881ed0766037407289e905ea28b2047c0fb004e265c04780e581ca1d64233803114fa083c17987ab0e9e4bfc5df4199811a000c0518d0f004e0ae4142869b14fa05440cc89a1145a02f4568419981ca1d64233820f021a270a0a8cd071a5e33e404789571989028e00185f71dc6009a04dc65b1e35023e6838cf9048e33ba046c249011e000c01386430d36023415c8469134204ac53e8026811b009c047824900061a6c32d808d013604ac056894a811b009c0018643134202341f3408f84c6023a04dcf1317522f5c08b82e8811f09244cb408d8cb62ea448e80ad00a501661ac8bef0119009e0cc80a30006054401386a5011e091402c8285057e345c04d8e3885170f340fd405982a2028c0018199065e0164130c3751c71023e01e8603040a089c1f781270f6e1b9400b8129096e023a0ccc0a3000605440138c7f0ade098401e8603040a1a6c33889bb11b62f148f341518006028c0138c6f1146066407d828b050a10e40a881151c0e387c7278ca50fa2341a21cc0a3004e31bc00181990f7e228c5c9820501f60a2c372869b026207b42239225008e18bc41c82850872239c4f48a2d01ba05246ba8d97191222546c0444798de0f9c1d9843906bb3c844f48a2d01ba0bd69b38a78851731bc451832f08720a2c71c41998006028c0138c6f05ea04544d0846b18de228c02981150c060cbc113800700120f9c1e680f908e60dd40cc42f58006028c0138c6f11461a6c23484391341094601e8603040a089c8f386e50e09046632185ce822b045408c8e068423391c2338e48805b00b460e415182320bd40a84119822a046208fc8471a5d04766978cff1e0e331208cca351939009e224802680b3302435240278146016407d82e5004e1a9408c811d023e13147698251048a0544108828b05eb0bdc41987ad0e760bd470d882f1d0108467038ca51c9608441ae425184a2265a013c05905ca000c051861315b2009a21dccd11a4e136469840278d3603ec21c89970c8a38e4145883305ee1eb4769873b0e9227ac17a8e1b1cf6009c2168e7c85eb1424501428b85ea1eb439d89eb0516284221ccc491c1501662448059048a38e421c82851a2e026e17787a91da239a404d8e268873122471c832f06eb111c68b405980b208fe4cb8e39047e382a0ccce071c3e393c652865106e9016600180a305ca1224102869b1376265c5d3843b0ce211a401e8c7f24420164000808f07de10e496291bb09a6066435586b088d311a46528d0702163922244c00301460afc021908f05c910ee4518603065e089c175803d1c0e3294683811502161a6c72441519a0e054467c40a388760b74051899907dd11261e782e2814710ec16e82e50146112221dc43b05ba184c172447f887e19d221dc2dd08760b9417180a3079e265c232918f08d70b8c4d083c1079a0b9406d8adf00060a14235869b11da23ac53c8ac115a21b940d8835909da27a2235c6a50c82110c7248cab1c2a225473e446581aa0b72221c4b3159110fe2ff8c7088770b74124843b024224146d2443b85ba092421080030d360b948ee8443087222ca107c20f1c0d039672480e51c2910866148e072386392a124c2490bea381a19dce4f1c3e351c724847f01c509ce4cf83ee84cf0d640fd4035922a38e2001c003006a08c616d83e6806b000c34f86a30462097401a826705321584001426794c2122455b424f85b20f9a01ac0030ac208c434f800304ba0a6489580348463000c2b082728423391c2178e4a808b10ec0228ca481930b3c3898207059a09da01ac5bf1799009600390ec8007382c01a800310e20094064826117360fba064c02504d2000c438802507ce00d414c824505a603ec0958699180a08440a880c904620bd43d5874f049e321444a8d56849f00c44ab92ff08d63a0a108ce4d1a0e351c7238e4f042217b455f864d0cd500d6012800310e20a6401a826107ce015616a869e806b009463780350d3e000c4a1829880a730543cd403580060a6453e8025000621c41f3826100a6305401a405390e20f9c1308ca51a0e351c07e8035879e2e9a001c025048a014c01a826107de04840014035804a00d4321826480a700946378035806a284c012803500a60994122800280a700941308796806b009412280350d4e099c39b805301f616f408c8ed3087e0bd43cc87ad0f521cec768882f0fb9014e39b804301aa034414280a300a900d601282450c8a4d4c01a873707de014c09281170676093a1b5c52f1211014e01280350e6e010c3229353048a035406882850146014c1b5869905c90dae127866d03c62e9a127d09d15d22daa001c0d50e6e473c142800284633bbc11841519dde0542118c15118360a949498e8282a331f49498d2e800738e417787ad0f521cec76881510b7635546a98bb90c1e000c11841519c6205446a240558086014c02a84210f31015672687710c1e392a029cca505de1ea4768919d0fb901165198e48806b) (ReplayFast.packedGroup 6 0x5b40d6858902923dbc7cf40518db2408a027c33506d900e619a8f62806f0e2c56140358b0e4dfa019c06f14ad00be083810d18e500b60858cc0804f160c5494003804e093c001402b8b82025a001c037005e00cc0158027000600d402e802d114600e481391f700b608c42a5807905ce0f3c1e3899700a2013c91f402d804e00d401b802b0006035c02e8603071e00f42b691f700b648942a58edd000244ac8dd802d247d00d601b802f0066000c01a88a3185e265c345911d079e3c4c1734035806e00d2027c2011839011630182bf0ce900de01380330056000c022825b07ce0b6c16682dd0d4a035412282850ce600dc21e91e0808b00bc019802b0006078c5d3826b00a60afc06a403f8a1a090201bc03705de38e2017c0330056009c022802f00ba013c813803e809f0174800854d1f0e090a01fc003004e00bc02e8045005600cc01f871304a20b7432d8207009e024a028cc5d183e0954600404f887e2bd201fc05d05a201ec8009027071e0b72017c02b0006013c01782b901a900be022802b0066000c02788a3185e00bc8958713004e081c17383cd08ca1b941ac803e809f011401ac0330056014c01a89a0808b000c013802b0066011412d8235040e0fbc1f382db059a1c4c35282dd007201643728aec808b009c019802b000615c421f86ff1f260f9c13582cd0d4a011415f8da10cea1b1c32c8ba307a90116122805300a100ce00186950e261a6c01985f7004e186c015804f0c92018c5d38087008a06ec43d82e680c703241e782e6809f000c34a869b0066009c015912b179a146402780451342018c451808d0049018e0198027000644ac5e680070bee018c11380d680c700cc013820700061a54389802b22562f34031800700ca186c41c84d30136035e2b082dc8137000c33886950e260acc91282e700020f345808bd08067009c12f802b00060f9c1e7869b0c8601145d3402b805e000c019802b1146026c06b86a5024604946178f37132d035e0178925005600cc01382070006186c2fb80e522a23dd45e68727000e0044374883901ad039600185f7005e00ac07283c705ce196c15c867481cb00cc04d89970006009c34d802f0056228c07d8bcd0a32013c072409b813600ac01782a90d49026e013912b0a32009c30d80332256090c02780030d3600bc01588a301f6026c072ca17011b0a1415c833b05e61ea476884c904a6023204dd12b004e00cc015802f01f6000c320869b0c36228c121809b142d00fe1d983c1007d026e0278007050a0ae4208833b006e0bb204bc5cb0ce900ae04b8033004e000c1f383ef079a026c352849f098a049c01a802b1459026e34d887b0255025e01980270006187434b86b3025500ce01780970066300c3524033812e00cc013825d00060cbc1f38ba9051d025e0178027012e000c0178033048a03ec095869b04d6180c7718050806700bc0138033012f097c0f586a48067000c0178033004d014671c8e691a2e14247134033850a091407d83e707de0b3401982bf04e604943229353006e0bc46a5833b00a2329201bc7ad0f521e3c768808d006e39ec6a78f071c5902367008c411bb100ce12280fb05ba04ac12e84c51da638e417b87ad0f5206f43a48ed1023a132404680970bce10bc0198de51aad025e73d85091c59023661f8e30805f08c4013c0270d1600ba043c08d0882014a03cc2b909d100fe1ae859c805f009c00186950d2e08441428079048a00bc3798c6f04ca0afc159809701f6021c91a809b007e38e417b897f0f5a1ea43d581bd0e9e03946a98d51085618aa04bc0030d2a0f9c34b82df00060f9c45483ef02a21b941e68266810f0fbc08d8268805f009c04b8079048a000c1088285004e1a5c34a8115011a2e9c04d812b010e00fc01782b31c720bdc4bf87ad0f521eac0de874f01ca354c6a18d510c1e179c215862881cb00c497f84671c5e16ec70a402f805e0bdc4bf87ad0f1e00dc6e98dfd124e3502046c08d0332039208ac079000608440138695057e099203cc02700f2025e16f83e680f3000c1088673004e1a5c34a8151012e0afc159823f04520024005803d00f2045408f423f8006025c013823f0d2a1bfc35f8c0a847f000c0138695047d025e0018211050a009c34b86950842265c379824905c20b0c04b89a122560b5413a83eb03da167204bc4211876025c04642e1804e000c34a8421042209244cb82b922560b841e683c10b3909260018211004e1a5421088eb132e19cc37f86bf1245026e6838cf9013634aa108c003004e084400180270caa1a54210867504ca17fc37f8996842319549a4420f8a7e1af437e415187ee0fe424b408d811a3312013c1e3004d047e02989a081cb351c0808e48812f03fc04b408d9a0e041c6944027804e000c04682b31dc9028e0089140812f10847038de108fa392a046c08d04ca023421086a5004e000c4cb86f301460a1415c811f0f7e025c09385e91b91025e046842113d2000c01382b9050a265c37980e5132e1bcc04b8a2c823f000c051802705720a140468421132e1bcc4d0811f041229f43db87130dc9047e21080e5023e0544084889519f1054664c8c9d06c632da072c4211c0e37841b18e4a8147023421089970006009c32d847e8137249c662408f892202ca046c02700060234159809a811b023401380030d36)) (q (ReplayFast.packedGroup 6 0xff403c91610aba06b40d78805152a1fcc25e846f09422d720a8c14909962d440d7870b14f6073454c8773097a164c5b640af8e2e037450480af16ae0ea44448b1f1fee2a72057c71701ba29ec3418a9c80f700dc4e8803700ba0e7436b89c30b1601ec4e4903b1d6e456426084bb03e20f8c4b989bd138e264c29c8453083205b405789ab0257051c69b40af835a270c2c5859507520ebc4dc832f01aa1c2c1dc80c1176e48e203dc05d006e270c2c585950996135c057909f137a01ec3678f4d24d2200c09585470866059c4e3899308a6136c0d6871b102904ae4d584d7013625ca03dc4d7213e49e44de89c3073a0ea41d789b9065e03540d780c100f201ec4b940af80ba00dc0fb812b12e501e61fe814911a23aac0e6405d94d600dc4c2871701ba00dc4c2805d13a601e202eca6b006e01741d48985145229b452f8a4f015e274c4eb40af8e2e299436f8a570dae07e40b684c71f7216cc2b285050a162f84531405d806e1a0c4c24037873a01748ac8eb703e20f8c01b80af02a208441d58a1b154e2e645c08b2d16ce162c4bc4211a076163429d80fb01aa0f8419789c1046203ec50d8aa717022cb48b19365035a162c11d8b4917122b8c25a81db0b6102be01b805d1d6e07c481d9159073a05440578210846b12ec5924211842202f411a8a8513c2218403784c1153108465048b1f153a20ac49b40af806e054402e8eb707c607c481d858d0a76456426780fb075603541f0832f017608c41ce832f017608440578235a6ca12ec59186ed141902be05d839d0b322a144f08aa90e3e21844748ced1a0a348c081838b07120a7c0578697199108465048b1f0dda2a720a8c0fb00ba3adc1d780d50b1a13c41d4803707c607c429d903b22b20e7419780bb046220ac2c5849f098212ec0a8823526ca08441dc8b8a846b162c5508a95155208fc0d7870b0e3e224a118c55b0d6e4a3c771403780ba08c475b81f1207645644eb8a2914da05b401b8a4f16061e0c7bf84c10f8e295a01bc58d2076133c07d8599075603541f0832f11d20e2425d80368463017475b83e303e20ea41d78a5f01f603545148a6d149e0cbc1dc80bf1a31017602e8a6b04622e040fb8547073a059c553936508662e22118c05d14d6037443b839d0462037443b8a1b17022cb40a4852d017a070c427877716ee3dfc4019147117213745a483fb046a49fc0f883c91eb2422211ac149109e2ddc9b2812f24aa2e22118c4cb073a0ea41d78a1b17322e0404b8b67065e2fac0f8870b035e20d43b98b770b26112c5c441b5a13e12ec54d936516dd0176118839d036a017406e823503ee151c2d9825102cf0f340b34251817a127c295909f097609449b285011645094693f8bfb21be2a820dac05d01ba08c411a8251075e0cbc07d80d503ee151c2d9839d097606d45c593651551094602e823101ba08d42ac81f7081e0ebc19780fb01aa0ea405e80dd0a8e16cc304857f097609420dac1f70a8e16cc0b381b517da0b4c1a1833f05261a6c57542518996338c1fe924b16da1c2c0d78a6f17d508d60fb85470b66127c29586090ad22e0c11a8b1f1fae12ec3ff8b7b1dd207ac54e423583ee151c2d986090ad20ea45ab81af213e12ec5b58b7b1dd22a7456681d9167908c602e81f70a8e16cc24f80dd0c1215fc52f8231147e1aec84f84bb14ae49ec531926908a610c426d88050c4619dc3f9846d0d3d08c652f81f701f60ebc06a832f017e427c93d807b881e346a02ec23104a202f406e839d00ba059403d811f81ba14044fa407b817a0e740a481c30a02213c3bb8b191efe200c0b488b915621bd43228d8e80bb01ec02e8a1c80f70ebc1978251075203742658231017a21dc1ce805d13fa1c2c0d7807b213e28141fe8235141a12ec52e407b93fa06bc385859503e249dc4f0807b0ee64d9475f87d5141a21bc18a405d875e0cbc07d825101aa03740a4805d073a094406e8231017a05240e18777100622e402c86f51efe05a442781f1023e29e43228d1e84a329b406e823100f214ac07d83a9075e275c52780d5065e02fc127909f03e20f8c51483b91a31093e52b927b00de12bc01a85d1049312ec53142319706297c5be839d046206b48d38a09163e21141d48b568463297c5be80fb073a282454e814903e2427c5b5806f046206bc5ab83ab00ba0cba11fc0bd0ee61fbc0e1925124b108d62c987ef24b108c606e887702924022114c59702ea1b6473990a484232d4451e8b5c84033d9c47841eba5761c7c7ca41bd9f223a9c35a81bb90a203720ccc0bb0d5105fe5028a0d13c227f419784a90aae2bf44fd87730dde428a0a8ca1d13fa2814506832f13c201ec0d784a901763e547e1412f835a05b406b412b81ba0e740f889d102560ea436781651e9a071c4288a848257264c42289b8823f07c406e811f0d9e0594091c1c71631047e0a4839d07520ebc36980bb03861dcc75f9209153101e6367816500f104761998264822b1c2c1be410d93262a8c54c8a9d154214ac05f80348217220447440eb8a5a05243de81c281cb14b40a4818e81af14b445381490f79032603f812e813705940e3409796ce286c4228aa6811b036c0d6831503a20ecc88a40878b92176c365830080f727f41dc89e080f328fc0e389d680c703a442d405d831602ec66f8bf31abd016e0bf80ea80b3) (ReplayFast.packedGroup 6 0x2f45c18eb701ba03840d689d1142a2cba070cf4b006a2aa205ec037011a4b8401a89d100f6023475b80dd013603841fe8423017a048a070c3af0752026c03d808d1d6e21dc06e80351e962a7c4e2813116b22bfc5058afd159a1dcc8858b3e813700d404d86df16f1026e01a89d1011a038403d8035006e413c7a5839d0369023603d80351e960e740fc809b022627440fb8b8302ce02f40d6936503060234507925f01b9060e05e858b035a07243bb8f7f26ca05b45e48b0b01ba051c11a903a82cf02f40fb89e3150e01bc43041138136108c1f181f903ee01ec01a8f4b006e0e741d483af0092035436980dd081a2bbc08983fd073234cc0a4897513c627fc9b281ad076a0802089c09b03f207dc03d8035141604c44e2409b83f207dc03d80351e9600dc1ce80e10136162c2a2844d127e2a6c503893d137e2c6c0d6936504762dbc56584bb08ed026e0fc81f700f600d47a58037073a0ea402480dd089a2a6c50389bf16a64d9c09783b5161101ee5368035873a026c089803703063adc06e81bd00f608440d68167006a1514970897313560dbc0a789b322c21ffc40487c90efa3ffc95486a9137101ee01b8183006a01ec97089bc837b00dc0ec8183813606f40c181f903ee059c089858b006a0e744b989ab0a6e04aa0dec1f90379060e0fc803500f626f20b3c09b006a044c1d483af006e012406e84cb03b606b403d818303d60ff47978a2f02cd08460d6872a82cf162c4e389b9065e1c3c385816683d73cbc4de41db806e060c0ecd2e1037b3d2c01a8992830700dc02480dd00f610341d783a9022600d404d8f4b0a8a0e740fb81f907c6035436980c1030606b493b87731d7e439c0de83fd00f234cc1dc896e837b25c40de89ae8307263c457896a822700d401b8f2f1385023687489f4806b03ec04d807b006e0e740ec80bd011a044c75b8a2f01ba0ff45e48035035a4d942f290e902462c342b189f2806b0e7404d81d9011a00dc0898eb701ba2f241fe8529145e02f407d807b1e96213c09f814f02462774540819f00d200d2091ceb7006e0ebc20687e48227023404d81d9017a03ec03d80370a8a0e740fb81eb035a4d942f28ff90ef21d7c091820101ba40ec2c6804903b6060c25d89f917a6308c4f387df022508067fc8777100612bc07d854511ee1ad47c8908b13f2024c4f284bb00e232aa0f5c1f71e962784091c1f7011a026c0ec80bd01f601ec01b839d00de2f2406e804903b6060c63d408d83b2026c03d8f4b006e0e740468eb7145e048c10881ad26ca17945008563166d048e06e80bd0a8a14b40a481c30eee3dfc40188b90d6a3e4484581eb26ca048c59b408d83b2026c03d8f4b006e15141ce81f7040208c44ef81ad26ca17947fc8a0113ee1dcc25d8f910dce039c75f903b0b561b442b286af011a494a118c0370a8a3e1c1f181f703b2026c03d839d042206b49b285e51ff21dcc3bb8ebf1006417c58180db0462037481d8dcf09762d3459b89311f22039c35e8b90846322e409786b500da3e448458ab4842301ec7a58a98840307dc04d81d9017a01ec7a580370a8a0e741d4804901ba2814296814903861ddc7bf880311721ad47c8908b03d6048c4228b3083d72a247f08a7083b3026c070803703d63adc06e81310a5208040d68a2f16f628240ec8563167908067a58a9c83d707dc504803701c207ac06e903b0976012404d8f4b16f62a741ed8b1e83d707dc04d8a0902633d2c1ce806f025e2a72070c07b16d5026e01b809b1e5e261204dc09b006e04c475b80dd209e127c03d8f4b01c228bc265859514ae275c5148a630a52158c20c90e1148e2f943fc40e1945e27545298a2314b2158c29480e10832290436e817507760764761855d20c9026e10080370a8a3d2c2ca807b0262413c24f8eb701ba132c2968a2f03d6295c93d8a6300de026a100cf4b145107ae5298a2314b205b4070820108321b54836413180f6297c52b84af1e9628a40f581f7042228fc51e8a63097640ec09880dd24f605940a58d98842300dc52b853714be03ec1d7804901aa0cbc06e80bf049d07ae0fb89d683bb1c7c5db41cd835a2f2a0e3ca5f167a2c7c69e8b5682a32bf479290e682633c0c93186a682470eec9b3411f8f82269a057c6b50861026e0f587e3252101ee226803680bb1c2c5274037806e01ec4e98a1b00ba00dc4e98717023e05940fc84c70b66142c7dc8565015e037436f807b02922ddc04d91610ffe3afc5c484bd11fe1a44553411f806e274c057805d0e2e037436f807b073a0ea41d7832f14362ddc03c81af16cd02be03d8b80806f01ec01b89ce813712841fe84d7266e366433b8f0324c61a7203dc07b13a602bc02e807b0e2e037436f8b8316f2287408f86cf01362cba08fc39d07520ebc5b4832f035e01e2057c07b13a6017403d871701ba07e436f839d015e05443678165024627d4903811f140a053c05b84c707fa04c48318d9a8247017403d80af0e2e03740a486df02a2048c8b087ff0fea05940fc84c71f7216cc2b285690a1e071c0e6889916463fdc55041cd894235920e3c7170d9e07e425e81dd01b6071c5b88b2282471c5c0b286cf024603720a8c71701ba132c43b86df073a0ea41d7832f018205444fe8a05035e1c2c7dc83fd0aca059c44c8a0c82cf12842c987ef1d450546060814902a2))) (q (q (ReplayFast.packedGroup 6 0xebc242832f006a0e742c281af0e1e07243ba88250e5e2e9c0db8b80809f1cbc50d404d873a0ea47aa8ea701ba01340278a4f152a27f45a8821116ad013e1d483c7075e00541af804d03f6059c0948ea701ba22fc7aa870b009e046c52b8a631452129c0d883b902da3042027c3a9078e0ebc00a835f009a07ec0b38ea701ba149c197839d13c2275c50681b10f762822026cea7078e22fc1d78f550dce12140c285a90f4e28dc0278093034e0ccc20680d500990906514814913c108fe4998a4e80cb455c44c884101e21a340418ec500ca0b920abc52902ad08d61db8d1883b70edc1dc8a8a82a70d6437281da80ff153420d81f30342054c03b81bd036a21ec31b807e8463036c136923680ff008c03f88db0d021c1a10ec2eb1c75024625f884101e2455c1ec841f012108066548e3b04a637ba0f5d08b179a1bfa0abc1750dba132c2ca815720a5044e089835e83b715347c386ff25ba1a7a0ecc285036a06f432186410ade24647d581d7850a2394916880083870a142b788e5103e1b3434a82e4837b0d6437f8343218d06d62a690b30e6a067a052c179014a41ec0cf41ab86d20dc419a90c68307129c58288292069046e75380dd0dce0f1c1f6839d035e043426f8fd30dfe1cfc3b98777009e18dc17c830706660c243e4880306fe248c468826d05ce0fec08b807f023601320bfcafd119204343bb84b321161bfc7bf864116764ddc56541678d1a0e4444c413585fe04d20abc175099606c429484190fda48e43c18483259d04c67ed8b7882472fac5c1411387c607fc19b87a4821b1ad43638c2b01b903ce362863e81db01cc5a840e1895a297a01ad09b006902fe6c28e5309b2395205ec67703ad02ae7cf8f6d09bd021e0e49287219900d61d7832f006a021c4af8963017a02ac55340bd810e45445a48a6b07522d9c0d7839d214a1e043ba92771701021e01a83a9010e293c05e8c39130902f646088c3015628a48a88a47076a005453390a51d7e208c46188c100b203742c08397107a298c3ab8a56810f00d41d4808722a230e42c2839d00f202f44dc892d12562cd454a80bb02ea06b40e487730eea3afc4129097107a2d743ab8b50817b01e42988585017a264c57e8775104a168c2588a9c817b0e740d7858500b2037405790a50f021dd493b8afd138502be4d985b71679021e01a83a9002a25644ad80ab154a021c61c89ca810f00544ad895916c645445a290a50f021dd457e8589007e037203cc3d1263901667ea807b0ace362a01ac03500b228a44eb86db130a005453388c314520f44460827722a201e41d68a4701ba298c0b785810956205c3a38a2d00d218ec10e40798d160f3c03d83030f4e229202cc03513ae00d41d4801502da01645338a6b149e14cc0d888c30b2e45447ea83cf00f601e4523870901ba298c1da90a5099616040438c108137098c1328d0f09dd01660e7801503f64cea01ac0350752016450d809b0db6278204dc9fd002a28641e781af0a6216142c888a122a23f5403d807913f649f438480dd141a0ed485284cb0702021e3c092b10451016601a83a9073a123c36d915100f6037402c8087151a229c7b69098810f06ac0d780ed152901ee34583cf060600fa03cc0f121e100fe3458fd5079e453c13b8567007d00d61d7832f006a286c01a80790b160ea400a8a1912e627f429884b121522faa01ac0790752005401a89cf172a055c5b3403580f2162c1d48015073a14e401a89cb10fe26e443e81af17d61eec3ba89c7104a40d42568757137900d606083a9073a00d425881b711922094496892b0eea3fe40e181ad029201ec54a403581820ebc06a83a9002a2d8c5f587771efe337c00a895b12b207ec8a880f3006a2d1203cc3af065e28244e1807907522d5c4a28947119212ac5bd84b30eae2daa03dc0f301b901e600a8b7e806b426406e4015806a00541bd4037835a3fa47928314802b2be401a837b006a49ac05e801501ba01e401b8545108601ec0708fed0c4619040fb8891015e225a01bc037010e01e404d80bd006a49ac1ce8a1b13a62e249b289ce810f01e401a916b010e01ec07081f71109021e04d803522d62a9a03cc09b006e005406e80bd006a0e7403c885104221ad4424808716ed01e600a80dd006a45ac05e926b00f2151442180e11fda188c32088cf015e235203cc09b006e005406e83a9006a45ac05e839d132a021c03c8a96813700dc00a80dd075202f401a839d0de6021c04d88f522d649ac05f8e6d1f7102fe2c5828502fe25ca04dc05922d649ac0a4809b1f72131c0fc85670b661434393867715424cdc54c409b89ae062c379809a810f021c84f4015806a45ac93581290a76163438b868b1faa48ec1208015234102f601a926b025200dc1ce916b153a25140708b8111ea02fc50480bd1d6e1b241f1827681c300d4935812911f902fe01a916b153a0a1401b839d11ea282405e903b1d6e163427890211de22bb41f985fb15d502f602c80dc813727844c98a99154e01bc0864037806e4cec01a408d817e261203dc07b006900de0fc8035011a49ac01b81f714c6261452b8a3d13ad021e7d18567006a4084260854324d604a40fb83e3010e1ca413b851d0c724932046cfa30ace3f5401a407b8dc63ae4421904f0ace223a01bca2922d600d601b808d25c201ec01a808d0136) (ReplayFast.packedGroup 6 0x452a048c15d0b5d021e11687f680ff00d410f834f00820b0a027c3cd03da013a032c0352005013e01a83ea809b0e8c00140398a6e229c3b987771efe200c265814911a2202c213818e806b005401a804d172e0ea41d78b63065e299c03289cb009e00e40f48aa5010e0054026804f007207a455283e3075e299c19783a916c606bc01a8b97073a044c5ca86d700b61dcc048405b87721c2c75f87c910ba075408a88750e4100e602783e3002a01341d7806514ce0cbc4e580bb07522d8c01a8b9700722d1406a82348073019400a804f03f60f8c02683af14ce0cbc4e580bb07522d8c0d78035172e1c2c01c8ea1170e2dfc06a88ad17d612943b9859303ba224a01cc05b01ba019400a804f03f606140268a1907c60ebc4e58a67065e0ea45b18b7500de2dfc0a282eb15be40f47b182330072143419b83330135016e0328015009e013450c83e31396299c1d48b63035e0e7445381490eee3dfc02d8b7502d22b7c7b182330c8a047202dc39d002a2f245bf404f802a01341d78065139600d45cb83a916c6299c197895b12b201fc50c804f154a016c043cb45115a054202dc04d002a0ea45b18035172e25644ad83af065e019403f8a19009e2a941dc89cb078e05f40d58db704660bac56f404f879a05e402d821302b20294027407f802a01341d78a67065e0ea45b18035172e406c0558aa480cb00540268a6707522d8c1d7832f006a2e5c2428aa500ca07cc0558a1880cb013400a83a916c600d45cb83af090a2a941dc8a67035e1c2c197859512b625641ce80f5143201fc4188b9516ea1b5c29a810d168a01940ba90e70eda2e1c3c0878308321dd404387ec821b005402683a916c600d45cb8485154a0ee41e38dc281eb013400a83a916c600d45cb83af090a2a94533832f01572c0c3c0877501232fac5bf40878a9e16945f4404d806a01340488aa907520ebc5b4832f14da161404389d115fa1dcc3ba8ebf104a429441e8b4b16f23d540554087806a01340488aa914da0ea45b483af073a03d45cc8531010e28740f987fb169601940ba83b5171627b41c0813f094e04c2043c035009a03d45cc853101222aa453683a916d206bc1d7832f073a04342c28b69035e0d7c5a590a5076a1e043c186190eea3dfc24f8086821b0f8c0b38b8b0f762e0a07ac035009a02445548a6d0b0a0ebc19783a916d20e7407a8a1d021a422c37f812315ca188c320877316f23afc03981830bd62e2c1d98166815f3a845c54091809a00d41d483af16d20cbc5368585090a274457e8775104a0244055cb990a6242d45c14091806a0134536848513a216141d48b69075e0cbc57e8775104a20f45bc839d1eaa19042a48f5302fe1bfc2908a1d068607a40d1404d812200d400a83a9075e0cbc0d3804d175a20fc05581ad0b0a00541ce83b90e5e2e9c0a88afd16921dcc1e38ebf0f924b5418a811504622e22026c091034e0ebc197804d07520e742a68113155e076406e83e3015e293c4c28a29148e0ee40d88175182212c452f40af8b0206d40d680af13720cac59a40af8b02149c7c3870b077202bc0ba815103ea1db41c0887f10fa19dc136849f05c60b9c23b8060815f06b405741b5952a264c0d785b71539069e0268035002a03d45d6804d012203d40f983af065e0ea441f81ad0e5e0fb45b383c7034e2d2207ac1f3075e0cbc1d4854d022606d47c3807700ca06f40418243025201fc10481c2812312e4026404f833e00f40eb404d806a00540278bad009e0ea4055804d075e03d40278091065e06bc075872f154e069e74587810eea2fac5c040eb8e5e2d22048c3af065e0ea401a8015090a0244055c72f16cd02463978ba7119212cc2558b771d422e22027c0f50a660ea4026804f148e017452786dd02de0edc0488a2903623a2c3c187891efe1f1443387210cee02ac516908b0c861b1c352930d01b902ae0b7819325ea01a4039822d14ae19043b74091918623041d7832f090a0f3480d8985043a28b4845864301e61afc1a08265124608dc352869f1eca246c32d855a809f0ebc19783a9009a0e740758091152a2cd40d68e8b009e1e02048c0eb0b0a03d400a83af065e01341ce870b021a422c37f8641034e1b741db809103f602ac53c8151134102461ce83af021a1bfc320908b035e0ea40f583e301220804055c16f035e0e7408685850a660ebc6d980ab1f66037417c853f0f720d346d1813f04a626920f5c64102ce07ac100ca7908262b220f5c16f073a02ac06e853f0f72383428c8200834f2a3459c927d0772046e1b58b3c81d703d41d7832f075201341ce8485079a046c59a89b902de02ec0ca8ac12116190c363834101ba09ac03480ea832b234c5ab411b875e0cbc1ce810d21161bfc320809302360edc0ca88c9043a110a0cac9bd032a268208dc9b3159e2ce207ac3af065e0ea402689fd13f6275c0d780f513c23a2c3c0877517d6282207ac3a913fa01344fd83b7075e275c2c2872f143606bc36e870b11422274197839d090a0f3480d897315fa1dcc3ba87c910ba209408a8721107a09b433b8a0505ce0b8c7a9864101ea07ac759834115da156a027c77524ee2d5a026c04d006a00541d48c07006a00545d683a90236013c29983af065e0f1c00a839d035e10140b3872f17021eec5c4411b875200d400a8c07006a00540278bad002a)) (q (ReplayFast.packedGroup 6 0x6440d780dd0a4e09cc03e83a1236e3fa435a87730dfe3afc32090a51672095459e407d8a4e132c2d0804d1356242c19787bf03420e741d9807d0e162c440ba81f50d260e0420b847b10822c8a03ec1f3121e2c4c0ba89ed070204fc24f807d1eba05dc064427381ba149c0ff82bf0d6a46dc4d54031832a064406e80310c160ecc04a904517821a243718273029e0e8493e89ec84e70ecc4fa8b230c32129c139403181ba06440ca85a105ce000c1d083a313ea00c459742e7835e149c2c2839d02b20a14173814f1fd21dcc3bb87751efe200c41284dd0efe0bb450e816d1f3d0bb60d784cb0b0a164438580310faa118450442e793ea21145974195832203740ca909b006a1efc0d78527099616142d0859105ce26b402689b3065e42940ba8ac713a21e041c0870b0d26203c24f841708ea11445c689c685cf15347c380350f7e06bc29385850b423d54373817d0c6607fc80086b50d7e188c026887f065e2acc41c8ac7137a0ecc173877f239642ac413813f0fae4a6c78742e7893e129c351867f138d065684d8194839728141b58a088237046c59c41958b4202640c880dd058606542d08527036a0ecc026927d21ca0e043c081cb05ce28740a48f7685cf06bc29384cb0b0a164438580310d26203c20b8475108228320e5c9fb00622d2a0cac1fb0329064606e819121360b9c04c852705da06bc26585850b222aa45428a8d0e16053c1d08fff0f9a1f3c401877b102613740e5846315390bb61af81ff03e61ad48db898c85cf02747aa8099150a0b8654c8255153909067608029033d064606e909b006a02642c28aa913261efc12089e105862a3436e81910d6a3cf20c8c099151a05bc29384cb0b221bfc3208a9903220b7e6ae857b084a1da2161c035225509be1d2832e818b27ec7e38b10813b0264542826f13c100c61dc870b035e149c26585850b220524581816d0c321e043c1883b0eea18b44078f7f265a234404e818f006210b406287511d9a22e42f88402857f07cc0be90431eae04ec51b4275829e0aa212ac14f0e4508c628b90b4837305740a241b782ba1b1c4b68ed302fd05e6105820502f106662c284b30a7a20f204cc4b9013103de76e80f6832b00d476e8003065e0e8c4dc41118b42301a04cc23106f6026207bc04d065d03ae24f8408809b080402640af81d62d2a04cc099037204440a38195078614cc05780f7228e221c19782a90eea20940db8b3c81ef16147bf8827206a06dc24f84ab01ee2dea057c099037204440ca8533090a16144d991471efe209c81a849f01ee271c25189c2813306e40888147032a121404c819923aa02bc412877505520cbc1d59002815f161481a83a7095602bc0d5c72f171106660dc814707863d542d48887065e0aa43bb87751efe20940b483a7159102662d08ba7013216845d38f55137a037439189c2822306541e181b9090a08c42c289ab0472242c0888b11057e40ac877882515621dd43f8862d0c86422c44391130d6a0cbc1ce88b9017603740e481a70d86157458f89231e5611c2088c5851f923d5406d8b1900de12cc41e882d0ec2400c0cc81108133133c29f8098832b06e4299848504621614161815105be09d40d582b312562cd40b79147032a3dfc3ed8ac1104e2d4481a854904a90b7e2d08ba7137246b44d985a91eaa268455589bc85870f340dc8485046226ac58a81af057e40ac412877507ce0e741bc42bf896612ac58c8ea116450ace2c281af15ee46b41d0849f0966248448f823b1672115c55e4275828e16142d082750e5e45cc0d78af7074240248d384b3095608ec03480dd16f22e2c8a9899684eb051c2998b67035e3d6c5c041ab828e16141338f5501ba09d40d58b5084eb14cc2c281af15ee0e848db84b304761ad48458ac884e73d4c58c4255893e11da0dcc23106f609541e184850462168446e8273113a221c267853f013205444b989f5078606e419783a50006035429f8f870566422c47d827485670cbc4f487b90e8109d6197853f0c86422c38286c31efa09f41cd8ed711d102661e1859f030a1b9c7aa91d5013109ce2428973046227d412a83c301ba053c139827505530e9457942738eea2094139877e84eb221c1974273893e12ac07b8a0c84b719049b0425584aa08c41bd425593fa095412d8a1d090a09b61d081af12e627ec7ff87cf0ef63fe4504425b84b608c446e8267830a0f24267859f0a7e1b9c83c8f5506e2187c3ca425b93fa095406e8485035e053c29389731eb6282212ac23113e909461d28002849f19049234239a62a2cb20d5c4b300de20f485588270d6a1f5c7bf84370dfd050e2628641035620e43534135828604d2057c0af16f108d63208f7a84630f340da422187a20f7c11083548447093444a421f8086088a10ec6350b99084e26b8bd4842300d48e44203806a23320d9d22f040504d60d98134841f16346114201806a2f8a025c04b1da507ae01a895083c300d491941dd806a48a20ecc0352405075e01a8a3a838715ac0f041bd802a0fba0dac03507cd06ae370820e834f1b8447341a3806a0d2a0bfc035069d05e601a834882cf00d41a34159806a0ec20a8c5dd0f4d051601a91f4826300d47704123951e2e42077c03501dd047601a83f082271be4759410d806a1cb207ac035224502ae1e78bb2814b00d411c409b806a) (ReplayFast.packedGroup 6 0x5c409a40ed8026101a04bc26f000500c607683c101ba149c018814f000a026418c8097022206b47ad9133234e2e02088d27f215601d4255920b0d122a8204bc0ed0062001407d80dd0a4e02642d08f39022206b41e080972226221c1ce832f10aa40440d6814f0a4e02ec13a884b0ee612cc75f8b3921ce2de2088c0ed01ba00c4002852701320f04443832f04ea1dd441290b5153903b6018831906f60374002803101da053c2938111035e46dc7ad86bb170103b606e85270062053c00280ed035a3d6c18c816b031e2d5c0a785270b0a46dc60b86b50ee61dd437f8ebf104a1904852883d167105ae07681ad01ba00c40a78319000a03ec29380990b0a16840fd816506be356c93e91b520b6041c42540ed81ba00c40a780050a4e026454a81af1eb62a7201bc3bf0cf900c600280990b0a03b40188037150a06b40b58b11223a0f0459790e72226221c3c0839d24de0cba0b5c3d71fc608e201bd12f006303b400280dd013216140188b15150a06bc1bd890d1216149c11c8b2f077215445918191163212cc608816b02ea00dc5884191896e2e7a0c7c17d006f4c8c51b4031800a037429384cb0b0a00d401b81ad05860f9c1d983cf00622da459a8693239612c45ab403181ba001401b80ed006a0f9c1d983cf0586149c2d0804d065e00c40578175070212c40ce8b80825f06ac5c5403181ba001401a83e707660e5c1e781ad0a4e132c2c28031025e453424f84b7182205d45a040318a4e20f42598825104e30448e5862d0fae05d4018892102a6188c7f58b3c825f15340d6858516f22ce449d893916da1a4c0a98417239618dc24f907311b503de2598380816f2ddc3978b78806f03b400280dd0132161401b8a95035e16e446f88e1152a00d429384cb0b2201d4554854d0e16054c31186370c82190c46d8a9914f219c43408279107a12cc03882991046209c05b87d50fae141c2288435160a036c20b849d154103b600280fb01ba149c04c85850b4207ec07b819101da27d40c7902b025e0e745eb419181ee06b400280dd0a4e064410981491eb62c7a097c149025e04140e64213832227d20cac32f009a2c520c8c03501ee168404c800501f607ec06e83e907663b740d6832f017601344fe891122f5063e4138f7f104a1dd44118ebf035a05240b6905f257a4cb207bc099150a03b60028039806a168404c80fb17a100de04c85a1065e013454a4005807200dc00285a100af44745d340398072001479c803700ae037429389ab029e274407b8fe301da26ca07bc9d10b4202640fd8973131603261dd835f1365025e7f1809583f60d7a01cc0370132264a01bc00501ba00e401b8097019202540f984f5223a06b42938ba5015e21540ba839d232a303204ac0dd000a00e401b8097019206b407b83d7078a02545a48ff713f503de5cc8ff711b903260a785270e32032446e81f309ea02bc076d0e707761b740ba8783181a03b44f640c993160ecc899814f0a4e2e1204bc037000a026403a8bab01ba00e40a78099006e45bc02b86cf02ca364a01bc0dd0072053c0028f39012e00dc0648b4b02ea03dc50e87bf03420e741d989ec81ef05d448b8d5d07ba15ea064c09701ba00e437980370e6221a43e980051e72015c1b98351057e28741de898a806f025c0d680dd0072001402b8527019204e40a7852724fa00dc13990e707761b743c18c0d01db1f148c94037a4fa13344f687770eea0eec7bf8803104a247c01b877e819303740a783bf057e1b9c0b283e7073a0eac42a832f0d6a422c7e986ff129e1f9c19686f71ada1a5438f8d70812f001479c8099155200e400280dd0132032454686dd0272149c26580990b2227840b793791aba15ec04b8769093e0fec54c880b0c82152420b84448193037401c80991eaa0b82050c3bf17a6422c51892230bfe450a04bc5270996164416f8f9e812b037489985271fd221543bb8afb042500e6002911d0072015c5974039800a015c06e8039027227d201cc719047202645428591007244ec588403982da06b41df8f5516320f9c1ce93670e3a00e202bd12f000900de24f8527124227ec5cf814911a22ce4216818e8063082c102810c800b02541bd809501ba00140188037137200d40ec87bf16ce27f459a80570fd102560028111012a001401889b901ba164458a814f16d2025c4fe87bf057e06841ce8b35076621e204bc1ad02da262c1dd871d166a44ac7aa839d00722d4204ac005022200de06e8005006226e401a85270f7e06d41d989fd047e05b43f4917b0d6a1e0c84586ff1efe2b0432080ed031d00c604c8a94800b025407b803101ba0dec0d78527099602642c285a10b2208e45d3814f074246dc7f491a700062e943b987770eea1df44b0895d02b21c2c1dc80970f92200c412855f01960e4c1be89ed006e13743bf846116ee0bf432980a102e611e42008004812b03dc01880dd0132032404a904503222a142148a8c8323026455340f7806a078c0c880310b422e9c2d081f301ed06460c8803101ba09540ca42e783f603da139d27d13f6357448b857b08ce2cf212ac03503c5065646e8149006a445c7bb4191806a037404c8191032a1efc4c94195835e02640ec89e1151a42640b7857b0ed635743ba932d08ce2a720c8c0310193026403a4031a13600c203ed3271d5e23da018c031032a)))) (q (q (q (ReplayFast.packedGroup 6 0x3b20a7c145079e18820a2d325028a2d1401c8a46828b01e4992933b012e2eb450c80951dba2ab45cb40ab87de0eac09a4079837a0d7c03c80ab07de0e7401a83ab00722d144ac895b16522d8c1b28be702872e5c02f8aa4815701e42a688c11186291c99280ab17ce293c5368a2907de3b741ce805f147d05065218a691496017c512412f8a9a090437f870118fe42ca03cc35f037a4c9403c8039025e0fb41e68aa480f304bc5d68079145104d656f8039145904be0de9325025e29ac01c8b94825f4c940978039267645cc5a28edd1ac24c62097d33b1759047e55280311451046e5ca811b16c502960529376823735845a241158072021202fc70b0dba017a076c533148e29b49ac8a2881d3083c16240e3a1ce1e243c081f50b2a132c2c4852b0d26157c20b84ff08a215d450640cd80360034068922a80b303743c1858d00b1032e581816d242503164c38a4913b205d48a240bd96c62e5c5a28b291a7a2862057c973139a26a469e89b0814b1da41db86dd023d025e01c8bac812b45cc5b04085800602065b183a11651018e7d3908080b33e8c7bf87c714a9013601f815d028a15041828fbf03de403c0b3831f014a15b201fc15d0a821b1c0db803f216e148477f403f82fe068c19c933e8073026401c8085154e238446f80310e5e00fc5544039810202140188039009a018c04a872f00b22d2c6b08b2e80c7013404081af17e2018c298872f165e2e0c1d080970462274204bc04d17e202042c280630e5e2e0c2988039010a00c40b583e50eea02dc4128f7080c701345f88081035e02142d08b81165a2e641d083b900c62e9c7fc87730eea3afc41290e509f242d2031c085009a2cb45c08039010200c42c283e503e62ddc7e0852f095a04fc1ff85a2809b00e404080850062168401a82c3009a1efc1978ac70766018c298872f00b202bc5c1813513a1018e01c85a1010201341978ac7076600d43df82c3006205740a281af010a16142c8896317022d244e790a502ea12c43c4836b0702472c5bb84f309ee117c5c48757096e10745cc8be10e162eba01cc081010a00e41bd823911ba05b47544039810202642d082e700c60b0c93e80390a6200d4042803107ce0ecc1b583810946025c247807a812f02dc955812e80c700e43978031128a251c01f8b82807302040428b81143614cc0b6806316920ed41b5838100722ddc25189cf25562e22031c08514362e0401a80810132168403181fb139e47ec2588b9907721862031c085143605b42998b8112be258c04080310b4207645cc83b9009a0dac1c0832f016e127c25187fd17121bac0314095810206bc0428b8116922cb41da90a502ea0e841b5878116ee1dd45f58ff9065e032c4e74081810a2d9c495892d00621cbc01f8b6880c7483c0748063030e3f2c040840b019a2312042c031010a3c8c1b240858062026404a8a9516d22d5c04b8b3502ea439c1dd878306d63dfc5a88235162a0c749bc89b913fa07cc04290b31ea5025e04c8095152a2d5c018853f0b0a1b9c04b8b151f221c14320864316a214bc25685a31046209475f8775116227f40be835f03e6053c04ecf051d9603b40d240979d4e00c204ac0310a7e16840d78095013a031455780971f0e02f45c1896512ce2cbc5a583a1076a42940ba878106d61dd45bc8ff90286274205ec0310a7e3e1c14281a707721c2c0a083a1042a248448f883901c619040c881430d3e2d0405e89b281c72cf438583b9035e161408d8b3909f213f42818173095a168c41188251d7e1f2442e92ed0eea075408a87211ff2038a0a0c90b121a2c7c588883902ea07d41b586771632190434f40c5813a02540a080c5165e28740a68b4a818b49f42c283b90e160674872836b0f021dd47d780c51ffe07d44fa8b190cee096c30c4141813a025493e8031013216843638f21009a05e437f81a70a3a0cbc10885fd0c823b7456381fb076621040e58923025218643729354813b02540d780310a7e02642d08a9d1552237c4708a8d0e160edc36e809d155e15cc0d38f87012e2a1441c83a11ffe0bec3e587cd0cee1f5c3e286a30d3e127c31186410c862a6453c8fb306ae38dc1268280813b0264546803113c20274363908b0dfe29e4320802715310256018853f0b423a9c0d38097032a02540a08b2f0742000c7aa818e828316840188ea7012e065404a853f0dce1c1431181a707721c2c7aa8bd306be07cc0d581cd02820e840b88002828312c42c28b1915620dac41e8071028107360f980311d4e16142d089bd135614bc25683a10b46000c41183e30f92287c3d241ab8b0a270c5688b6b0a5e12cc41e8071070205063ae8826812b0a140188ea71eaa02540a08b83165e287453f8b78828316141dc819d035605b40a0836b163106ae2c2819d0e160ee40d789f5039628141d084f909fa140c0b984ad0b46208c75f87c910ba4bb40ea811501c61c820cecb1f028228220cac031034e3a9c29f80990b422a745428f5507422a6400184ad15ee27840c7c35f03e605c61f1817126a21e920c0c2c705c903de0b68bda812b03ec07b8095056609b450e40958b42026407d809481ef27d45978b190a6605b41dc80f682e305f43738f9117a60d7c1f187a503023c148fb81a4812f056404b819482d707cc9428fc10af22cba0a7c17d146d04d625885248223) (ReplayFast.packedGroup 6 0x17ac3c18f7f0f8a025c4f78a46812f269c3e386d517de295a042c0330eb6005489581bd03e2054a03dc9d1143a051c5838b8280bb113452b405b819600ce02c805d012e016c04e803314ce2ca44e58b63172e286403d90f316ea02142d48aa4810b2c0c74d80f680f7025c0198a6701022ca402d8a19028e2d8c4ad895900ba0d4402c8245050a2e5404281850792077c1198f63090e04ec1878d7f1ae620e4117899d1b2100ce04e805b012e017402c8039130a29b452789d701721b9c019807b145100ce2998b0302da1e0c7bf8f550066064a05cc097007202745d64085943214e453389cb03f62a946d986ed021203fc940405b812e017402c817d013a02f453389cb010a016c37381ff0a9a02e202dca6701024c4c5528b63035e2e5c5ca86d7078e016a05ec0391e8a2eb204ecbf100b9025e5e3805d80b20174052809d015200e404b8a4714da28fc52789d705f60edc076908b26220f3472c40a9817a299a04ec3ab013a2f4202ec0a90eb6017401c8b29168a2d8c5cb8fff0f9e1e1c87384b91549017608d875b015201645238a6d149e017425c83b70dba230c4608a29214a1e24860864310ce1b9489e411b8eb602a45d68039165212e408d40a980b24b7c05780a902ae423408dc15f02362a920afc03902a502a651f80a91651055e0f4815301522a9408d8b2882a7291c5358a3f14523584527411194ce262c50c40e9947e00c459440e5a07603940af903b0b1a085c00a8fa3058a1a6c8ff40e58b1a14ec10b8203179e0c7c005904103662fe203fc545019a03cc10b816704060c2c00c800b0042177c13c80d103b900ee10b84c300fe00ec11e409b842e080c04d811d0032002c91e827081c702ac42b40d781ae016206fc31126223c3206bc6e310ad033631a92cc8197005463a407b830a0f241b690f30c86099c03d908a8173400405c83e30f4a0dc4782825f201d02e60be90d11e5a097c4c440ab8dc2190c45486e525e61a7c10c82db04c902a6057803880f73b2c573800b2141016602c80a900f30054895405980b201e451689a1157a02a400a81f703e20f9c4f48a79076605bc87287831efe02ac571807b15a203740a48b06815728b48bc909901562b22054c059145a2b7c048c75b007101ee2268015019a05ac074405980f60054895807900f607c400a80590eb60f9c1d980910152037405c8a8d13262a540b781af0aaa2a7205cc16d22f6461c3c189b31efe01b407240a980f600541f3875b00f202940fb85990a76163481d8fa3068a024c16286730ce21a6c1f986ad0ede02a453a409180f600541f3875b00f207c405283b303ee168402c89fd13f627844b9889f113628740d790a502ea165c38586dd0f021e0c3c287890eea1d7c04880dd0996162407181110172157c50d8733089a21ac5048a0508aa01c422780df0e71024681d84bb141213ec506407b80b201e404881fb0132035c03d83c901960f9c563839d04ce03742c48a1913962d8c5698b2881af016403c809103f6026403d83c91432272c5ca8bc716c606bc1108b97158e4c1c04088ad047501ee02c8079012207ec04c8a19139601b404e807b079a2b1a03dcb63035e2d140b7895b01022ca406b8d3d01ba01ec5cb40cb80f202440fd809d8756446a048c05900f202445e380cb058600e404283e30139032e02c8091178e029403c82c300722e5c5ca86d703d22a9404a81af174e020404283e300b7016c3b9848a8123029403c81e900b21d6c01c8b6312b22d144ad8b97154a1c2c852859503b61b740fa81750f021e0c7d78fff16520244379854d155e054c39980dd0c6e190443484cb0b12236c5ba88190c96055c294867b0c221fb2048c0a50eb601e40f4805900722d8c5a28b97154a42943c08faf1ffe2ca4563803500061e0c3e2881102ea1c2c0fa86dd03b616544ad89cb12b22e541ad82f906ee07ac06580dd01221ad436086c90c4a2dd45bf84fb170e12dc45b86310bbd032e33b90a50f0206bc26585890a56203c1148451082e12045c390cf093a12545ba82d309ce01c464f40c58dfe1dbc014824a814b16e41bd4059814a00548958079014a07c40fb8015018a016422683e70126032c4eb8a2914be295c03684af147a0924655416b8a8a3e1c6e7814b834e20e2065c96912ee261c4be8a2100e614dc0c9876907823afc581897a814b031402c8079130a032c1ce803507560f8c51f80a5013a3d540fd89d70126099c03680dd02ca052c64340a5947e26140b581e913ae293c5368a67014a291a0b5ca3f14da017e5148a4f00be291a065d12b07ce01e41458059018a0f9c1d980cd1186261403c81e90a9a3e1c1e08a6d1452299c5278a4700ba1b748528ebf0f12208c43387210cee032c21f86710dca20e452f88db1fde0d6435784b1147e1a6c72d40cb8d3e190452b852f216a297a062c07900b2078c01a83e30c15016603c8145175a00540fb81f107ce0ecc0b5912b13ae2eb451080c5130629345228a27214a0ca402c40c5949e261451480cb018905ae5d680152225053e00a81e2828b078c01a837a815f0eac8fc409d8a9a05f43d281ff1eaa0272055d02101b901e61af81bd0156053c0a2807902d64c940b88edd143202bc0368c8d0126190497b80290dfd02be05789b682e3299c0b5c14f00f24c9401c8a4f1dba0fb44eb8a3f079a)) (q (ReplayFast.packedGroup 6 0x282027c0c1013e1332019c1f309e90006032800100d6299c02e8051036a0ecc0278aa5006a1efc50c917b0f063dfc0b6895b12b2017c5ba807700662b7a03bc5372485014602e8035225601940358001014a2e5c3ad8b630e1601740278aa507722e5436b8a67035a00d41428b4502ea000c18b8a1921ce07d429c878322ca3dfc3e2813f03824334028835b04460be41bb8d0502ce0ac470e4071a2a22eb2032c05d0002013c02e81b500ca0f0401c406580ba000403d81b5076600d43df89d714521d6c52785eb0f063dfc46188c100be295c299816d0066490c516405f800213145cf405d80be01ac594805f00d601740428aa480bb017c0358a6700ba01c4032908b00f22f4c5e386b5143214fc04081ba80cb01c402f806b000201945cb8a67172a2f1c5b183b9126e1fec50c407180be01ac0328b9712b62564533805d168a0eec038821d00f202a4088807702962e3a03cc459000101c60ba805f00d600045cb83bb172a24dc50c87c303e64c945b1406580be01ac53380af22a201c45b18b45029a286202fc05f00ba01ac0328a3f01d227d401c83ab23f22cbc03c8bc7162101e604c8a851216243439783bb165a1864321908b043a069c075406580be01743ad8039149e0294536807900ca275c51481b107721cbc535908b17a61ad429f918301b901e63ad80010072029402f89d7149e12140764077875600041f7864314624ab434f812705920b44637405f8002017c01c805d03e6020c85990c100d62eb4038cc390001017e03c800080bb01ac02f8b2900ba01c4042875b06ca017c03580771eaa299c50c8b9716ea2d8c552814707722eea03bc05d00e21d6c1b2805f00d602a202ec071010a00041b2805f00d61efc0f9854d025e0d7c7c3807715be090c0628641012a04a402e8b2112062c3c5958b171506024458e405d800207cc035805f06be2d14038805f000207cc097875b0a9a3e1c03b835f048602140358adf018a1efc04a836501be01fc04b839d028206841d98fff05f61f343e2805c812f04a432080850eb601ac1af8adf166624a45488b4f16aa2d6c048c1750dba024204ac4bf0d1a03c435182c10259024631b80010942141470780dd0d321a6c0d385df04f2060203fcb6515e22d1a02fc07106ca1d6c01c805f010a28b451f8a6d1452275c527816d0a664d645818a470f063d547bf924314ad017e00080710eb600e41b287bf03e615340978725073a0d7c7c3807701be28b41218a3f00be29445788a4880e301ac03880a500f601fc0428b9516522e5c50c8aa5126e0ee41dd8b63178e2d12042c485000101fe03d8071014a01ac00081f30e4a0fb499283c701022ca45a28143012901ee048807080f30eac3df407180d602945d6406b800201a60fc81bc80cb31dc000405d8ae604d40978deb1c6e091c1ab405b840a491428d405980e227c201dc98700622732019d08b0c86085c35f8b431152099434f82d9046e19c43898b2680030164000803b13de00ec000805900ca00ca01dc0010066016401d8ac710ae190c0559131025100ee01d8079006500ee000805b00b200cc10b86470a9a06dc06e80310b12032c5a28b7513961d6c2948b63035e3b7456380f3019a07a41d9811f02ea40dc3c087830c5a1f1408682f900762e5c36e835a8077256c4ac86e317ba3dd45ef81fd1eca1a3c5c34001806600d48958001006600ec0f88edc80771d6c02e800100b601640198217006a2b1c07280dd013600ec19e86b500d2273c5538f4f143501a62c480350a5604343ff88091d7e1d1403487e921322a32034c9fd13c242944fd405d806601a4000c001058600ca000c03300f2016c02c8033042e000476e8ac703d20ecc3ad803916c625644ad8b95168a2a9436c8175214a1e043c1862d0f8a0174267854102ba07840b382030d820be4005817706c208b44458617107203ba02ec6d9042e03742c4852b021a0be41b0822d111647b40cd811c80b700cc02c88c10eb6016c035805d027e27bc03f405d80b601ac0de81f713ae07c4514875b149e00cc56383b30bd61e0c7bf816d130a2c2c02e406b80b600cc02c806b00cb3d14032406b94ce016c3ad898500660164523806b00f33b741458ac680d7293c10b8647036e295c06e84b31dba2b1c0f483b3187a28a202dc033006a44ac02d8a6b0eb6293c02c8033042e291c36c806b13ae14e40b78edd158e07c41d98a29036217ac8b28783027e1f147d2816680d7032c02d406983ee3b72032cedd00ca07ea02dc033006a031a019c0590066005402d83e700d2243407140698066016402d89ef0066016c0de81f10a8a02143ad801501be01a45468a95074201aa034c033002a016c1f383b3037a07dc042875b035a49f404b81d30f0201a40a38b0701ae071c03d40699f5e00cc02d81bd03ee02143ad89fb13fa3ffc06b8a1c80b700cc03c805b010a1d6c0198059013a27d45888b2d13562c540348f4b150901a60d78539214a0ed48ef878322ca03747bf87c5027e45e48668051179e2c64034822d24ce40ea04ec09d002a0f9c1f783b303e227845468aa7152a051c0b78ac4813b005493e809707ce0ecc87287831efe02740a38b071b9a2e0204ec9fb143635844fe409792e626cc0a689b8810b1d6c019801500b2261451f8a4f0196275c04281bd03e20f9c51483b302da) (ReplayFast.packedGroup 6 0x39e14290fe81cb0a1448e40e3850a4c3a070c28522cd037e142921681af0a142b740d5850a2982069c285211d034614291a4818f0a148b440c5850a3dca05fc2851d9102f61428ec4816f0a1476b40ab850a08aa04fc285044d020e142828280bf000419784ef00bd01be037807985420a5470e406f9a0a0a2467e405f81ba017602e805f05420a8c69c8d3b09b2335a02fc0bf055a23ba02ece5108760a946ca8e7909b23a12002c001065e1c3402f813f006a003400a839d012200041c28387018a033c4808a17223a01e4055806f000a146c5fe83ed1ce20494956818900ba24bc351809f0c6e093c37d868d25d6438a002c385019e447403c80ab006a003407d8a3f04720fb4002853f034e3e1c063406f870a024402f80c5019e447403c800111c6285c1c38035065e01bc0418e41195e094c05e4083806a0004197829f1622231c000832f0ea60d4c7028db3016e020a067c001065e1e8c06782ab053e3412067c001065e1e8c690829d1c81033601a8b10818b00d40198bf100f202aa05ecab113d2051c51640b98d7a1b0c05440af975a051c042c8dd1431017e000832f012200d40578387010a28fc02f87a31ee635aa042c39d002a00d4000832f012202bc88e8079015602140f680b9049e003445680310a7e069c7c380c7017a2a142668775104a033424f86a3018a1a9a066d02b0b4614bc4f840bd870e000405e832e818f049495686a3018b18dc33080948173024402ec05d175902160488001065e00d404280ae80f302e41c38385006a0054000832f07da02dc03c80bd80be1e8a05cc643129102de090812504c60b4435140af85263dcc37b40ab815601a456f40ab806a01a40488a1900020cbc048806914ce2ca410687e11ee61e8a007c00f173d02a60078122814b003c0d440a1801e09da04fc00f0225027600784088137003c7564097801e3d9204ac00f0bbd008e007802281272e0c034872f16fd02460f98001065e04e410083ee81130e143864085870a0fb2041c2d1179a1a7a040c0010ce901f66af84eb1b45008645a802100f901fe69283231a290086192802080fb22f4667407b8e9a0b8a03cc239165101d66bf82a5199d018e007800d078a182c4da806280e7364472e83251ce901c601a879080df0e1c02fc05f056a019472082ab1a09019614e880c80bf0d9c190405b80020562026c493118e1e84692832319d900868d88e36803f0004197851b1ee623a200dc209040a48ac157400d921601340108001040a007c006801b040e082c132805f019e15dc0b0864300b5017e000832f04120034085404d8042000402683c102b1013602f88eb00020134197405f80420794000891f077e0562026c205040e082c1068def0ec63742010c001065e175c10482050b9219d414b401d801e082489c401784d24b2c131400f809a00042ec805f0b8e04a400783f90baa00842ee83f7003a005c4b18bf7221e0a44069867524162b54032405f87ee04a44208001001e0074067832f00be04a42ea85c70d1a05444dd84bb03f64d1c48e81b50cea08ac4a0406580020cbc00785c705320a4c01a822a80bf0004197806500be230c43f80bb19bd01ae1488bc080cb07a4094887303ee017c094859b184201941fa896d12b600c446140658b8e00042ea8675065e003c115806507c6230c22e86b71242259c0078021003a005c1dd871480cb0e54197404d825212ec026812880bf003c00e80d0809b1a344dd403785721ed2019c03700720f5c2d0805f00ca01340198ba6809b00dc01c80310002017c02683d700ca08e404c8075035a161419780bb0e221dd4412883d00d602dc044920480d703ec11c854100020cbc2d0885f00d6265a032c03700720efc02f8031000201342a086e71eaa43041af81f322660004018885f0b0a02641978065104a1dd40378993035a1c3c0e4406f8b0a026405d81c9035a2a640cc8a7880cb16141978065017620f45648b1900d7083417580d519d501964de852f0b4612b44e1405f806e00e41df88bf07ae161404c803100020cbc1f3839d006a017c02e86e71eaa14fc38181a70f2a1c147c386b50c4601944f08a050a5e01ac3ba88250b4612b4504406b835a1614027c04f039101967aa858501320004197853300ca051c0958a9914f201cc106818d22320cc2032cf550b0a00041978ab1121a2c642ef819900e626ac0c18b2308b6226202ec5850132017202fc037013200e41df83e7006a0e741eb858500622d7c02ec07504722374299812a806f00042d0805f006e01941f383ed006a05645f88bad0dce430402e805103f5019601b85a107962eb47aa8bd32116295c29f86b501ba01f452f4037878e168403289d707ce05f451688c100020cbc01a815917e228fc1868a6d175a08342a6803701ce217c1af81f3130a0bac4918de90e3e378a032ca2d0b42000419783e7006a2fc451f8bad041a3d5452b807300ca214c64b406580be062c2d083e7145a00d451f8bf1175a3d5452b83ed03f60004197820d024e1cf40708df080bf16847db81ed03d226144eb80711eaa295c0378065145a024c02f8ca280cb16847db81ed130a01c47aa8a57096607a44eb83c907ce2f4c84580350a7e1ad451f92d301b9017e000832f05d631dc4c2405d97a6422c29f8ae7244501461df83ed17a6190c29f826b024e))) (q (q (ReplayFast.packedGroup 6 0x1bc0fc800d0c0602845d6403d8056010401e802080df00ac0118041003e000403788e900eb0344031908a80df07e4035c00100de000a011c02b0082008401a8023007b07e400080790005008e00d80008043000403580210caa3baa010c05900d60104015801f000201d40118035009e0f8c15e8063015604ec005803d1a4a0084189807b21e9008e011800080eb000402c80d1006a008e020801f004501b63ef8ada80d7180c02cc041003e01464748000808b01fc676401b80361c3c52f40418082000401581f70cb63bac2ff86011de2180c00a83e700aa471c07e40418cb6007c0008041008a013c15b8201070e3bac30185f7087e124c575810f138233b2022c65b00024d2c000801f00a1010632d8081008a0102028c0510de20a9c1508dde80a3341468b829b19d9011632d843f01010106015801f0bfe17dc3018001008a08041f383cf059a0102022d1130002013c1c38493021e447402082d10d4a049c13580db132d0106132824b132d00ae1f7814b0001007e000801f00561cdc02188a3024a011432a83ef02122ae4352403781262e02015c0010242007c015813b051e196c01b8095008217fc02a401f806a3684000804f04024d0c04880c5003e0e1c15b851a803f00049a1813b0402013c01a8091018a368402c88f907da045c015801f087e02a200fc001040204ec0918035268602440278da100b2007c18983d7018a00545d680af010a01443f04059800204ec1009343006a02440628da1009e03944da85ff0cae19540798bff260a15a402c839b07c601f202cc00102764d0c2ff820100560e0c1f6811701510146000804f041a04ec1009343024600d404880c51b420cb402c80e5136a352403586550f3a013c01a80151b0e0c841c183131b060144019871f15c101666c482871af901560bf8327000d014e071857c805f145428884d5005d006e387808c802306f40fc800126860054008801a804733f468282891a2d004600a83e70de600440fc800126860b5405b869b0046180c2ff8aea80471bcc00880cd0001006e0378260802300541f381f900024d0c14c805503e207e40009343002a0a6403a80b310e20f9c0fb8599009617f408f80dd05aa444c1e786a30b4e004405680b1238e017436586ad1f2d004600a8871023e0a6400d859904fe198c90f805d238a011c20a92990045001e07f80c30202000408180fb009e07dc0f89343000e21c416e866900ea0b4c008805301be13044a6826b00da0164515401181fa0024008865b0146022a06fc0c3009e040c07d80012686001c16e82d30059001e08180fb020200049a180c303e2013c07080df000e002401e80fd020a03e425d806f08d10416061804f02060404070800101be002407e803d01f64d0c037805281fb196c05640e183ee0004094816501ba03ac07d93430532017430380e105a6002401e802d015a169c2e9930480b3000408180fb01760164268406d80da33ca051c2cd015a098c1328645014501b6175806d19d6095c63c406d854e34fc07e8c9480b3000408182eb18f201b402c4103935601a4080c04f147e444c08a40ff809e0fba079c4c51e3d03c61e9921a81b7036c64b407782de01da076c12d0001030e02783e680e301c406140e581da0002056c0e50001019e0dc800c805f019c011402d805a32ac080802f190501d625d868d015a01d2016c105005902b607880ad000203dc32d868d01e617dc89840f7802a4d0c1ca40f389763bac35140c78d4602de352865b0bee3baa056c0ad0d1a12ec05b86a3021a04ca05bc4bb0d1a02dc32f827d1dd624d205bc603028501d624d84990a1644b2031c0350c0e08040318035023602dc063807501fe216407b80f302060974168869e820702bc01e8c6e815f013c00a80ae81ef00d407b854d0a821b3a03ac0751b2103de01a811b016e03fc0048859117600f4063819f01e60054303900f034a14841f180910402018c8608bad173a2e9c05d8d0518f6345468c810306a6330c1678cf681df1a9c0e1869e816f051c0a580b701ed00be35c802e816f03cc00a856704020f8c07782b70b1e0e6c5af80b68297199c10041478ad2051c07bc13b01ed051e0a383890401051e01a811b10b1043e14e807e820f3b0401481a48203041c0808c78820b04140a3402d998e043c0164087810e18f206dc2590be5033632d8eea809f005402780351651013e02d911d006600d45888035165e05440a5814d035a16140008035019a02441ce90e70f021dd402740cd806a28fc0668035135605440a581ad0b0a05d40008035073a02ec0e487730eea3afc41290e703a2425c1d380db164a16b458d40cd806603320a8c035013228fa04dc68b0135053601a8a3e80d71b8c01a800d0e061af4035414b806a2a120a3c6b9198e03f468641438bfa1a820a0c3a316c501c6142807082770a145ec407b850a01ea00bc285002d04e6142885e807f0a1401f400180020cba015c285005504d61428faa804b0a14012412f850a4a5a096c285043d04ae142907a82530a141f04125850a4182091c285120104861428912823f0a14465411d850a1d9a08dc2850ec9044e142888c82230a143ec410d850a48b2085c2850fcd04261428aec81ff0a149a040f7850a1382079c2851f0503be14281d681db0a1478840eb850a40e2074c2850449) (ReplayFast.packedGroup 6 0x8a013c00500b90086002805e80270014889400f800a0082001c0050006003c0098a4e801f0514002800300020e7c1d18a3f175a29b40148a2d11820fbc00780270c82266c26286ff003e4d0c0118096804f127c00083a314ce00cc52383b7073e28fc52b802703d206dc5148c3d14c9009e5338033148e275c0138a5e801f0014001800107462eb41f78a670066291c53686dd0e160edc460800f14ae00bc3908677003e1a8a017c005000600041d18a670066291c43188651efe1e1c03b90a513ae07a45144029800a000c00083a3073e28fc53388c10066291c00a8145175a422c32186c70d7e299401488230efe127c00786a5013a295c34284a714c500a653686dd0e160ecc42e87210cee0102012c20900a60b4c017401da686033a00bc005007d005600283e68027000401c8140801b0a64002c01f00020014031800d009e004c0388073006a001407385c5008604c400680150226034c08880f106250056002801d00b60e0c1f64013806a001400982bb01220312009c00d10b10016000805b000a00340144005803e02241f68013002a00140f6934280270144006c03b003e00f40318025002e004c01a800d009e016c1c383850712201c0328165099e069c272853f0d863e1c052403d802e011402d4025804a0e1402d4025802e016c0128044800b00140fd402580b6018c0028035002e016c00983ed007a190c28f8063070e029c02780150256009409a81fb0642404c5e6808700f500f69569342802f016c0278035002a0e1c1c283890716005c36790d700c6133c01e83ed00ca201c09f84e309ca15f413d837b175a02cc00280ef03ce1a3425b804d0bf2147c246808f05d20aa4324852304be08cc3bb90fb026e065c0c48f7f002a07a404c808502d2265c7b18b9d02de235c5b9403d802e018c0029342802f005c01e404d802a015a00bc03500020e1c1c2804f07da013403a811d025e1a7c35382d7002e015416892c080ab00544418e9303f5005e000812705a2005a026c01d25910116022804d00020e1c02786ff023a01d2026c001006a01e437f4045800200f61c3804f0a360ad4026403b8cbe016a01bc0830d5a02f406c401b80362742011c0370531001e0de8001000e04a40114011a6860002003c1f702ca004401d8007000202ac00480e701d6037400a803d000e00040558009002a181401fc0ad07cd00f600083e701fa017201dc007000200440738031802a007c14c401183ee059400a805503ee0594003801525b201ba003c031002a008c000812900d2001c00883ef03ee03749a189c102ca4b8c535403180d6008e00f800100d203da00ec0351b4201e49564013803a00d4011854d00b2004c0be810700b600041c380298122019a011c0910026016401a801d23a2002c90a9311070e00040888050803b024402d80290a9a3e1c0098059006a254c1e0801d048601840bd81a5017223ca00ec05b0782254c01a801300b200040748029038a00fc2a68f87001a00740bd81a500461af436189db04fa025200ec05b12a600a401f801d006a004c02c800101d200ec027401d878200d40098059000203a40e2854d1f0e003401186bd0d8605540ad80a9003a276a011c001009e00d43d8812b004600f43a08a2c80470374000804f002a00c4011827501761dcc0368ebf14ee2b848738aba8053016c01a801300b200a40278045000200ee9a1801f00c9008e011803a808b066c333403f806a003404d4013809e00d400080590dfe042c009803f17ba024424982eb2686008c01e8aef0089004e7f786e11fa61bfc04881ff0a9a00d4009403f806a016437f8fef0dc23f4c5ee809103fe153401f801386263a24009800b0232069201fc03500021bfc085804f007e000451680bb2686011202cd08b006a430432186e10002018c02c8d4912921c32029c38d00a501ee516809915bd01ce03d807280e3018c027807500e2216203dca5b051a22d2038c38700e101e602185fd015501d60398075054a296a032c065064101d603a8cce80cb01943d140759a4a0c9468a406f8636059c003406b8bfa310a024c009013d00fe00d89a2805b00b42d382ca807b261c00dc719007e006c01e8ba6807f008c4b9401b807e01ac00d81f101fd006e035803f1356264c02489851392052429681ad0002006c426844d24f101ae01f804f004626144e5809917a100fe01f806b007e00544c981f107dd01ae4c289930132272a01fc03f004600040358985115a0e9406492f080d70c6400a8eb7139205949a1898500364b8a01fc023039e07ec000801f268600544aa8000806f198434f40238002008c8ac8541006e00fc0358033000e26144d9809904a201644c989a102720eec1068def07c6368a035c0370046000401f854122b226044d48251040201ac0be86e720022f4c4a7810b00cd01ae0119159000200dc01f89a9130209441008eb5132215044d883bb00b2268409c820d1bde0e14033d34311d101660d380672116190c36189230083007c34f40378046456401b403d8022273a01bc719174d008e01180cb1395008e0188984804300845da8bbd05462ec2010c021016a3072010c2a1055a309200fc0210002006c020802b003e07e40358021000200f4060802b004600341f180590c0601d40508036807b010400f800111d200ac01e83e30046)) (q (ReplayFast.packedGroup 3 0x12200cc00701da004200bc007002203b401880128023004c00080072686004400f8001017e047c303921f013e0024006c01700190046000802b2686007c00380bf023e03740fb8027001a011c8e3809f002a170c0564003829e0f140014007802a004400f800d05aa1a7c00a8011003e003416682d30782000405e8003000e086c0158599079e0f3402580d7023e00a400c80830ba6006c0168025027a105463780f480530f041e78003003e0004025811f01ba07dc1e68163004e008e06b800d05a6003c2cc802304fe00a401b4023801a02f42cc81bf004600a6016801a8047043400780528027004c0014005800a) (q (ReplayFast.packedGroup 1 0x4400a80fd01aa011c00980bf0a8a008401581f10b3202b400786650cc2000c00580c70b4e0e340114005800e004400c801f0002001437f800d0c0e) (ReplayFast.packedGroup 0 0x1300d2007c001801d0001000e00b8007000200142fe809f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30476 : (runProg 6 (evenMask 217) (s30476,get4 s30476 0) p30476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h28 h62 h64 h78 h87 h88 h92 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30476 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5022,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1746,Z6316,Z1746,Z1746⟩,⟨(R u113 Z2554 113),Z7458,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z180,Z4048,Z180,Z180⟩,⟨Z1088,Z5240,Z1088,Z1088⟩,⟨Z2008,(R Z6732 u16 16),Z2008,Z2008⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7788,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z357,Z4448,Z357,Z357⟩,⟨Z1278,(R (R Z5492 u62 62) u126 126),Z1278,Z1278⟩,⟨(R u43 Z2223 43),Z6963,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u107 Z554 107),(R Z4763 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1492,(R (R (R Z5835 u62 62) u102 102) u126 126),Z1492,Z1492⟩,⟨(R u45 Z2330 45),(R Z7229 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,(R Z5061 u78 78),Z927,Z927⟩,⟨Z1833,(R Z6464 u88 88),Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R Z7570 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4116 u62 62) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1109,(R (R Z5296 u62 62) u126 126),Z1109,Z1109⟩,⟨Z2050,Z6809,Z2050,Z2050⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z390,(R (R Z4508 u62 62) u126 126),Z390,Z390⟩,⟨Z1315,Z5633,Z1315,Z1315⟩,⟨(R u107 Z2240 107),(R (R Z6997 u28 28) u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3237⟩,⟨⟨Z613,(R (R Z4797 u62 62) u126 126),Z613,Z613⟩,⟨Z1525,(R (R Z5992 u28 28) u92 92),Z1525,Z1525⟩,⟨Z2435,(R Z7296 u16 16),Z2435,Z2435⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z981 87),(R (R Z5130 u78 78) u102 102),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1882,(R (R Z6544 u28 28) u92 92),Z1882,Z1882⟩,⟨(R u120 Z2671 120),(R (R (R Z7648 u28 28) u88 88) u92 92),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z267,(R (R (R Z4182 u62 62) u78 78) u126 126),Z267,Z267⟩,⟨Z1141,(R (R Z5371 u62 62) u126 126),Z1141,Z1141⟩,⟨(R u120 Z2092 120),(R Z6889 u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z2982⟩,⟨⟨Z460,(R Z4624 u102 102),Z460,Z460⟩,⟨Z1351,(R (R Z5691 u62 62) u126 126),Z1351,Z1351⟩,⟨(R u107 Z2272 107),Z7073,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3327⟩,⟨⟨Z688,(R Z4880 u102 102),Z688,Z688⟩,⟨(R u96 (R u87 Z1600 87) 96),Z6102,(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨(R u113 Z2506 113),(R (R (R Z7353 u16 16) u28 28) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1031,(R (R Z5171 u78 78) u102 102),Z1031,Z1031⟩,⟨Z1944,Z6588,Z1944,Z1944⟩,⟨(R u113 Z2720 113),(R (R Z7734 u28 28) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z309,(R (R Z4248 u62 62) u126 126),Z309,Z309⟩,⟨(R (R u87 Z1195 87) u88 88),Z5411,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2195,(R Z6923 u16 16),Z2195,Z2195⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z506 u78 78),(R (R Z4723 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1386,Z5744,Z1386,Z1386⟩,⟨(R u109 Z2313 109),(R Z7179 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3399⟩,⟨⟨Z774,(R (R Z4935 u62 62) u126 126),Z774,Z774⟩,⟨(R u87 Z1618 87),Z6210,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2522,(R Z7425 u88 88),Z2522,Z2522⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5034 u62 62) u102 102) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,(R Z6356 u88 88),Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R (R Z7512 u28 28) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z187,Z4064,Z187,Z187⟩,⟨Z1097,Z5249,Z1097,Z1097⟩,⟨Z2020,Z6755,Z2020,Z2020⟩,(R u120 Z2821 120)⟩,⟨⟨Z365,(R (R Z4461 u62 62) u126 126),Z365,Z365⟩,⟨Z1284,(R (R Z5506 u62 62) u126 126),Z1284,Z1284⟩,⟨(R u107 Z2227 107),(R Z6974 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3105⟩,⟨⟨Z559,Z4768,Z559,Z559⟩,⟨Z1500,(R (R Z5850 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u45 Z2336 45),(R Z7236 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z933,(R (R (R Z5071 u62 62) u78 78) u126 126),Z933,Z933⟩,⟨Z1844,(R (R Z6494 u28 28) u92 92),Z1844,Z1844⟩,⟨(R Z2651 u56 56),(R (R Z7593 u28 28) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4132 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1113,(R (R Z5312 u62 62) u126 126),Z1113,Z1113⟩,⟨Z2056,(R (R Z6840 u28 28) u92 92),Z2056,Z2056⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z400 u88 88),Z4534,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1325,(R (R Z5645 u62 62) u126 126),Z1325,Z1325⟩,⟨(R u43 Z2244 43),Z7003,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z617 u92 92),Z4833,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u96 Z1546 96),Z6016,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2479,(R Z7305 u16 16),Z2479,Z2479⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,(R Z5137 u78 78),Z992,Z992⟩,⟨Z1886,(R (R Z6552 u28 28) u92 92),Z1886,Z1886⟩,⟨Z2678,(R Z7654 u88 88),Z2678,Z2678⟩⟩,⟨⟨Z273,Z4204,Z273,Z273⟩,⟨(R Z1145 u88 88),(R (R Z5388 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2097 u102 102),Z6897,(R Z2097 u102 102),(R Z2097 u102 102)⟩,Z2992⟩,⟨⟨Z472,(R Z4648 u102 102),Z472,Z472⟩,⟨(R Z1355 u92 92),(R (R Z5705 u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2276 107),(R Z7112 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3353⟩,⟨⟨(R Z695 u16 16),(R (R Z4892 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 Z1604 96),(R (R Z6130 u28 28) u92 92),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2510 113),(R Z7365 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3887,Z141,Z141⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5186 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1959,Z6642,Z1959,Z1959⟩,⟨Z2734,(R (R Z7738 u28 28) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z330,Z4280,Z330,Z330⟩,⟨(R (R u87 Z1199 87) u88 88),Z5437,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2202,Z6933,Z2202,Z2202⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z511 u78 78),(R Z4733 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1407 u92 92),(R (R Z5752 u62 62) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2317 109),(R Z7190 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3432⟩,⟨⟨(R u96 Z809 96),(R (R Z4950 u62 62) u126 126),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R Z6245 u16 16) u88 88),(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨(R u49 Z2526 49),(R Z7431 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z905,Z5042,Z905,Z905⟩,⟨(R Z1780 u102 102),Z6388,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2587 49),(R (R Z7526 u28 28) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z191,Z4086,Z191,Z191⟩,⟨Z1101,Z5263,Z1101,Z1101⟩,⟨Z2026,(R Z6772 u16 16),Z2026,Z2026⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z375 u16 16),Z4472,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1302,(R (R Z5596 u62 62) u126 126),Z1302,Z1302⟩,⟨(R u107 Z2232 107),(R Z6978 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4779,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1513,(R (R Z5860 u62 62) u126 126),Z1513,Z1513⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7253 u28 28) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z959 u23 23),(R Z5091 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1858,Z6502,Z1858,Z1858⟩,⟨(R u120 Z2660 120),Z7600,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4144 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1127,(R (R Z5350 u62 62) u126 126),Z1127,Z1127⟩,⟨Z2064,(R (R Z6846 u28 28) u92 92),Z2064,Z2064⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z405 u88 88),Z4594,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1333 u28 28),Z5654,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2248 43),Z7007,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64)⟩,⟨⟨(R u45 Z634 45),Z4844,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z6054 u88 88),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R Z2485 u128 128),(R Z7328 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z999,(R Z5147 u78 78),Z999,Z999⟩,⟨Z1890,(R (R Z6560 u28 28) u92 92),Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R Z7658 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4220,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u87 Z1187 87),(R (R (R Z5395 u62 62) u102 102) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6908,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2997 u126 126)⟩,⟨⟨Z485,(R (R Z4687 u62 62) u126 126),Z485,Z485⟩,⟨Z1360,(R (R Z5723 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z7139,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3375⟩,⟨⟨(R Z746 u16 16),(R (R Z4903 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 Z1608 96),Z6158,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2514 113),(R (R Z7401 u28 28) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3598⟩⟩,⟨⟨⟨Z160,(R Z3980 u78 78),Z160,Z160⟩,⟨(R Z1065 u23 23),Z5199,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1967,Z6696,Z1967,Z1967⟩,⟨(R u120 Z2764 120),(R (R Z7746 u28 28) u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u87 Z336 87),Z4346,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z5452 u62 62) u126 126),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2206,Z6938,Z2206,Z2206⟩,(R u107 Z3045 107)⟩,⟨⟨(R u43 Z528 43),Z4742,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1411 u92 92),(R (R Z5805 u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2322 109),Z7199,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3439⟩,⟨⟨(R u96 Z813 96),Z4982,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1678,(R Z6261 u16 16),Z1678,Z1678⟩,⟨(R u49 Z2530 49),(R (R Z7447 u28 28) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R (R Z5049 u62 62) u126 126),Z922,Z922⟩,⟨(R u43 Z1789 43),Z6444,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),Z7535,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4100,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,(R (R Z5283 u62 62) u126 126),Z1105,Z1105⟩,⟨Z2046,Z6784,Z2046,Z2046⟩,(R u120 Z2872 120)⟩,⟨⟨Z383,Z4494,Z383,Z383⟩,⟨Z1307,(R (R Z5623 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u107 Z2236 107),(R (R Z6993 u28 28) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3211⟩,⟨⟨Z596,Z4788,Z596,Z596⟩,⟨Z1517,(R (R Z5872 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7272,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,(R Z5096 u78 78),Z970,Z970⟩,⟨Z1873,(R (R Z6537 u28 28) u92 92),Z1873,Z1873⟩,⟨(R u120 Z2666 120),(R (R (R Z7643 u28 28) u88 88) u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z258,(R (R Z4160 u78 78) u102 102),Z258,Z258⟩,⟨Z1131,Z5356,Z1131,Z1131⟩,⟨Z2082,Z6852,Z2082,Z2082⟩,Z2960⟩,⟨⟨(R u65 Z437 65),(R (R Z4614 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,(R (R Z5678 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u43 Z2252 43),Z7018,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3321⟩,⟨⟨(R u109 Z660 109),(R (R Z4857 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1588,Z6076,Z1588,Z1588⟩,⟨(R u49 Z2492 49),(R (R Z7339 u16 16) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1008,(R (R Z5165 u78 78) u102 102),Z1008,Z1008⟩,⟨Z1913,Z6578,Z1913,Z1913⟩,⟨(R u113 Z2713 113),(R (R Z7689 u28 28) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4234,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1191 87),Z5402,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2175,(R Z6917 u16 16),Z2175,Z2175⟩,(R u43 Z3009 43)⟩,⟨⟨Z499,(R (R Z4702 u62 62) u126 126),Z499,Z499⟩,⟨(R Z1382 u28 28),(R Z5731 u102 102),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2308 45),(R Z7173 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3388⟩,⟨⟨Z750,(R Z4920 u78 78),Z750,Z750⟩,⟨(R u87 Z1612 87),(R Z6186 u88 88),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2518 113),Z7414,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3632⟩⟩,⟨⟨⟨Z173,(R Z4020 u102 102),Z173,Z173⟩,⟨(R u87 Z1072 87),(R (R Z5206 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2000,(R Z6719 u88 88),Z2000,Z2000⟩,⟨(R (R Z2809 u23 23) u56 56),Z7778,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z348,Z4424,Z348,Z348⟩,⟨Z1254,(R (R Z5479 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u43 Z2214 43),Z6950,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3080⟩,⟨⟨(R u107 Z545 107),(R Z4753 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1477,(R (R Z5816 u62 62) u126 126),Z1477,Z1477⟩,⟨(R u109 Z2326 109),(R (R Z7217 u28 28) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3455⟩,⟨⟨(R u96 Z823 96),Z4995,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6304 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z7454,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5023,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,Z6320,Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z7492,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z184,(R Z4052 u78 78),Z184,Z184⟩,⟨Z1093,Z5242,Z1093,Z1093⟩,⟨Z2012,(R Z6736 u88 88),Z2012,Z2012⟩,⟨(R u120 Z2818 120),Z7791,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z359,Z4450,Z359,Z359⟩,⟨Z1279,Z5494,Z1279,Z1279⟩,⟨(R u43 Z2224 43),Z6967,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u107 Z556 107),(R Z4765 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1493,(R (R (R Z5837 u62 62) u102 102) u126 126),Z1493,Z1493⟩,⟨(R u45 Z2331 45),(R Z7230 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,(R (R Z5065 u78 78) u102 102),Z930,Z930⟩,⟨Z1837,(R Z6470 u88 88),Z1837,Z1837⟩,⟨Z2628,(R Z7574 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z4120,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1110,(R (R Z5301 u62 62) u126 126),Z1110,Z1110⟩,⟨Z2051,(R (R (R Z6819 u28 28) u88 88) u92 92),Z2051,Z2051⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,⟨⟨Z392,Z4512,Z392,Z392⟩,⟨Z1316,(R (R Z5636 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u107 Z2241 107),(R (R Z6998 u28 28) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3248⟩,⟨⟨(R Z614 u92 92),Z4798,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1527,Z6000,Z1527,Z1527⟩,⟨(R Z2457 u16 16),(R (R (R Z7297 u16 16) u28 28) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,(R Z5133 u78 78),Z986,Z986⟩,⟨Z1883,(R (R Z6546 u28 28) u92 92),Z1883,Z1883⟩,⟨(R u120 Z2672 120),(R (R (R Z7650 u28 28) u88 88) u92 92),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z268,(R (R (R Z4184 u62 62) u78 78) u126 126),Z268,Z268⟩,⟨(R Z1142 u88 88),Z5372,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2093,(R (R Z6891 u28 28) u92 92),Z2093,Z2093⟩,Z2986⟩,⟨⟨Z466,(R Z4628 u102 102),Z466,Z466⟩,⟨Z1352,(R (R Z5696 u62 62) u126 126),Z1352,Z1352⟩,⟨(R u107 Z2273 107),Z7086,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3328⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4881 u62 62) u102 102) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 Z1601 96),Z6112,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2507 113),(R (R (R Z7354 u16 16) u28 28) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z5176 u62 62) u78 78) u126 126),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1950,Z6590,Z1950,Z1950⟩,⟨(R u113 Z2725 113),(R (R Z7735 u28 28) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4252,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5415 u62 62) u126 126),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2197,(R Z6925 u16 16),Z2197,Z2197⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z507 u78 78),(R (R Z4724 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1397,(R (R Z5745 u62 62) u126 126),Z1397,Z1397⟩,⟨(R u109 Z2314 109),(R Z7181 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3405⟩,⟨⟨Z775,Z4936,Z775,Z775⟩,⟨(R u96 Z1654 96),Z6218,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2523 49),(R Z7426 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5035 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,(R (R Z6362 u28 28) u92 92),Z1772,Z1772⟩,⟨Z2575,(R (R Z7522 u28 28) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z188,Z4072,Z188,Z188⟩,⟨Z1098,Z5253,Z1098,Z1098⟩,⟨Z2021,(R (R Z6767 u16 16) u88 88),Z2021,Z2021⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨Z366,(R (R Z4462 u62 62) u126 126),Z366,Z366⟩,⟨Z1290,(R (R Z5508 u62 62) u126 126),Z1290,Z1290⟩,⟨(R u107 Z2228 107),(R Z6975 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z565,Z4769,Z565,Z565⟩,⟨Z1501,(R (R Z5852 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u45 Z2338 45),(R (R Z7238 u28 28) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,(R Z5075 u78 78),Z934,Z934⟩,⟨Z1849,(R (R Z6496 u28 28) u92 92),Z1849,Z1849⟩,⟨(R Z2653 u56 56),(R (R Z7595 u28 28) u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4138 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1114,(R (R Z5325 u62 62) u126 126),Z1114,Z1114⟩,⟨Z2058,(R (R Z6842 u28 28) u92 92),Z2058,Z2058⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z402 u88 88),(R (R Z4546 u62 62) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1326,Z5646,Z1326,Z1326⟩,⟨(R u43 Z2245 43),Z7004,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3261 u128 128)⟩,⟨⟨Z618,(R (R Z4836 u62 62) u126 126),Z618,Z618⟩,⟨(R u96 Z1547 96),Z6022,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2482 u128 128),(R Z7311 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z993,(R Z5143 u78 78),Z993,Z993⟩,⟨Z1887,(R (R Z6554 u28 28) u92 92),Z1887,Z1887⟩,⟨Z2681,(R Z7655 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z276,Z4206,Z276,Z276⟩,⟨(R Z1147 u88 88),Z5389,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6901 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2993 u126 126)⟩,⟨⟨Z475,(R (R Z4668 u62 62) u126 126),Z475,Z475⟩,⟨(R Z1356 u92 92),(R (R Z5707 u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2277 107),(R (R Z7128 u28 28) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3357⟩,⟨⟨Z696,(R (R Z4896 u62 62) u126 126),Z696,Z696⟩,⟨(R u96 Z1605 96),(R (R Z6132 u28 28) u92 92),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2511 113),(R Z7366 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3591⟩⟩,⟨⟨⟨Z149,Z3889,Z149,Z149⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z5190 u62 62) u78 78) u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1962,Z6662,Z1962,Z1962⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7739 u28 28) u92 92),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4306 u62 62) u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1213,(R (R Z5441 u62 62) u126 126),Z1213,Z1213⟩,⟨Z2203,(R Z6934 u88 88),Z2203,Z2203⟩,(R u107 Z3041 107)⟩,⟨⟨Z512,Z4734,Z512,Z512⟩,⟨(R Z1408 u92 92),(R (R (R Z5794 u62 62) u102 102) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2319 109),(R (R Z7192 u28 28) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3433⟩,⟨⟨Z810,Z4960,Z810,Z810⟩,⟨(R (R u96 (R Z1675 u88 88) 96) u128 128),(R Z6250 u16 16),(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128)⟩,⟨(R u49 Z2527 49),(R (R Z7434 u28 28) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,Z5044,Z906,Z906⟩,⟨Z1781,(R (R Z6410 u28 28) u92 92),Z1781,Z1781⟩,⟨(R u49 Z2588 49),Z7532,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z192,Z4088,Z192,Z192⟩,⟨Z1102,Z5265,Z1102,Z1102⟩,⟨Z2038,(R Z6773 u16 16),Z2038,Z2038⟩,(R u87 Z2833 87)⟩,⟨⟨(R Z379 u16 16),Z4480,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1304,Z5597,Z1304,Z1304⟩,⟨(R u107 Z2233 107),(R Z6980 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4782 u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1514,(R (R Z5862 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7255 u28 28) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z967 87),(R Z5093 u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1859,Z6522,Z1859,Z1859⟩,⟨Z2662,Z7601,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z239 65),(R Z4146 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1128,Z5352,Z1128,Z1128⟩,⟨Z2067,Z6849,Z2067,Z2067⟩,Z2942⟩,⟨⟨(R u1 Z414 1),Z4596,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1338,Z5658,Z1338,Z1338⟩,⟨(R u43 Z2249 43),Z7009,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩,⟨⟨(R u45 Z637 45),(R (R Z4847 u62 62) u126 126),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1572,(R (R Z6064 u28 28) u92 92),Z1572,Z1572⟩,⟨(R Z2486 u128 128),(R (R (R (R Z7333 u16 16) u28 28) u88 88) u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,(R (R Z5157 u78 78) u102 102),Z1001,Z1001⟩,⟨(R u45 Z1892 45),(R (R Z6562 u28 28) u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2700 49),(R Z7669 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4224 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1188 87),(R Z5396 u102 102),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6910,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2998 u126 126)⟩,⟨⟨Z488,(R (R Z4688 u62 62) u126 126),Z488,Z488⟩,⟨Z1371,Z5724,Z1371,Z1371⟩,⟨(R u45 Z2300 45),Z7140,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3378⟩,⟨⟨(R Z747 u16 16),(R Z4906 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1609 87),Z6160,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2515 113),Z7402,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3606⟩⟩,⟨⟨⟨Z161,Z3984,Z161,Z161⟩,⟨Z1067,(R Z5200 u102 102),Z1067,Z1067⟩,⟨Z1996,Z6713,Z1996,Z1996⟩,⟨(R u120 Z2773 120),(R (R Z7752 u28 28) u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u87 Z340 87),Z4348,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R Z1225 u23 23) u32 32) u56 56),Z5458,(R (R (R Z1225 u23 23) u32 32) u56 56),(R (R (R Z1225 u23 23) u32 32) u56 56)⟩,⟨(R u43 Z2210 43),Z6941,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3052⟩,⟨⟨(R u43 Z530 43),(R (R Z4749 u62 62) u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1466,Z5808,Z1466,Z1466⟩,⟨(R u109 Z2323 109),(R (R Z7205 u28 28) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3451⟩,⟨⟨(R u96 Z820 96),Z4984,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6269 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7448 u28 28) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z923,(R (R Z5054 u62 62) u126 126),Z923,Z923⟩,⟨(R u43 Z1801 43),(R (R (R Z6456 u28 28) u88 88) u92 92),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2605 113),Z7536,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4113 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1106,Z5284,Z1106,Z1106⟩,⟨Z2047,(R (R Z6796 u28 28) u92 92),Z2047,Z2047⟩,(R u120 Z2878 120)⟩,⟨⟨Z384,Z4496,Z384,Z384⟩,⟨Z1312,Z5624,Z1312,Z1312⟩,⟨(R u107 Z2237 107),(R (R Z6994 u28 28) u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u64 Z3213 64)⟩,⟨⟨Z602,(R Z4791 u102 102),Z602,Z602⟩,⟨Z1518,Z5953,Z1518,Z1518⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7276,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R (R (R Z5100 u62 62) u78 78) u126 126),Z971,Z971⟩,⟨Z1875,(R (R Z6538 u28 28) u92 92),Z1875,Z1875⟩,⟨(R u120 Z2667 120),(R (R (R Z7644 u28 28) u88 88) u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z261,(R Z4166 u78 78),Z261,Z261⟩,⟨Z1138,Z5358,Z1138,Z1138⟩,⟨(R u120 Z2083 120),Z6853,(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z2962⟩,⟨⟨(R u65 Z440 65),(R (R Z4616 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,Z5679,Z1342,Z1342⟩,⟨(R u107 Z2269 107),Z7032,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3322⟩,⟨⟨(R u109 Z663 109),Z4858,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1591,Z6084,Z1591,Z1591⟩,⟨(R u49 Z2495 49),(R (R (R Z7343 u16 16) u28 28) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1018,(R (R Z5167 u78 78) u102 102),Z1018,Z1018⟩,⟨(R u109 Z1930 109),Z6582,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),(R (R Z7691 u28 28) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨(R u87 Z1192 87),(R (R Z5406 u62 62) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2176,(R Z6919 u16 16),Z2176,Z2176⟩,(R u43 Z3015 43)⟩,⟨⟨Z500,(R (R Z4704 u62 62) u126 126),Z500,Z500⟩,⟨(R Z1383 u28 28),Z5733,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2309 45),(R (R Z7176 u16 16) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3392⟩,⟨⟨Z756,Z4922,Z756,Z756⟩,⟨Z1614,(R (R Z6194 u28 28) u92 92),Z1614,Z1614⟩,⟨(R u113 Z2519 113),Z7415,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3633⟩⟩,⟨⟨⟨Z174,Z4032,Z174,Z174⟩,⟨(R u87 Z1082 87),Z5213,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2002,(R (R Z6721 u28 28) u92 92),Z2002,Z2002⟩,⟨(R (R Z2810 u23 23) u56 56),Z7779,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z353,Z4428,Z353,Z353⟩,⟨Z1255,(R Z5482 u102 102),Z1255,Z1255⟩,⟨(R u43 Z2216 43),(R Z6959 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3092⟩,⟨⟨(R u107 Z547 107),(R Z4757 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1489,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1489,Z1489⟩,⟨(R u109 Z2327 109),Z7223,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3456⟩,⟨⟨(R Z825 u78 78),(R (R Z5000 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1731,(R (R Z6310 u28 28) u92 92),Z1731,Z1731⟩,⟨(R u113 Z2551 113),Z7455,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5027 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,Z6334,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R (R (R Z7502 u28 28) u88 88) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z185,Z4054,Z185,Z185⟩,⟨Z1095,(R (R Z5245 u62 62) u126 126),Z1095,Z1095⟩,⟨Z2017,Z6739,Z2017,Z2017⟩,⟨(R u120 Z2819 120),Z7792,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z360,Z4458,Z360,Z360⟩,⟨Z1281,(R (R Z5497 u62 62) u126 126),Z1281,Z1281⟩,⟨(R u43 Z2225 43),(R (R (R Z6972 u28 28) u88 88) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1494,(R (R Z5841 u62 62) u126 126),Z1494,Z1494⟩,⟨(R u45 Z2333 45),(R Z7234 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3464⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z931,(R Z5068 u78 78),Z931,Z931⟩,⟨Z1838,(R Z6478 u88 88),Z1838,Z1838⟩,⟨Z2648,(R (R Z7578 u28 28) u92 92),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z225 65),(R Z4124 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1111,(R (R Z5305 u62 62) u126 126),Z1111,Z1111⟩,⟨Z2053,(R Z6820 u88 88),Z2053,Z2053⟩,(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,⟨⟨Z394,Z4520,Z394,Z394⟩,⟨Z1317,Z5637,Z1317,Z1317⟩,⟨Z2242,(R (R Z6999 u28 28) u92 92),Z2242,Z2242⟩,Z3250⟩,⟨⟨(R Z615 u92 92),Z4804,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1536,Z6002,Z1536,Z1536⟩,⟨Z2474,(R Z7298 u16 16),Z2474,Z2474⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R Z5135 u78 78),Z989,Z989⟩,⟨Z1884,(R (R Z6548 u28 28) u92 92),Z1884,Z1884⟩,⟨(R u120 Z2673 120),(R Z7652 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z270,(R Z4188 u78 78),Z270,Z270⟩,⟨(R Z1143 u88 88),(R Z5382 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 Z2094 120),Z6892,(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z2987⟩,⟨⟨Z470,(R (R (R Z4642 u62 62) u102 102) u126 126),Z470,Z470⟩,⟨Z1353,(R (R Z5700 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u107 Z2274 107),Z7098,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3339⟩,⟨⟨(R Z693 u16 16),(R Z4882 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u96 Z1602 96),(R Z6124 u88 88),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2508 113),(R (R (R Z7357 u16 16) u28 28) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (R Z5181 u62 62) u78 78) u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1955,Z6616,Z1955,Z1955⟩,⟨(R u113 Z2726 113),(R (R Z7736 u28 28) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z328,Z4264,Z328,Z328⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5417 u62 62) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2200,(R Z6926 u16 16),Z2200,Z2200⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z508 u78 78),(R (R Z4730 u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1398,Z5746,Z1398,Z1398⟩,⟨(R u109 Z2315 109),(R Z7182 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3415⟩,⟨⟨Z776,Z4940,Z776,Z776⟩,⟨(R u96 (R (R Z1672 u88 88) u92 92) 96),Z6220,(R u96 (R (R Z1672 u88 88) u92 92) 96),(R u96 (R (R Z1672 u88 88) u92 92) 96)⟩,⟨(R u49 Z2524 49),(R Z7429 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,(R (R Z5040 u62 62) u126 126),Z894,Z894⟩,⟨(R Z1778 u102 102),(R (R Z6364 u28 28) u92 92),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2576 49),(R (R Z7523 u28 28) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,Z4076,Z189,Z189⟩,⟨Z1099,(R (R Z5256 u62 62) u126 126),Z1099,Z1099⟩,⟨Z2023,(R (R (R Z6769 u16 16) u28 28) u92 92),Z2023,Z2023⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨Z369,(R (R Z4464 u62 62) u126 126),Z369,Z369⟩,⟨Z1293,Z5591,Z1293,Z1293⟩,⟨(R u107 Z2229 107),(R Z6976 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4771,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1506,Z5854,Z1506,Z1506⟩,⟨(R u109 Z2356 109),(R (R Z7248 u28 28) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,(R (R (R Z5086 u62 62) u78 78) u126 126),Z936,Z936⟩,⟨Z1850,Z6498,Z1850,Z1850⟩,⟨(R Z2654 u56 56),Z7598,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4140 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1115,(R Z5344 u102 102),Z1115,Z1115⟩,⟨Z2060,(R (R Z6843 u28 28) u92 92),Z2060,Z2060⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z403 u88 88),(R (R Z4548 u62 62) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1327,(R (R Z5650 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u43 Z2246 43),Z7005,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u45 Z622 45),Z4838,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1550,Z6036,Z1550,Z1550⟩,⟨Z2483,(R (R Z7320 u16 16) u88 88),Z2483,Z2483⟩,Z3547⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,⟨Z995,(R Z5145 u78 78),Z995,Z995⟩,⟨Z1888,(R (R Z6556 u28 28) u92 92),Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R Z7656 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z285,Z4208,Z285,Z285⟩,⟨(R u87 Z1185 87),(R Z5390 u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6905 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z2994 u126 126)⟩,⟨⟨Z477,(R (R Z4685 u62 62) u126 126),Z477,Z477⟩,⟨(R Z1357 u92 92),Z5718,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2278 107),(R (R Z7129 u28 28) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3372⟩,⟨⟨(R Z697 u16 16),Z4897,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u96 (R u87 Z1606 87) 96),Z6140,(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨(R u113 Z2512 113),(R Z7368 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3593⟩⟩,⟨⟨⟨Z158,Z3890,Z158,Z158⟩,⟨Z1042,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1042,Z1042⟩,⟨Z1964,Z6676,Z1964,Z1964⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7743 u28 28) u92 92),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4308 u62 62) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1222 u23 23) u32 32),Z5443,(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨Z2204,(R (R Z6936 u28 28) u92 92),Z2204,Z2204⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z519 43),Z4736,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1409 u92 92),(R (R Z5800 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2320 109),Z7194,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3434⟩,⟨⟨(R u96 Z811 96),Z4961,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R (R Z6254 u16 16) u28 28) u92 92),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128)⟩,⟨(R u49 Z2528 49),(R (R Z7444 u28 28) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R (R Z5045 u62 62) u126 126),Z908,Z908⟩,⟨(R Z1782 u102 102),(R (R Z6412 u28 28) u92 92),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2602 113),Z7533,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z193,(R Z4092 u102 102),Z193,Z193⟩,⟨Z1103,(R (R Z5266 u62 62) u126 126),Z1103,Z1103⟩,⟨Z2043,(R Z6781 u88 88),Z2043,Z2043⟩,(R u120 Z2867 120)⟩,⟨⟨Z380,(R Z4484 u102 102),Z380,Z380⟩,⟨Z1305,(R (R Z5606 u62 62) u126 126),Z1305,Z1305⟩,⟨(R u107 Z2234 107),(R (R Z6982 u28 28) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4786,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1515,(R (R Z5866 u62 62) u126 126),Z1515,Z1515⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7261,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z968 87),(R (R Z5094 u78 78) u102 102),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1862,(R (R Z6534 u28 28) u92 92),Z1862,Z1862⟩,⟨Z2663,Z7602,Z2663,Z2663⟩⟩,⟨⟨Z244,(R Z4148 u78 78),Z244,Z244⟩,⟨Z1129,Z5354,Z1129,Z1129⟩,⟨Z2080,Z6850,Z2080,Z2080⟩,Z2946⟩,⟨⟨Z429,Z4598,Z429,Z429⟩,⟨Z1339,(R (R Z5661 u62 62) u126 126),Z1339,Z1339⟩,⟨(R u43 Z2250 43),Z7012,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3318⟩,⟨⟨(R u109 Z657 109),Z4848,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1584,Z6066,Z1584,Z1584⟩,⟨(R u49 Z2490 49),(R (R Z7334 u16 16) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1002,(R Z5162 u78 78),Z1002,Z1002⟩,⟨(R u45 Z1899 45),(R (R Z6564 u28 28) u92 92),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2708 113),(R Z7683 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4226,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u87 Z1189 87),Z5400,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6911,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2999⟩,⟨⟨Z489,Z4692,Z489,Z489⟩,⟨Z1375,(R Z5727 u102 102),Z1375,Z1375⟩,⟨(R u45 Z2301 45),Z7141,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3380⟩,⟨⟨(R Z748 u16 16),(R (R Z4913 u78 78) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1610,Z6174,Z1610,Z1610⟩,⟨(R u113 Z2516 113),(R Z7411 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3613⟩⟩,⟨⟨⟨Z164,Z4004,Z164,Z164⟩,⟨(R u87 Z1070 87),Z5201,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1997,Z6714,Z1997,Z1997⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7764 u28 28) u92 92),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4362 u62 62) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R Z5462 u62 62) u126 126),(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R (R Z1226 u23 23) u32 32) u56 56)⟩,⟨(R u43 Z2212 43),Z6942,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u43 Z531 43),Z4750,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1468,(R (R Z5809 u62 62) u126 126),Z1468,Z1468⟩,⟨(R u109 Z2324 109),Z7206,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3452⟩,⟨⟨Z821,(R (R Z4989 u62 62) u126 126),Z821,Z821⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6282 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7449 u28 28) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,(R (R Z5056 u62 62) u126 126),Z924,Z924⟩,⟨(R u107 Z1815 107),(R Z6458 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R (R (R Z7568 u28 28) u88 88) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4114 u62 62) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1107,(R (R (R Z5290 u62 62) u102 102) u126 126),Z1107,Z1107⟩,⟨Z2048,Z6797,Z2048,Z2048⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨Z386,Z4502,Z386,Z386⟩,⟨Z1313,(R Z5627 u102 102),Z1313,Z1313⟩,⟨(R u107 Z2238 107),(R (R Z6995 u28 28) u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 Z3218 64)⟩,⟨⟨Z609,Z4792,Z609,Z609⟩,⟨Z1519,Z5956,Z1519,Z1519⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7294 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z979 87),(R Z5101 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1876,(R (R Z6540 u28 28) u92 92),Z1876,Z1876⟩,⟨Z2668,(R (R (R Z7646 u28 28) u88 88) u92 92),Z2668,Z2668⟩⟩,⟨⟨Z262,(R Z4168 u78 78),Z262,Z262⟩,⟨Z1139,(R (R Z5361 u62 62) u126 126),Z1139,Z1139⟩,⟨Z2084,Z6856,Z2084,Z2084⟩,Z2975⟩,⟨⟨(R u65 Z449 65),Z4618,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,(R (R (R Z5685 u62 62) u102 102) u126 126),Z1343,Z1343⟩,⟨(R u107 Z2270 107),(R (R Z7056 u16 16) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3324⟩,⟨⟨(R u109 Z664 109),(R (R Z4874 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1594 u23 23) u32 32),Z6086,(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨(R u49 Z2499 49),(R Z7344 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,(R (R Z5169 u78 78) u102 102),Z1019,Z1019⟩,⟨(R u109 Z1931 109),Z6584,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R (R Z7693 u28 28) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z302,Z4242,Z302,Z302⟩,⟨(R u87 Z1193 87),Z5407,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2177,(R (R Z6920 u16 16) u88 88),Z2177,Z2177⟩,(R u43 Z3018 43)⟩,⟨⟨Z501,(R (R Z4721 u62 62) u126 126),Z501,Z501⟩,⟨(R Z1384 u28 28),(R (R Z5736 u62 62) u126 126),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2310 45),(R Z7177 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3393⟩,⟨⟨Z772,Z4924,Z772,Z772⟩,⟨(R u87 Z1615 87),(R (R Z6196 u28 28) u92 92),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2520 113),Z7419,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3635⟩⟩,⟨⟨⟨Z178,(R (R Z4042 u62 62) u126 126),Z178,Z178⟩,⟨(R u87 Z1083 87),(R Z5214 u102 102),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2003,Z6722,Z2003,Z2003⟩,⟨(R u120 Z2815 120),Z7784,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z354,Z4436,Z354,Z354⟩,⟨Z1260,(R (R (R Z5486 u62 62) u102 102) u126 126),Z1260,Z1260⟩,⟨(R u43 Z2218 43),(R (R Z6961 u28 28) u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u107 Z548 107),(R Z4759 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1490,(R (R (R Z5826 u62 62) u102 102) u126 126),Z1490,Z1490⟩,⟨(R u109 Z2328 109),Z7225,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5010 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,(R (R Z6312 u28 28) u92 92),Z1742,Z1742⟩,⟨(R u113 Z2552 113),Z7456,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5028,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z6340,Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R Z7503 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z186,Z4056,Z186,Z186⟩,⟨Z1096,Z5246,Z1096,Z1096⟩,⟨Z2018,(R (R Z6754 u28 28) u92 92),Z2018,Z2018⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨Z363,Z4460,Z363,Z363⟩,⟨Z1283,(R (R Z5501 u62 62) u126 126),Z1283,Z1283⟩,⟨(R u107 Z2226 107),(R Z6973 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u107 Z558 107),(R Z4767 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1497,(R (R Z5845 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u45 Z2334 45),(R Z7235 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,(R Z5070 u78 78),Z932,Z932⟩,⟨Z1841,(R Z6484 u88 88),Z1841,Z1841⟩,⟨(R Z2650 u56 56),(R (R Z7588 u28 28) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4130 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1112,(R (R Z5310 u62 62) u126 126),Z1112,Z1112⟩,⟨Z2054,(R (R Z6839 u28 28) u92 92),Z2054,Z2054⟩,(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩,⟨⟨Z397,(R Z4524 u102 102),Z397,Z397⟩,⟨Z1324,(R (R Z5641 u62 62) u126 126),Z1324,Z1324⟩,⟨(R u43 Z2243 43),Z7002,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z616 u92 92),(R (R Z4811 u62 62) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1540 u32 32),Z6012,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨Z2476,(R Z7303 u16 16),Z2476,Z2476⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z990,(R (R (R Z5136 u62 62) u78 78) u126 126),Z990,Z990⟩,⟨Z1885,(R (R Z6550 u28 28) u92 92),Z1885,Z1885⟩,⟨Z2674,(R Z7653 u88 88),Z2674,Z2674⟩⟩,⟨⟨Z272,Z4202,Z272,Z272⟩,⟨(R Z1144 u88 88),Z5383,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2095 120),Z6895,(R u120 Z2095 120),(R u120 Z2095 120)⟩,Z2988⟩,⟨⟨Z471,(R (R (R Z4644 u62 62) u102 102) u126 126),Z471,Z471⟩,⟨(R Z1354 u92 92),Z5701,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2275 107),(R Z7109 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3351⟩,⟨⟨(R Z694 u16 16),(R (R Z4887 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u96 (R u87 Z1603 87) 96),Z6126,(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨(R u113 Z2509 113),(R (R (R Z7360 u16 16) u28 28) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3578⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨(R Z1038 u88 88),(R (R (R Z5185 u62 62) u78 78) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1956,Z6640,Z1956,Z1956⟩,⟨Z2731,(R (R Z7737 u28 28) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z329 87),Z4272,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5436,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2201,(R Z6928 u16 16),Z2201,Z2201⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z510 u78 78),(R (R Z4732 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1399,(R (R Z5750 u62 62) u126 126),Z1399,Z1399⟩,⟨(R u109 Z2316 109),Z7189,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3420⟩,⟨⟨Z808,Z4945,Z808,Z808⟩,⟨(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),Z6222,(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128)⟩,⟨(R u49 Z2525 49),(R Z7430 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z904,Z5041,Z904,Z904⟩,⟨(R Z1779 u102 102),Z6378,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2579 49),(R (R Z7525 u28 28) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z190,Z4080,Z190,Z190⟩,⟨Z1100,Z5262,Z1100,Z1100⟩,⟨Z2025,(R Z6770 u16 16),Z2025,Z2025⟩,Z2827⟩,⟨⟨Z372,Z4468,Z372,Z372⟩,⟨Z1296,Z5593,Z1296,Z1296⟩,⟨(R u107 Z2230 107),(R Z6977 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z587 u16 16),Z4775,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1507,(R (R Z5855 u62 62) u126 126),Z1507,Z1507⟩,⟨(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R Z7252 u28 28) u92 92),(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (R Z2381 u78 78) u102 102) u126 126)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z958 u23 23),(R Z5090 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1853,Z6501,Z1853,Z1853⟩,⟨(R u120 Z2659 120),Z7599,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4142 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1126,Z5345,Z1126,Z1126⟩,⟨Z2062,(R (R Z6844 u28 28) u92 92),Z2062,Z2062⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z404 u88 88),(R Z4592 u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1330 u28 28),(R (R Z5652 u62 62) u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2247 43),Z7006,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u45 Z628 45),Z4840,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u96 Z1556 96),Z6044,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2484 u128 128),(R (R (R Z7322 u16 16) u28 28) u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3548⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z996,(R (R (R Z5146 u62 62) u78 78) u126 126),Z996,Z996⟩,⟨Z1889,(R (R Z6558 u28 28) u92 92),Z1889,Z1889⟩,⟨(R u49 Z2688 49),(R Z7657 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4218,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1186 87),(R Z5394 u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6907 u28 28) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2995 u126 126)⟩,⟨⟨Z478,(R (R Z4686 u62 62) u126 126),Z478,Z478⟩,⟨(R Z1359 u92 92),Z5720,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2298 45),Z7138,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3373⟩,⟨⟨Z724,(R (R Z4901 u62 62) u126 126),Z724,Z724⟩,⟨(R u96 (R u87 Z1607 87) 96),Z6148,(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨(R u113 Z2513 113),(R Z7377 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3595⟩⟩,⟨⟨⟨Z159,Z3976,Z159,Z159⟩,⟨(R Z1063 u23 23),Z5195,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1965,Z6692,Z1965,Z1965⟩,⟨(R Z2757 u56 56),(R (R Z7744 u28 28) u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z335,Z4312,Z335,Z335⟩,⟨(R (R (R Z1223 u23 23) u32 32) u56 56),Z5448,(R (R (R Z1223 u23 23) u32 32) u56 56),(R (R (R Z1223 u23 23) u32 32) u56 56)⟩,⟨Z2205,Z6937,Z2205,Z2205⟩,(R u107 Z3044 107)⟩,⟨⟨(R u43 Z522 43),Z4740,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1410 u92 92),Z5801,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2321 109),Z7198,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3436⟩,⟨⟨Z812,(R (R Z4964 u62 62) u126 126),Z812,Z812⟩,⟨(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R (R Z6256 u16 16) u28 28) u92 92),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128)⟩,⟨(R u49 Z2529 49),(R (R Z7445 u28 28) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z920,Z5048,Z920,Z920⟩,⟨Z1784,Z6424,Z1784,Z1784⟩,⟨(R u113 Z2603 113),Z7534,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z4094,Z194,Z194⟩,⟨Z1104,Z5282,Z1104,Z1104⟩,⟨Z2044,(R (R Z6783 u28 28) u92 92),Z2044,Z2044⟩,(R u120 Z2869 120)⟩,⟨⟨Z381,Z4492,Z381,Z381⟩,⟨Z1306,Z5620,Z1306,Z1306⟩,⟨(R u107 Z2235 107),(R (R Z6992 u28 28) u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3153 u126 126)⟩,⟨⟨Z592,Z4787,Z592,Z592⟩,⟨Z1516,(R (R Z5868 u62 62) u126 126),Z1516,Z1516⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7262,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z969 87),(R Z5095 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1863,(R (R Z6536 u28 28) u92 92),Z1863,Z1863⟩,⟨(R u120 Z2665 120),(R (R (R Z7633 u28 28) u88 88) u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z247,(R Z4156 u78 78),Z247,Z247⟩,⟨Z1130,(R Z5355 u102 102),Z1130,Z1130⟩,⟨(R u120 Z2081 120),Z6851,(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z2949⟩,⟨⟨(R u65 Z434 65),Z4600,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1340,Z5673,Z1340,Z1340⟩,⟨(R u43 Z2251 43),Z7016,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3320⟩,⟨⟨(R u109 Z659 109),Z4854,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1585,Z6069,Z1585,Z1585⟩,⟨(R u49 Z2491 49),(R (R Z7335 u16 16) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1005,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1005,Z1005⟩,⟨(R u45 Z1904 45),Z6574,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2712 113),(R (R Z7688 u28 28) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4232,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1190 87),(R (R Z5401 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2155,Z6913,Z2155,Z2155⟩,(R u43 Z3005 43)⟩,⟨⟨Z495,Z4698,Z495,Z495⟩,⟨(R Z1381 u28 28),(R (R (R Z5730 u62 62) u102 102) u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2306 45),Z7142,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3384⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4919 u62 62) u78 78) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1611,Z6184,Z1611,Z1611⟩,⟨(R u113 Z2517 113),(R (R Z7413 u28 28) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3620⟩⟩,⟨⟨⟨Z172,Z4016,Z172,Z172⟩,⟨(R u87 Z1071 87),Z5203,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1999,(R Z6715 u16 16),Z1999,Z1999⟩,⟨Z2787,Z7777,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4364 u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1227 u32 32) u56 56),Z5474,(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R u43 Z2213 43),(R (R Z6949 u28 28) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u107 Z542 107),(R Z4751 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1471,(R (R Z5814 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u109 Z2325 109),(R Z7215 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3454⟩,⟨⟨(R u96 Z822 96),Z4993,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6296,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7451 u28 28) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3741,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R Z5058 u78 78),Z926,Z926⟩,⟨(R u107 Z1828 107),(R Z6460 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),(R Z7569 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4115 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1108,(R Z5291 u102 102),Z1108,Z1108⟩,⟨Z2049,(R (R Z6808 u28 28) u92 92),Z2049,Z2049⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨Z388,(R (R Z4506 u62 62) u126 126),Z388,Z388⟩,⟨Z1314,(R (R (R Z5630 u62 62) u102 102) u126 126),Z1314,Z1314⟩,⟨(R u107 Z2239 107),(R (R Z6996 u28 28) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z612 u92 92),Z4794,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1524,(R (R Z5990 u28 28) u92 92),Z1524,Z1524⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7295 u16 16) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z980 87),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1879,(R (R Z6542 u28 28) u92 92),Z1879,Z1879⟩,⟨Z2669,(R (R (R Z7647 u28 28) u88 88) u92 92),Z2669,Z2669⟩⟩,⟨⟨Z263,(R Z4178 u78 78),Z263,Z263⟩,⟨Z1140,Z5362,Z1140,Z1140⟩,⟨(R u120 Z2085 120),(R Z6885 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z2976⟩,⟨⟨Z459,Z4620,Z459,Z459⟩,⟨Z1350,(R Z5686 u102 102),Z1350,Z1350⟩,⟨(R u107 Z2271 107),(R Z7070 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3325⟩,⟨⟨(R Z665 u78 78),Z4875,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u96 Z1599 96),Z6096,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2505 49),(R Z7351 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R (R (R (R Z5170 u62 62) u78 78) u102 102) u126 126),Z1025,Z1025⟩,⟨(R Z1939 u102 102),Z6586,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2719 113),(R (R Z7695 u28 28) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z305,(R (R Z4246 u62 62) u126 126),Z305,Z305⟩,⟨(R u87 Z1194 87),(R (R Z5410 u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2178,(R (R (R Z6922 u16 16) u28 28) u92 92),Z2178,Z2178⟩,(R u43 Z3019 43)⟩,⟨⟨Z505,(R (R Z4722 u62 62) u126 126),Z505,Z505⟩,⟨(R Z1385 u28 28),(R (R Z5741 u62 62) u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2312 45),(R (R (R Z7178 u16 16) u28 28) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3395⟩,⟨⟨Z773,Z4928,Z773,Z773⟩,⟨Z1617,Z6198,Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R (R (R Z7424 u28 28) u88 88) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3639⟩⟩,⟨⟨⟨Z179,(R (R Z4044 u62 62) u126 126),Z179,Z179⟩,⟨(R u87 Z1084 87),(R (R Z5220 u62 62) u126 126),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2006,Z6725,Z2006,Z2006⟩,⟨(R u120 Z2816 120),Z7787,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z356,(R Z4440 u102 102),Z356,Z356⟩,⟨Z1266,(R Z5487 u102 102),Z1266,Z1266⟩,⟨(R u43 Z2219 43),Z6962,(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u107 Z551 107),(R (R Z4760 u78 78) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1491,(R (R (R Z5830 u62 62) u102 102) u126 126),Z1491,Z1491⟩,⟨Z2329,(R (R (R Z7228 u28 28) u88 88) u92 92),Z2329,Z2329⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5011,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1745,Z6314,Z1745,Z1745⟩,⟨(R u113 Z2553 113),Z7457,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30476 ok30476)
