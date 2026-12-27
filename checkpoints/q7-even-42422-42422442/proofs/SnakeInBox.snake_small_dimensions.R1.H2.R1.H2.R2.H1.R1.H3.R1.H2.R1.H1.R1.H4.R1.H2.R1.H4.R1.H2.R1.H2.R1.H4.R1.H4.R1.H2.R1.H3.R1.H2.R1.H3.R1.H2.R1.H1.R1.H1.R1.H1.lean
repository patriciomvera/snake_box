import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s27835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 8707800052675719594040) (lf 57349)) (node (lf 1368103) (lf 4295393326) (lf 1368103) (lf 1368103)) (node (lf 69823350956091) (lf 1062965523690389572) (lf 69823350956091) (lf 69823350956091)) (node (lf 843877) (lf 6789203541226405904404) (lf 843877) (lf 843877))) (node (node (lf 84122371432581) (lf 3228003) (lf 84122371432581) (lf 84122371432581)) (node (lf 59927477723173) (lf 1080963974449463350) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453641) (lf 8707709954294892953608) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846250155) (lf 936849888300892216) (lf 16846250155) (lf 16846250155))) (node (node (lf 114909770817673) (lf 79171280027664) (lf 114909770817673) (lf 114909770817673)) (node (lf 92484965266054652776169490) (lf 954875279242330188) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092016033906830) (lf 801734195516096524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 9002947946860493013028) (lf 1990771) (lf 1990771))) (node (node (lf 7969822186296669536392) (lf 774706000413687838) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558553) (lf 116009483894820) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728711) (lf 7231862345302922264590) (lf 1728711) (lf 1728711)) (node (lf 8523817073) (lf 9002893906963499352106) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1335435) (lf 3408183) (lf 8781713131959281877052) (lf 1335435)) (node (lf 12416589989) (lf 113256140750894) (lf 12416589989) (lf 12416589989)) (node (lf 140200551866551) (lf 5460875831733246869512) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990819) (lf 9002947938064399990804) (lf 1990819) (lf 1990819))) (node (node (lf 909820593553129611) (lf 3342703) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1062952877965025450) (lf 102262903668794) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 972891882211819656) (lf 846754799297871884) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 130307497500845) (lf 134151156957288) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29138736029715) (lf 79172890787856) (lf 29138736029715) (lf 29138736029715)) (node (lf 64325255864371) (lf 116556555026516) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192721) (lf 1098975073886666764) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443654372) (lf 9002803832771928522790) (lf 16443654372) (lf 16443654372))) (node (node (lf 12684894357) (lf 837756400431480862) (lf 12684894357) (lf 12684894357)) (node (lf 94902964506261946789871642) (lf 1004406082002976804) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901705) (lf 6936804512115580141582) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 828759095439196208) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 8053588020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 11806208975238779568176) (lf 828750301493657608) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 792724804620124198) (lf 16443547813) (lf 16443547813))) (node (node (lf 81604190059559036492267526) (lf 13086752814) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637770743823) (lf 112158508154944) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928820162573) (lf 96767761055756) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735759) (lf 6567833613938326896676) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080579607) (lf 79173159682064) (lf 2080579607) (lf 2080579607)) (node (lf 64324987297813) (lf 950357387037261832) (lf 64324987297813) (lf 64324987297813)) (node (lf 696403) (lf 103361072824332) (lf 696403) (lf 696403)) (node (lf 8121131113) (lf 9002893904764476096550) (lf 8121131113) (lf 8121131113))) (node (node (lf 88521357615247) (lf 954849988864278558) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001528610987) (lf 950367284923760682) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810643) (lf 792721505279934484) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 1062946276331290672) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350187) (lf 918834384642506806) (lf 33538393350187) (lf 33538393350187)) (node (lf 8412670172896167502018) (lf 6936741458422261956616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282196226605860044900) (lf 846773497706807344) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 44531361898509) (lf 13087211616) (lf 44531361898509) (lf 44531361898509)) (node (lf 11216124826914795126800) (lf 8322482240) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535523139655) (lf 855774093314916364) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194641) (lf 7674674287159932289060) (lf 7584194641) (lf 7584194641))) (node (node (lf 10330573028832560988180) (lf 837753100017549336) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802505339063) (lf 122608163454988) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206549) (lf 6789068429939049660430) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389369917) (lf 8707664936990316838954) (lf 8389369917) (lf 8389369917))) (node (node (lf 352291) (lf 94566321913900) (lf 352291) (lf 352291)) (node (lf 35738221977645) (lf 1098994319501459506) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321741) (lf 8707601874500905631764) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 8781587025672157134898) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548871) (lf 3195179) (lf 1098979471933636664) (lf 548871)) (node (lf 10847144912192639614982) (lf 100059853537326) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356146207) (lf 129756532932712) (lf 35738356146207) (lf 35738356146207)) (node (lf 942187) (lf 8707664924895688933396) (lf 942187) (lf 942187))) (node (node (lf 13490069641) (lf 3211625) (lf 13490069641) (lf 13490069641)) (node (lf 103915728511147) (lf 927843783054721082) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729796874249) (lf 936823496263729160) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930637) (lf 882808891795603516) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 936845490254913678) (lf 900799095143563280) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 102816619585683) (lf 112158508318796) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523155985) (lf 882798990016725004) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662515) (lf 6494019617145101828134) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302683) (lf 837756396002197534) (lf 1302683) (lf 1302683)) (node (lf 66524816023605) (lf 116010289201200) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826967) (lf 6936723447322287325198) (lf 1826967) (lf 1826967)) (node (lf 8523751489) (lf 1071950177185366058) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 872488965) (lf 3211577) (lf 1099009158747635816) (lf 872488965)) (node (lf 828759099600830600) (lf 8322285614) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 139650796044470) (lf 6936615357632695353352) (lf 139650796044470) (lf 139650796044470)) (node (lf 7852597349) (lf 792723705108496420) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797105876965343236) (lf 3228021) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637904994347) (lf 1144016568390221882) (lf 34637904994347) (lf 34637904994347)) (node (lf 5302214667) (lf 87970862497804) (lf 5302214667) (lf 5302214667)) (node (lf 1080994218401956012) (lf 6936723459416915230756) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46732801155093) (lf 900799098364952592) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 131949717749856) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858316945) (lf 1062947375842476044) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443539668) (lf 9002812839971183280166) (lf 16443539668) (lf 16443539668))) (node (node (lf 103364831690900) (lf 927828389891932190) (lf 103364831690900) (lf 103364831690900)) (node (lf 105016045559987) (lf 1098994318561935396) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368537) (lf 8707691943194918322190) (lf 14564368537) (lf 14564368537)) (node (lf 3252619) (lf 7231970450385677025328) (lf 3252619) (lf 3252619)))) (node (node (node (lf 882795696851320965) (lf 3260741) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 90068884532267569981440010) (lf 112158239719476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1630403) (lf 87970057879560) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1098969579281874982) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 102265520652346) (lf 87420906365063) (lf 87420906365063)) (node (lf 61027123585063) (lf 116554675683392) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912724082885) (lf 104464342564876) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317913796814) (lf 7674638258362913259556) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268893331) (lf 819738698689445912) (lf 10268893331) (lf 10268893331)) (node (lf 34638441930791) (lf 1004417075240370184) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728707) (lf 1062953972912341004) (lf 1728707) (lf 1728707)) (node (lf 2056315) (lf 9003074048749571244070) (lf 2056315) (lf 2056315))) (node (node (lf 105014031999119) (lf 86869740879902) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150620029098) (lf 1071972721200316458) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827019) (lf 936836693356052500) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 9003083061446384140336) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40133852274697) (lf 3424599) (lf 40133852274697) (lf 40133852274697)) (node (lf 24741897609229) (lf 100063880151094) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 6936768480020026228744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196226605860028488) (lf 96767761514544) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 26939175837705) (lf 13087244408) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879686289) (lf 8855355999663247949896) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929432590) (lf 1098968476816801804) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 7010609514903689986084) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715631349911) (lf 83570937298968) (lf 101715631349911) (lf 101715631349911)) (node (lf 100617327796375) (lf 129757338238988) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 792721504877281294) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 115457101795695841518534718) (lf 828755796904312874) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1400995) (lf 94566053576748) (lf 1400995) (lf 1400995)) (node (lf 11658630518499585720364) (lf 116010825613368) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 8389369933) (lf 9002758786880050085908) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 9003074055346641010738) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 882808888037507132) (lf 1138821)) (node (lf 127005875298439) (lf 109955995140142) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576148511) (lf 1099008065611399276) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990885) (lf 7674674278363839266836) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3342697) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884139) (lf 102262903406650) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912455614601) (lf 1098953083654569992) (lf 114912455614601) (lf 114912455614601)) (node (lf 110016824881924623630434348) (lf 1071960076145508412) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3422724115) (lf 837748699823554576) (lf 3422724115) (lf 3422724115)) (node (lf 837769598262853778) (lf 113258019946574) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750395977) (lf 1098971775351734284) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528306159669) (lf 765703203097755686) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10671579283) (lf 1144001175226794014) (lf 10671579283) (lf 10671579283)) (node (lf 11511308769138242404404) (lf 950352990869733412) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9076798002143725928598) (lf 9002776797980024717326) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389599297) (lf 7674647272159237783600) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1409392645) (lf 3195197) (lf 1409392645) (lf 1409392645)) (node (lf 101166882275464) (lf 139646433460270) (lf 101166882275464) (lf 101166882275464)) (node (lf 35738356260913) (lf 6051198663690790535176) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693605) (lf 855774099891798052) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797121270329483268) (lf 3187075) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189316623) (lf 1080973869248479296) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772278987) (lf 801722100888010764) (lf 15772278987) (lf 15772278987)) (node (lf 69826438094895) (lf 6567806592340562624548) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268876947) (lf 954842292282884112) (lf 10268876947) (lf 10268876947)) (node (lf 33538930286613) (lf 139646433460320) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912724066449) (lf 855785088431357964) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986896951) (lf 7010609516003201613862) (lf 7986896951) (lf 7986896951))) (node (node (lf 120958896783508) (lf 86869740617758) (lf 120958896783508) (lf 120958896783508)) (node (lf 103916399648939) (lf 950367284655325222) (lf 103916399648939) (lf 103916399648939)) (node (lf 761883) (lf 846754802251038734) (lf 761883) (lf 761883)) (node (lf 3326211) (lf 8781496952580097933360) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 2617368583) (lf 2617368583)) (node (lf 129205167022219) (lf 116556286296116) (lf 129205167022219) (lf 129205167022219)) (node (lf 97926681079912863791333380) (lf 6936714436824497684488) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 846770199171924010) (lf 7449927719) (lf 7449927719))) (node (node (lf 7600770206283894702214) (lf 13087014976) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416622125) (lf 1144030862041055296) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629957) (lf 129753110380556) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211053) (lf 6789203550022498926628) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671546515) (lf 1080947480969248792) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 122606552645644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 1098986069003108364) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816747) (lf 6936768498711723900970) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843072142) (lf 94562295332908) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224227823600260169882) (lf 1004406082808283184) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 6125057704176870785044) (lf 2056403) (lf 2056403)) (node (lf 3522833) (lf 8707691962986127622194) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740205143287027277830) (lf 3375457) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 59926403964941) (lf 900819989354315830) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893181639) (lf 9002812823478508863496) (lf 13893181639) (lf 13893181639)) (node (lf 7449960491) (lf 828760198708920370) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605750796) (lf 684626316250775568) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 131953275011216) (lf 1080973869248675912) (lf 131953275011216) (lf 131953275011216)) (node (lf 131405666967695) (lf 828753594659684364) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191877809) (lf 8707709969688055742500) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715094446217) (lf 7822338305145354944536) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925142) (lf 1098994317085540366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 581655) (lf 855771899660582926) (lf 581655) (lf 581655)) (node (lf 1148555360443678942) (lf 7231970447087142141994) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10773348927599370608674) (lf 7822320301741961707564) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11658900734477227950124) (lf 950367286131720252) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 794719) (lf 8707628896098669903892) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 8707709980683172020280) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3227955) (lf 8781587031169715273788) (lf 1204359)) (node (lf 11208532105) (lf 131948912050222) (lf 11208532105) (lf 11208532105)) (node (lf 34638307647519) (lf 828737101985054728) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990891) (lf 7674692292762348781588) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 918836586887086138) (lf 130304812884133) (lf 130304812884133)) (node (lf 972891882211819716) (lf 747675606019325964) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 132507057873069) (lf 1062957274937262148) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013723795) (lf 927820693310537744) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 116556554829908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843418129) (lf 882802288551657484) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727329169461) (lf 6789194543922755797030) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12550627467) (lf 6863008537417445982238) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399027) (lf 1004400584444756004) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385241) (lf 7674638246268285353998) (lf 5973385241) (lf 5973385241)) (node (lf 8121098337) (lf 9002812845468741419056) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 25841543503883) (lf 112155286831156) (lf 25841543503883) (lf 25841543503883)) (node (lf 35738222010417) (lf 738678308946083848) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 1062939682751217700) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603766799) (lf 3359103) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060943) (lf 954875276826345536) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 1098959680723648524) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 7674611236765148987428) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235077) (lf 79172891050000) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864341) (lf 116009886015530) (lf 64325255864341) (lf 64325255864341)) (node (lf 941365585509941392) (lf 1098979471933243404) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114783975) (lf 8707709970787567370278) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777399830) (lf 918821193455861790) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001394393259) (lf 950357389318963242) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007691) (lf 1098956382189453326) (lf 1007691) (lf 1007691)) (node (lf 3227913) (lf 882802290967740464) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3440975) (lf 10134610055) (lf 10134610055)) (node (lf 8633913990596238000266) (lf 131949717749812) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 125907840344261) (lf 7674593206973476683784) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 1062942981286101034) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394254614662) (lf 10939760704) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416605713) (lf 139646433230912) (lf 35737416605713) (lf 35737416605713)) (node (lf 1062970472298815690) (lf 792723697592205324) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7584210993) (lf 8707664933691781955620) (lf 7584210993) (lf 7584210993))) (node (node (lf 12282159239) (lf 7527091320773662916632) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957911) (lf 122607358050316) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 1099008059235991564) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144052310303654074) (lf 9002803834970951778346) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10805780625) (lf 94562295382060) (lf 10805780625) (lf 10805780625)) (node (lf 68723839311931) (lf 950362887414054962) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056347) (lf 6789140490831622602772) (lf 2056347) (lf 2056347)) (node (lf 3277077) (lf 9002866889763781591090) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110510650499207) (lf 3514795) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538393350157) (lf 954863184614424630) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893165191) (lf 9002839845076273135624) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 1098976176351641650) (lf 15906726059) (lf 15906726059))) (node (node (lf 97317584773263) (lf 711647914015047696) (lf 97317584773263) (lf 97317584773263)) (node (lf 63225610018867) (lf 109959485259848) (lf 63225610018867) (lf 63225610018867)) (node (lf 8781650092566125297862) (lf 1062940778772611084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1085498367919390896) (lf 855774096133701668) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 119309428072601) (lf 954846691940007960) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515577) (lf 950360686377500692) (lf 1515577) (lf 1515577)) (node (lf 1827033) (lf 1098966279539032078) (lf 1827033) (lf 1827033)) (node (lf 9408965512754617893054) (lf 8781496949281563050026) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11611185285) (lf 9371864818334892130348) (lf 11611185285) (lf 11611185285)) (node (lf 1564735) (lf 1062972120223285308) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 7231916391796985692180) (lf 1827023) (lf 1827023)) (node (lf 3326245) (lf 882806689014251576) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 9002947957855609290808) (lf 90117)) (node (lf 10846928735012479320070) (lf 112155286732846) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 35738356211759) (lf 1098994320709419076) (lf 35738356211759) (lf 35738356211759)) (node (lf 876645) (lf 6936777493816350752788) (lf 876645) (lf 876645))) (node (node (lf 9731907717) (lf 3309923) (lf 9731907717) (lf 9731907717)) (node (lf 59926403915789) (lf 100063880609846) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 8781496930589865377800) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 101165808025656) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844690577) (lf 79173159075856) (lf 114910844690577) (lf 114910844690577)) (node (lf 92487031319406406334308386) (lf 954875279510765644) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1712209) (lf 828755793682972684) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 1062939679261524004) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969822190145161576584) (lf 774706001621647390) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524816023607) (lf 122606553661476) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023635) (lf 8707601871202370748430) (lf 2023635) (lf 2023635)) (node (lf 8523817057) (lf 936842187961401386) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1597579) (lf 3424567) (lf 9003074060844199149628) (lf 1597579)) (node (lf 11879620745) (lf 113258019799086) (lf 11879620745) (lf 11879620745)) (node (lf 140200551866527) (lf 720654014831771656) (lf 140200551866527) (lf 140200551866527)) (node (lf 8929278100447367282850) (lf 9003074038853966594068) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42332338626571) (lf 3482023) (lf 42332338626571) (lf 42332338626571)) (node (lf 1062952877763674276) (lf 1144016568389992506) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 972891882211803272) (lf 936826793187459084) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1080994218402152652) (lf 1099008062188847212) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 46730922074131) (lf 79173159223312) (lf 46730922074131) (lf 46730922074131)) (node (lf 33538661834789) (lf 1144030862041350228) (lf 33538661834789) (lf 33538661834789)) (node (lf 101553901350691461298454544) (lf 828760191729549324) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16443654356) (lf 7674647266661679644710) (lf 16443654356) (lf 16443654356))) (node (node (lf 14832378005) (lf 9371783745845017919518) (lf 14832378005) (lf 14832378005)) (node (lf 94905178124558541550665770) (lf 1004407181514620964) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973286937) (lf 7231952417295469838350) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 8707691961886615994416) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267570048622626) (lf 8322023476) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 565315) (lf 846764700003172360) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 846768000148668454) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723245044522893318) (lf 112163272884270) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61027123585067) (lf 113256140750912) (lf 61027123585067) (lf 61027123585067)) (node (lf 59929625468997) (lf 97867272699916) (lf 59929625468997) (lf 59929625468997)) (node (lf 140203773485263) (lf 6789194542823244169252) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1677910023) (lf 711652310450946072) (lf 1677910023) (lf 1677910023)) (node (lf 1499191) (lf 950360685572194312) (lf 1499191) (lf 1499191)) (node (lf 942163) (lf 1062952873400696844) (lf 942163) (lf 942163)) (node (lf 8121131065) (lf 936839988938145830) (lf 8121131065) (lf 8121131065))) (node (node (lf 105014166282391) (lf 954849990474891294) (lf 105014166282391) (lf 105014166282391)) (node (lf 102816351084699) (lf 950373881993625642) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810635) (lf 801728704534691860) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 1071953475720249392) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055131661) (lf 100062001102902) (lf 26941055131661) (lf 26941055131661)) (node (lf 7822338331541218279556) (lf 7674611221371986198536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960349040712) (lf 855780696961564720) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 26939175854089) (lf 10939760736) (lf 26939175854089) (lf 26939175854089)) (node (lf 91882494649641645491191824) (lf 139646433427520) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 100949364644900102929465414) (lf 936838887815544844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194609) (lf 8707691955289546227748) (lf 7584194609) (lf 7584194609))) (node (node (lf 10330573028832560988168) (lf 918817891968090136) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107859607) (lf 116011630624780) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 738678309348737038) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329366077) (lf 9002812842170206535722) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 417827) (lf 7527091331768779194412) (lf 417827) (lf 417827)) (node (lf 68723839311925) (lf 1099000916571226162) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389402717) (lf 9002749779680795328532) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 9002947954557074407474) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 9003074058645175894072) (lf 155659)) (node (lf 88859811120685952352403462) (lf 100063880069166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956079) (lf 129757338239080) (lf 69823350956079) (lf 69823350956079)) (node (lf 106994141370981130044981282) (lf 9002812830075578630164) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490135177) (lf 3228009) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577771) (lf 954865381221597242) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135164195684672269221896) (lf 8707800026287440527368) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129722466349) (lf 936852087324147772) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252850312) (lf 1080943082922737680) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133603213631667) (lf 1080976069077368908) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412361) (lf 936842186350477324) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 6567806593440074252326) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269907) (lf 86865713938462) (lf 1269907) (lf 1269907)) (node (lf 66524279119897) (lf 122607358967856) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023623) (lf 9002758783581515202574) (lf 2023623) (lf 2023623)) (node (lf 8523620417) (lf 1098971775352242218) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1409359877) (lf 3277113) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275492) (lf 139646433230894) (lf 101166882275492) (lf 101166882275492)) (node (lf 139650796044446) (lf 7674485120582419595272) (lf 139650796044446) (lf 139650796044446)) (node (lf 7047258181) (lf 801730904363253796) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017446539126980612) (lf 3277173) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189349391) (lf 927851479636181056) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893214411) (lf 738671705165299724) (lf 13893214411) (lf 13893214411)) (node (lf 1067481769849749676) (lf 7674593222366639472676) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801122309) (lf 918813495263854608) (lf 46732801122309) (lf 46732801122309)) (node (lf 64324987412517) (lf 1144046255204073568) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178595529) (lf 1071954575231434764) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023543) (lf 828753597881057318) (lf 2023543) (lf 2023543))) (node (node (lf 120957017735316) (lf 86867861569566) (lf 120957017735316) (lf 120957017735316)) (node (lf 105016045559979) (lf 1099000915631702052) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564270233) (lf 9002839848374808018958) (lf 14564270233) (lf 14564270233)) (node (lf 3285391) (lf 7674692308155511570480) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 102815948431499) (lf 112158508154932) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663171) (lf 1062937482117349384) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 792727003643379754) (lf 7986815079) (lf 7986815079))) (node (node (lf 113809185431687) (lf 102265521143866) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026049777679) (lf 1080980466318344256) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 107762877497356) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983758) (lf 792723701350400036) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671562903) (lf 83567179104280) (lf 10671562903) (lf 10671562903)) (node (lf 34638307680295) (lf 1098994316682887176) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 936856480001851404) (lf 1990867) (lf 1990867)) (node (lf 8389615675) (lf 9003083055948826001446) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191075032088930599054) (lf 86869741076510) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224227824150620029082) (lf 1098994318964588586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056415) (lf 87970863185940) (lf 2056415) (lf 2056415)) (node (lf 3375377) (lf 6936804531906789441586) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9739988966106397196292) (lf 3473751) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926403964965) (lf 1144014369366474806) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 7674638242969750470664) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 1062946279820984368) (lf 1925227) (lf 1925227))) (node (node (lf 44531361882121) (lf 684626312492679184) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174686381) (lf 918844283200045128) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644899552838074382) (lf 765703198936973324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7583965233) (lf 7231970443788607258660) (lf 7583965233) (lf 7583965233))) (node (node (lf 88520954912905) (lf 83571205734424) (lf 88520954912905) (lf 88520954912905)) (node (lf 135801968418983) (lf 134154579509260) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 801728704132038670) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204578889919) (lf 8707691958588081111082) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1466531) (lf 94566322012204) (lf 1466531) (lf 1466531)) (node (lf 95509714830349899919687724) (lf 1062965522885083192) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 14832804045) (lf 6494019607249497178132) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 7231970454783723536440) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 8781532987974186729532) (lf 1204357)) (node (lf 1035927981061849222) (lf 112155286831150) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 34638576082975) (lf 87970057125896) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876131) (lf 8707691946493453205524) (lf 1876131) (lf 1876131))) (node (node (lf 2885787659) (lf 3178861) (lf 2885787659) (lf 2885787659)) (node (lf 103915728511141) (lf 1144016568389730362) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013061) (lf 666610811518697484) (lf 119311039013061) (lf 119311039013061)) (node (lf 110016824868412175078228012) (lf 1098981673909780540) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 82814444134824463330082835) (lf 837748703850086416) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1089973376620322978) (lf 113258020143182) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 44535388905489) (lf 801737494051029004) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727597867093) (lf 8707628905994274553894) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671579275) (lf 954849988058710046) (lf 10671579275) (lf 10671579275)) (node (lf 12416639129) (lf 950356289404665892) (lf 12416639129) (lf 12416639129)) (node (lf 6510288981) (lf 6567833601843698991118) (lf 6510288981) (lf 6510288981)) (node (lf 8389533793) (lf 801737497674924080) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 2483134469) (lf 3244349) (lf 2483134469) (lf 2483134469)) (node (lf 101166882259080) (lf 100059853537332) (lf 101166882259080) (lf 101166882259080)) (node (lf 4362592317) (lf 6567707497755597504520) (lf 4362592317) (lf 4362592317)) (node (lf 7852564549) (lf 882795697656070180) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 109959216431168) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893197963) (lf 828743699054886924) (lf 13893197963) (lf 13893197963)) (node (lf 110621361578709332567834702) (lf 6789167521225479897124) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14295408787) (lf 954842293893496848) (lf 14295408787) (lf 14295408787)) (node (lf 64325524332597) (lf 131949717815408) (lf 64325524332597) (lf 64325524332597)) (node (lf 132505178579089) (lf 882806686598234124) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800631) (lf 7231970444888118886438) (lf 8523800631) (lf 8523800631))) (node (node (lf 120958896832660) (lf 1144001175226941470) (lf 120958896832660) (lf 120958896832660)) (node (lf 103916399648923) (lf 1062965521677123622) (lf 103916399648923) (lf 103916399648923)) (node (lf 778267) (lf 8707709957593427836942) (lf 778267) (lf 778267)) (node (lf 3350935) (lf 9002857881465015205936) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 837764100167843978) (lf 8053850164) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 97926681115941660810297348) (lf 7010501413119470108680) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 882798996190953514) (lf 16040911047) (lf 16040911047))) (node (node (lf 927820697673220230) (lf 10939727936) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 26941189365777) (lf 131948912312384) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898132676) (lf 130852622024716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856946225) (lf 6936777502612443775012) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159251) (lf 83570937200664) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 116009617113100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 1062963868517138444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114816699) (lf 7231916403891613597738) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140077751713934) (lf 918828887084220460) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 1098994319367241776) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 6272631656766815633428) (lf 1728667) (lf 1728667)) (node (lf 3358995) (lf 9002839868166017318962) (lf 3358995) (lf 3358995)))) (node (node (node (lf 9740205143287027277828) (lf 3408225) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 33538393350181) (lf 918834387595395126) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503794375) (lf 6936804508817045258248) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 855781796473192498) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750792) (lf 684626316519211024) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466419) (lf 109959216627784) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 846767993437601804) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057660081) (lf 8781496945983028166692) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119309428007061) (lf 918817894920978456) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 950350790772703252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974871) (lf 882793497424855054) (lf 974871) (lf 974871)) (node (lf 1148555360443547838) (lf 7674692304856976687146) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10773348923200854310916) (lf 7600977387255553949740) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11658900736126696718380) (lf 950373883201585212) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 778319) (lf 9002776801278559600660) (lf 778319) (lf 778319)) (node (lf 3227941) (lf 8781496956978144444472) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3277107) (lf 9002947960054632546364) (lf 1335431)) (node (lf 12416589991) (lf 8053588014) (lf 12416589991) (lf 12416589991)) (node (lf 69823216607263) (lf 846751500762972168) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925315) (lf 9002857866071852417044) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 846773498580123812) (lf 927843786141843514) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7969930299079227113608) (lf 792711602964119564) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057823949) (lf 1098986071956291652) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013756563) (lf 954842291477413904) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286643) (lf 1144030862041153620) (lf 33538930286643) (lf 33538930286643)) (node (lf 62128917192777) (lf 936845484885409804) (lf 62128917192777) (lf 62128917192777)) (node (lf 64328208916533) (lf 6936768496512700645414) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10805797013) (lf 819741997895434270) (lf 10805797013) (lf 10805797013)) (node (lf 34638710399019) (lf 950360687451242532) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288969) (lf 9002803819577788989454) (lf 6510288969) (lf 6510288969)) (node (lf 8121098305) (lf 6936804530807277813808) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 58827026571307) (lf 116553870213172) (lf 58827026571307) (lf 58827026571307)) (node (lf 4362575929) (lf 765699906710355976) (lf 4362575929) (lf 4362575929)) (node (lf 15906676933) (lf 1071946882005975076) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789811215) (lf 3383707) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637770743847) (lf 112156629106752) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551710789) (lf 90170691190796) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192090831) (lf 8707628904894762926116) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295408773) (lf 79173159485456) (lf 14295408773) (lf 14295408773)) (node (lf 33538661720085) (lf 950340894362599432) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080978823360086160) (lf 855787287454646284) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17114783927) (lf 8781496947082539794470) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613777399822) (lf 918821193724297246) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911276715) (lf 950360687853895722) (lf 105015911276715) (lf 105015911276715)) (node (lf 614427) (lf 9003083042754686468110) (lf 614427) (lf 614427)) (node (lf 3293449) (lf 8707746005082144538672) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578863022218) (lf 8322482228) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 117111478853765) (lf 9002758780282980319240) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720617126) (lf 1098971778305130538) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187857) (lf 8322048064) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 131949449314368) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062970472097464516) (lf 801730896981164044) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194665) (lf 8781451909986754379812) (lf 7584194665) (lf 7584194665))) (node (node (lf 1253401) (lf 819738701508034584) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 116010422517772) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307415701) (lf 720657313769357326) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566573) (lf 6789203553321033809962) (lf 8389566573) (lf 8389566573))) (node (node (lf 88521290481808) (lf 918828887084269612) (lf 88521290481808) (lf 88521290481808)) (node (lf 33539064504365) (lf 950367285460631602) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956932425629850) (lf 6936714443421567451156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293461) (lf 882803390479368242) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10268778631) (lf 3539297) (lf 10268778631) (lf 10268778631)) (node (lf 59927477755949) (lf 1080963973644025910) (lf 59927477755949) (lf 59927477755949)) (node (lf 15503777927) (lf 7231970428395444469768) (lf 15503777927) (lf 15503777927)) (node (lf 16846282987) (lf 846777895753318456) (lf 16846282987) (lf 16846282987))) (node (node (lf 114909770817679) (lf 711647914283483152) (lf 114909770817679) (lf 114909770817679)) (node (lf 63225878454323) (lf 1144024264971583560) (lf 63225878454323) (lf 63225878454323)) (node (lf 8191291231262545068174) (lf 1071947978161569804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1085498367919390896) (lf 8707718976887310499876) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6789122479188201341064) (lf 83570937561112) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953558581) (lf 950367283447365652) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777863) (lf 6272631653468280750094) (lf 1777863) (lf 1777863)) (node (lf 8523849849) (lf 8707718980185845383210) (lf 8523849849) (lf 8523849849))) (node (node (lf 15369347237) (lf 94566053838892) (lf 15369347237) (lf 15369347237)) (node (lf 35738356244535) (lf 1098994320172548156) (lf 35738356244535) (lf 35738356244535)) (node (lf 2089183) (lf 7674638249566820237332) (lf 2089183) (lf 2089183)) (node (lf 3162407) (lf 8707746009480191049784) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 1062950674377801784) (lf 90119)) (node (lf 10847144912193109418018) (lf 131948911951918) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 35738356211743) (lf 116012436226128) (lf 35738356211743) (lf 35738356211743)) (node (lf 876647) (lf 7010564470111323176980) (lf 876647) (lf 876647))) (node (node (lf 10268844169) (lf 3342691) (lf 10268844169) (lf 10268844169)) (node (lf 59927477723149) (lf 900822184887844922) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120437257) (lf 7674701293364533772296) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 1062950677867495480) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 792721505079378056) (lf 819734300642934800) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 92487031301390908245950482) (lf 1080976068271931468) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523156041) (lf 846770192460890124) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577896691) (lf 9003074047650059616292) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822190145161560200) (lf 7527046288075924013086) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279136281) (lf 116009886548010) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728663) (lf 9002749776382260445198) (lf 1728663) (lf 1728663)) (node (lf 8523817025) (lf 8707800044979138199594) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 9003074065242245660740) (lf 7158066364012550996100)) (node (lf 12416491657) (lf 131948912312366) (lf 12416491657) (lf 12416491657)) (node (lf 140200551833759) (lf 6051171642093026263048) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 747687708834709540) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3178869) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877965025444) (lf 102262903865402) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1663051) (lf 1071934784021839884) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152620) (lf 6272640672762163413028) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 46732801122323) (lf 7527172381168909221904) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538661834773) (lf 1144030862041382996) (lf 33538661834773) (lf 33538661834773)) (node (lf 101553901350691461164236816) (lf 855781789896425484) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 134706416615636) (lf 801732000116785190) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14832607393) (lf 900806791725056030) (lf 14832607393) (lf 14832607393)) (node (lf 94905178124558541550665754) (lf 1062972118612672548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901657) (lf 7674674275065304383502) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 9002839867066505691184) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 109959216431156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 581699) (lf 882793497022201864) (lf 581699) (lf 581699)) (node (lf 1099008066820014244) (lf 882796797167697958) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 87420906365067) (lf 100066497314868) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049810447) (lf 113257751363648) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551661581) (lf 101165807632396) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452495) (lf 6936768495413189017636) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691192343) (lf 711652312329994264) (lf 3691192343) (lf 3691192343)) (node (lf 34638441930803) (lf 950362884595482632) (lf 34638441930803) (lf 34638441930803)) (node (lf 679955) (lf 1071960072789655564) (lf 679955) (lf 679955)) (node (lf 66528306077753) (lf 1071947978162110502) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 105014166282383) (lf 954849990743326750) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001260109995) (lf 116009886089258) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056413) (lf 828750302298963988) (lf 2056413) (lf 2056413)) (node (lf 3293453) (lf 1098975073887125552) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 59926672416811) (lf 1080963973643763766) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412634141899923931268) (lf 8707628889501600137224) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757368004680) (lf 882802294725836848) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 44531361898505) (lf 13087244384) (lf 44531361898505) (lf 44531361898505)) (node (lf 11216124835161333678096) (lf 139646433460288) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 100948774286038799349235726) (lf 90166933094412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584161873) (lf 8781478931584518651940) (lf 7584161873) (lf 7584161873))) (node (node (lf 101715094462613) (lf 927825091357048856) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642841255) (lf 116012436029452) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 747685508603494414) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 114852565098911132447113276) (lf 6936804527508742930474) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351843) (lf 918828887084367916) (lf 1351843) (lf 1351843)) (node (lf 68723839311917) (lf 950362887816708152) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241820749) (lf 6567788569145960087572) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 1071954575231877170) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 8707718990081450033212) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 102258876825646) (lf 15503646887) (lf 15503646887)) (node (lf 69823350956063) (lf 134154579509352) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 6936804515414115024916) (lf 1892581) (lf 1892581))) (node (node (lf 7379382255801213173892) (lf 3260777) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460059301) (lf 102261024358458) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455614661) (lf 8781587002582412951560) (lf 114912455614661) (lf 114912455614661)) (node (lf 110016824881924623630630956) (lf 103364831281212) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 936845490254913672) (lf 79172890689552) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 133602945163411) (lf 112158508515404) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523123217) (lf 93465468026892) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224480056519836713138) (lf 6789167522324991524902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 86867861422110) (lf 1269899) (lf 1269899)) (node (lf 66524816023577) (lf 116010423418930) (lf 66524816023577) (lf 66524816023577)) (node (lf 1630359) (lf 6789167509130851991566) (lf 1630359) (lf 1630359)) (node (lf 8389599345) (lf 9003074050948594499626) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 96768164659336) (lf 131949717749806) (lf 96768164659336) (lf 96768164659336)) (node (lf 139650796011678) (lf 9002650693891923230728) (lf 139650796011678) (lf 139650796011678)) (node (lf 7047258149) (lf 828752502127525924) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797121270329483274) (lf 3252619) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 61026184060971) (lf 954873077803057216) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772262603) (lf 765693303332175884) (lf 15772262603) (lf 15772262603)) (node (lf 1080994217999302828) (lf 9002758795676143108132) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10182836929063844724740) (lf 918813497142902800) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64324987412501) (lf 8322482272) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178595473) (lf 1098976173398310924) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121147507) (lf 8707691956389057855526) (lf 8121147507) (lf 8121147507))) (node (node (lf 990895282853200020) (lf 1080950779504230430) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105016045559963) (lf 950352991003951142) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311240331416) (lf 7231970431693979353102) (lf 119311240331416) (lf 119311240331416)) (node (lf 3293443) (lf 846773493948710960) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1006706695) (lf 1006706695)) (node (lf 129205167038635) (lf 116554675683380) (lf 129205167038635) (lf 129205167038635)) (node (lf 1613893) (lf 1098966279136378888) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 801734202898137130) (lf 7047274567) (lf 7047274567))) (node (node (lf 113810124972175) (lf 113254932676643) (lf 113810124972175) (lf 113810124972175)) (node (lf 61027123585039) (lf 116556286296128) (lf 61027123585039) (lf 61027123585039)) (node (lf 121510062301381) (lf 114359947362316) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974385) (lf 8707655926492527198244) (lf 1974385) (lf 1974385))) (node (node (lf 10268893319) (lf 900803493190074392) (lf 10268893319) (lf 10268893319)) (node (lf 93694038668630720082395158) (lf 116008409006092) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728659) (lf 107759119400972) (lf 1728659) (lf 1728659)) (node (lf 8523833403) (lf 6567833617236861780010) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104918) (lf 94561490026540) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227824150619963546) (lf 950360688256548912) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826971) (lf 1062937482922655764) (lf 1826971) (lf 1826971)) (node (lf 3440913) (lf 7674674294856513683506) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9740205138888510980100) (lf 3391835) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538124898317) (lf 7527172402059630149686) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302198343) (lf 8707655911099364409352) (lf 5302198343) (lf 5302198343)) (node (lf 7449976939) (lf 1071953479075741744) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398541) (lf 684626314640162832) (lf 44533509398541) (lf 44533509398541)) (node (lf 132503030833297) (lf 918844283468480584) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858300559) (lf 792724797103849484) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107217) (lf 7674692301558441803812) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715631349909) (lf 1143997876692058136) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642742935) (lf 950352989393338382) (lf 105015642742935) (lf 105015642742935)) (node (lf 729159) (lf 828750301896310798) (lf 729159) (lf 729159)) (node (lf 140204578824383) (lf 9002839863767970807850) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1351717) (lf 1144008871808335916) (lf 1351717) (lf 1351717)) (node (lf 11658900736126696767540) (lf 1098994319904112696) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1810645) (lf 6567806583544469602324) (lf 1810645) (lf 1810645)) (node (lf 3522847) (lf 7674692312553558081592) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 936852083566051388) (lf 1597573)) (node (lf 11879637157) (lf 113254932676654) (lf 11879637157) (lf 11879637157)) (node (lf 69823216705583) (lf 765686706262343688) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925351) (lf 9002839851673342902292) (lf 1925351) (lf 1925351))) (node (node (lf 2885804043) (lf 3195245) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577765) (lf 900822188377571386) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 87970459795468) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016824881924623227781164) (lf 1098982773421408318) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10134659219) (lf 900799095143661584) (lf 10134659219) (lf 10134659219)) (node (lf 1089971177395601554) (lf 1144027563506466894) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192781) (lf 828759092217905164) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727597867061) (lf 9002776811174164250662) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12550660251) (lf 86869472083998) (lf 12550660251) (lf 12550660251)) (node (lf 12416630936) (lf 1004399484933111844) (lf 12416630936) (lf 12416630936)) (node (lf 5973385289) (lf 6789194530728616263694) (lf 5973385289) (lf 5973385289)) (node (lf 8389533761) (lf 8707664940288851722288) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 4630618117) (lf 3211583) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 918834384642424884) (lf 1400875) (lf 1400875)) (node (lf 35738356228145) (lf 7674512142180183867400) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564517) (lf 936838893184614436) (lf 7852564517) (lf 7852564517))) (node (node (lf 25839664226315) (lf 3391869) (lf 25839664226315) (lf 25839664226315)) (node (lf 34637904994319) (lf 109959484866624) (lf 34637904994319) (lf 34637904994319)) (node (lf 15772246155) (lf 855765297221763084) (lf 15772246155) (lf 15772246155)) (node (lf 110621361578709332567834670) (lf 6936741473815424745508) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10268876933) (lf 954842294161932304) (lf 10268876933) (lf 10268876933)) (node (lf 31339638464533) (lf 1144046255204139120) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178546321) (lf 101162049536012) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114783987) (lf 7674692302657953431590) (lf 17114783987) (lf 17114783987))) (node (node (lf 1302559) (lf 8855337962174994251806) (lf 1302559) (lf 1302559)) (node (lf 138001394393267) (lf 1098994318696153126) (lf 138001394393267) (lf 138001394393267)) (node (lf 680011) (lf 8781496933888400261134) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 8707718983484380266544) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578930204834) (lf 8322285620) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 97926681115943859833552900) (lf 7674584199774221926408) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 936842191719497770) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394321764490) (lf 13087211584) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 62125695688749) (lf 8053850176) (lf 62125695688749) (lf 62125695688749)) (node (lf 990906280989769924) (lf 134151156957196) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7584211049) (lf 7010564478907416199204) (lf 7584211049) (lf 7584211049))) (node (node (lf 10671546503) (lf 819738699360550936) (lf 10671546503) (lf 10671546503)) (node (lf 105015777091763) (lf 116009885581324) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762089264516544363790356) (lf 129749620686860) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315707) (lf 792726999885283370) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805829785) (lf 94566321864748) (lf 10805829785) (lf 10805829785)) (node (lf 35738222026805) (lf 950360688390766642) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056395) (lf 6493992585651732906004) (lf 2056395) (lf 2056395)) (node (lf 3178773) (lf 7674692309255023198258) (lf 3178773) (lf 3178773)))) (node (node (node (lf 84122371432583) (lf 3440993) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055082509) (lf 918834387863830582) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512007) (lf 7674674271766769500168) (lf 13490512007) (lf 13490512007)) (node (lf 16846266603) (lf 936846589766008882) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417992841) (lf 711647910256951312) (lf 88520417992841) (lf 88520417992841)) (node (lf 32439284441139) (lf 109959485063240) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717199) (lf 882796790993436684) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507124990160) (lf 9002857874867945439268) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 101715631349897) (lf 927825092565123096) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651826838) (lf 950352989795991572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038938879508502) (lf 936836692953399310) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1148555359906676926) (lf 846770195413827626) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10773348927598900822020) (lf 8855355984270085161004) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685107373) (lf 116011094048828) (lf 12685107373) (lf 12685107373)) (node (lf 1040479) (lf 6567833605142233874452) (lf 1040479) (lf 1040479)) (node (lf 3260709) (lf 9002857885863061717048) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597575) (lf 3326259) (lf 1062952873401057340) (lf 1597575)) (node (lf 11879637129) (lf 8322023470) (lf 11879637129) (lf 11879637129)) (node (lf 96114251527134608856891438) (lf 936823494652559368) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1925283) (lf 9002866873271107174420) (lf 1925283) (lf 1925283))) (node (node (lf 11476885643) (lf 3162479) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 954865383906115642) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936859236700815496) (lf 801718802353078284) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057823917) (lf 1098992669026058320) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7748434236364146507923) (lf 79171280175120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 1080980466855444564) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750363153) (lf 96764002959372) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434676557187076642734132) (lf 792724800862027814) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12684894363) (lf 819742001921966110) (lf 12684894363) (lf 12684894363)) (node (lf 33539064487979) (lf 1004403882979688484) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967257) (lf 6789203537927871021070) (lf 8120967257) (lf 8120967257)) (node (lf 8120967233) (lf 7010591507102250238000) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 32438747488267) (lf 6442975284) (lf 32438747488267) (lf 32438747488267)) (node (lf 4362575921) (lf 792721504474628104) (lf 4362575921) (lf 4362575921)) (node (lf 15906676901) (lf 1098968479770247204) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863553039) (lf 918828887084204067) (lf 43433863553039) (lf 43433863553039)) (node (lf 25841409253391) (lf 1080976068271767616) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 91270202834956) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735783) (lf 8781415881189735350308) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954846693886673028) (lf 1080943083460100112) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325524299813) (lf 950349690455752712) (lf 64325524299813) (lf 64325524299813)) (node (lf 1080978823225868432) (lf 882808885621522444) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16577781943) (lf 9002866883166711824422) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777367054) (lf 927828391100006430) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 138001528610995) (lf 950362886877184042) (lf 138001528610995) (lf 138001528610995)) (node (lf 1007643) (lf 738678309751390228) (lf 1007643) (lf 1007643)) (node (lf 3326217) (lf 9002893910262034235440) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 837769590544482358) (lf 1417261) (lf 1417261)) (node (lf 125908377247941) (lf 6494019600652427411464) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 801737501433020464) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9346855575561) (lf 13087244352) (lf 9346855575561) (lf 9346855575561)) (node (lf 11215908654132681342992) (lf 131949717749824) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1062970472298815684) (lf 828752495148040204) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129722695761) (lf 9002812838871671652388) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759285257) (lf 819738703118647320) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015777091751) (lf 116010825220108) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771093) (lf 6051198666989325418510) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566525) (lf 7674647268860702900266) (lf 8389566525) (lf 8389566525))) (node (node (lf 303139) (lf 1080958476085526572) (lf 303139) (lf 303139)) (node (lf 68723570860085) (lf 116010422960178) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 7010501419716539875348) (lf 1810525) (lf 1810525)) (node (lf 3375385) (lf 936846586007912498) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187370119) (lf 3162467) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416781) (lf 100063611977782) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486430125394151096454) (lf 7674692286165279014920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 855785095008075832) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559503) (lf 7527046280379342618640) (lf 114910844559503) (lf 114910844559503)) (node (lf 32439284424723) (lf 927853679867445324) (lf 32439284424723) (lf 32439284424723)) (node (lf 8781650092566125297806) (lf 1098969576328445964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507124760752) (lf 9002866882067200196644) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7969714099905612644488) (lf 83571205996568) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772813337) (lf 116008409694228) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023641) (lf 6567779558648170446862) (lf 2023641) (lf 2023641)) (node (lf 8523849825) (lf 882798992432857130) (lf 8523849825) (lf 8523849825))) (node (node (lf 15369281669) (lf 94566322274348) (lf 15369281669) (lf 15369281669)) (node (lf 35738356244527) (lf 122608298033214) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826975) (lf 8707655917696434176020) (lf 1826975) (lf 1826975)) (node (lf 3211559) (lf 9002893914660080746552) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 1071957873766760504) (lf 155655)) (node (lf 10847144907794593103878) (lf 837769590141796398) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 69823350956087) (lf 1062965524495695952) (lf 69823350956087) (lf 69823350956087)) (node (lf 942183) (lf 7674647256766074994708) (lf 942183) (lf 942183))) (node (node (lf 110511187435657) (lf 3178857) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292645) (lf 918836583665762362) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 7674728314962298044424) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1098979474886524984) (lf 1941613) (lf 1941613))) (node (node (lf 936845489248256136) (lf 79169132593168) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 92487031319406406267060242) (lf 112158239883340) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 53331750412365) (lf 855777391849848844) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846332147) (lf 9003083054849314373668) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959676955) (lf 819741997224280094) (lf 3959676955) (lf 3959676955)) (node (lf 35737953542169) (lf 122606956314666) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023647) (lf 6789149494732342476814) (lf 2023647) (lf 2023647)) (node (lf 8523751521) (lf 1062942977796407338) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1089541) (lf 3178809) (lf 1098992666073170000) (lf 1089541)) (node (lf 12416589961) (lf 8053850158) (lf 12416589961) (lf 12416589961)) (node (lf 105015844192414) (lf 6567680476157833232392) (lf 105015844192414) (lf 105015844192414)) (node (lf 7315726437) (lf 765702107344224292) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887652990688889487364) (lf 3195253) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189349415) (lf 1144016568390189114) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302231115) (lf 1098956382188716044) (lf 5302231115) (lf 5302231115)) (node (lf 8855504637150434525356) (lf 6567788577942053109796) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 29138736029701) (lf 900799096754339856) (lf 29138736029701) (lf 29138736029701)) (node (lf 64325524299827) (lf 131949449314400) (lf 64325524299827) (lf 64325524299827)) (node (lf 132505178595533) (lf 97863514603532) (lf 132505178595533) (lf 132505178595533)) (node (lf 134706416615636) (lf 8781451911086266007590) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14832607381) (lf 918821190502973470) (lf 14832607381) (lf 14832607381)) (node (lf 94905178124558541550600218) (lf 1071972720797663268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 828740403741523982) (lf 14564368585) (lf 14564368585)) (node (lf 3219847) (lf 7010609521500759752752) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532266470469812234) (lf 954875276826345524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1614019) (lf 936836692550746120) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1062940782262845478) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431691) (lf 112163272884276) (lf 113809185431691) (lf 113809185431691)) (node (lf 34637770711055) (lf 113258019799104) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 103364830920716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144046262788374758) (lf 7231916400593078714404) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3691241495) (lf 83569326538776) (lf 3691241495) (lf 3691241495)) (node (lf 31339772796967) (lf 950373879711924232) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 1098981670956531724) (lf 1745107) (lf 1745107)) (node (lf 8121032761) (lf 1098969576328986662) (lf 8121032761) (lf 8121032761))) (node (node (lf 105014032031887) (lf 86869472444446) (lf 105014032031887) (lf 105014032031887)) (node (lf 7010609527555859234970) (lf 1062965521945559082) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810587) (lf 882793497827508244) (lf 1810587) (lf 1810587)) (node (lf 3326221) (lf 9003074054247129382960) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271623) (lf 3359063) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538124898341) (lf 100063611715638) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670170696942895236) (lf 9002776794681489833992) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196226605860044872) (lf 936845490254381104) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 44533509398543) (lf 10939760760) (lf 44533509398543) (lf 44533509398543)) (node (lf 11216124835161333661712) (lf 918844281589432392) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 100949364644900102929465358) (lf 1062939679260966924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584161841) (lf 9002839860469435924516) (lf 7584161841) (lf 7584161841))) (node (node (lf 88520954929289) (lf 83569326686232) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841239) (lf 129756532932620) (lf 105015642841239) (lf 105015642841239)) (node (lf 8117540287063797563540) (lf 765699907113009166) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089087) (lf 7231952432688632627242) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 94564442964012) (lf 1368227) (lf 1368227)) (node (lf 68723570810925) (lf 950367285863284792) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369941) (lf 7674593213570546450452) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 1098976173398753330) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 8781505966376422457404) (lf 1106053)) (node (lf 15503515783) (lf 1144016568389681198) (lf 15503515783) (lf 15503515783)) (node (lf 34638576148527) (lf 1071986467847127148) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925349) (lf 7231952420594004721684) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 102262634971194) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 9002947931467330224136) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016382146554406048989228) (lf 1062952876890751036) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1204243) (lf 79173159125008) (lf 1204243) (lf 1204243)) (node (lf 133603213598867) (lf 113257751511118) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412305) (lf 1062942977795899404) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 6936741474914936373286) (lf 2007157) (lf 2007157))) (node (node (lf 1532059) (lf 86869740470302) (lf 1532059) (lf 1532059)) (node (lf 11511056563710617616408) (lf 134154579869812) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2023575) (lf 6936741461720796839950) (lf 2023575) (lf 2023575)) (node (lf 8389599329) (lf 6789203556619568693296) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 4630585349) (lf 3178813) (lf 4630585349) (lf 4630585349)) (node (lf 101166211170440) (lf 8322482222) (lf 101166211170440) (lf 101166211170440)) (node (lf 35738356260921) (lf 720657313366704136) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 846766900637040676) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797121270128132100) (lf 3449251) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637904994343) (lf 109957605818432) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980235) (lf 792714901499052044) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 6494019616045590200356) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645083369476) (lf 927820696397660176) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538930286629) (lf 139646433427552) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579145) (lf 846777889042399244) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147447) (lf 9002839861568947552294) (lf 8121147447) (lf 8121147447))) (node (node (lf 120958896832666) (lf 86869472182302) (lf 120958896832666) (lf 120958896832666)) (node (lf 138001528627387) (lf 950362886608748582) (lf 138001528627387) (lf 138001528627387)) (node (lf 761931) (lf 7674692289463813898254) (lf 761931) (lf 761931)) (node (lf 3318163) (lf 8707709976285125509168) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 129204227498123) (lf 1080980466318344244) (lf 129204227498123) (lf 129204227498123)) (node (lf 46734412161093) (lf 6567779555349635563528) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 828755800662409258) (lf 7047274535) (lf 7047274535))) (node (node (lf 711647915559436422) (lf 10939531328) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1450033) (lf 116556554731584) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 10738270220) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946281) (lf 9002803831672416895012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282175639) (lf 918817891967991832) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855654) (lf 116009482878988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 1062957271447273484) (lf 1744981) (lf 1744981)) (node (lf 17114816755) (lf 6789194546121779052586) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140627843104910) (lf 819749693805674540) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224218816401005428890) (lf 950362887279837232) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728715) (lf 1098966279941685268) (lf 1728715) (lf 1728715)) (node (lf 3457297) (lf 828760194950823986) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205143286557491204) (lf 3318163) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59927477723179) (lf 900819987475267638) (lf 59927477723179) (lf 59927477723179)) (node (lf 98531217785703672605851654) (lf 7674647250169005228040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742763) (lf 1098975076840013872) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398537) (lf 8855121781696298680336) (lf 44533509398537) (lf 44533509398537)) (node (lf 16174686353) (lf 927851480844189768) (lf 16174686353) (lf 16174686353)) (node (lf 114912858267791) (lf 801731996492808204) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107185) (lf 846766896878944292) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 119307817394325) (lf 7527172385566955733016) (lf 119307817394325) (lf 119307817394325)) (node (lf 135802505322663) (lf 1062965520066510862) (lf 135802505322663) (lf 135802505322663)) (node (lf 729111) (lf 846764700405825550) (lf 729111) (lf 729111)) (node (lf 140204310388927) (lf 7010609518202224869418) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10773132750418740527108) (lf 7527172396562072010796) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11658900736126696767532) (lf 1099000916973879352) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1810637) (lf 6789167512429386874900) (lf 1810637) (lf 1810637)) (node (lf 3178789) (lf 846777891995222072) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3195187) (lf 8707800054874742849596) (lf 1138823)) (node (lf 12416508069) (lf 6442975278) (lf 12416508069) (lf 12416508069)) (node (lf 69823216705567) (lf 792708304429219848) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990887) (lf 7231970434992514236436) (lf 1990887) (lf 1990887))) (node (node (lf 10403045515) (lf 3244397) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 7822338323837052616762) (lf 130304812916909) (lf 130304812916909)) (node (lf 119311039013001) (lf 738668406630367244) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057873101) (lf 107762877792324) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013707411) (lf 918813493921579024) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376418857106) (lf 116556286394452) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750395921) (lf 846773490995822604) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528305913909) (lf 6567833615037838524454) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12550627475) (lf 86869740519454) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 950357388916310052) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 6936768483318561112078) (lf 8120901717) (lf 8120901717)) (node (lf 8389402689) (lf 8781451916583824146480) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 32438747504683) (lf 100063611633716) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362592313) (lf 9002677715489687502856) (lf 4362592313) (lf 4362592313)) (node (lf 6778560549) (lf 90170691747876) (lf 6778560549) (lf 6778560549))) (node (node (lf 25839664226311) (lf 3416479) (lf 25839664226311) (lf 25839664226311)) (node (lf 61027123601455) (lf 927853678659469376) (lf 61027123601455) (lf 61027123601455)) (node (lf 8634004080183119200394) (lf 1062930883167813644) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110620845065368920025317422) (lf 7010528450110397169700) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295441557) (lf 1080943082923098128) (lf 14295441557) (lf 14295441557)) (node (lf 64325255864357) (lf 139646433460344) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080978823360118984) (lf 1062950674377408524) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16577880247) (lf 846767996390572070) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960965571011592206) (lf 918821191845249054) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 103916399583387) (lf 950356289807319082) (lf 103916399583387) (lf 103916399583387)) (node (lf 679963) (lf 9002866869972572291086) (lf 679963) (lf 679963)) (node (lf 3211529) (lf 9002866888664269963312) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 13355786375) (lf 13355786375)) (node (lf 1053936882281627786) (lf 131949449314356) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 117111747322053) (lf 9002749773083725561864) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 93469226631210) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394321764486) (lf 8322023459) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416622097) (lf 8322285632) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062963875027697860) (lf 765702099425329164) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856913457) (lf 7674647265562168016932) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282224791) (lf 7379517368183718068248) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 116010288283660) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 134148204068876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846250171) (lf 8707655929791062081578) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805829777) (lf 837764092583641132) (lf 10805829777) (lf 10805829777)) (node (lf 35738222026797) (lf 1004403883919212594) (lf 35738222026797) (lf 35738222026797)) (node (lf 1663131) (lf 6567779561946705330196) (lf 1663131) (lf 1663131)) (node (lf 3195157) (lf 9002857882564526833714) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9731907719) (lf 3473761) (lf 9731907719) (lf 9731907719)) (node (lf 59926672416805) (lf 927841585239539766) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503843527) (lf 8707691939896383438856) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 1062947379332612146) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 711647912404434960) (lf 114908697059465) (lf 114908697059465)) (node (lf 30240126951443) (lf 1080973869785677896) (lf 30240126951443) (lf 30240126951443)) (node (lf 131405532684431) (lf 91266444738572) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507124990128) (lf 7231979450987862016036) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 119307817394313) (lf 954846690329395224) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653868811560468630) (lf 950356288330924052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777875) (lf 87970460532750) (lf 1777875) (lf 1777875)) (node (lf 1148553160883421374) (lf 8707709972986590625834) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88255274414894044026257412) (lf 918828890037256236) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685099180) (lf 1062965523153518652) (lf 12685099180) (lf 12685099180)) (node (lf 778271) (lf 6789194534027151147028) (lf 778271) (lf 778271)) (node (lf 3309861) (lf 7674701319752812838968) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 1071960072790016060) (lf 1204363)) (node (lf 12416508041) (lf 139646432968750) (lf 12416508041) (lf 12416508041)) (node (lf 105015911309471) (lf 1062924286097981448) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990851) (lf 9002893894868871446548) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 1062946280693907620) (lf 102262635233338) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 972888033719779464) (lf 828740400519954444) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057627309) (lf 129753110380648) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 1080943082922835984) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 1080980467123880020) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843385361) (lf 1062946276330831884) (lf 62127843385361) (lf 62127843385361)) (node (lf 134706416615636) (lf 8707655927592038826022) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12684845205) (lf 837756396404949022) (lf 12684845205) (lf 12684845205)) (node (lf 34638576115755) (lf 950362886474530852) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 8781451897892126474254) (lf 6510288921) (lf 6510288921)) (node (lf 7584096321) (lf 7231952435987167510576) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 131948912050228) (lf 58827831894059) (lf 58827831894059)) (node (lf 4362543153) (lf 801728703729385480) (lf 4362543153) (lf 4362543153)) (node (lf 16443547845) (lf 765703206855852070) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863667727) (lf 918828892922937388) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049810471) (lf 112158239719488) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 93469226123276) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058063) (lf 9002776810074652622884) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 1080943083728535568) (lf 1237015) (lf 1237015)) (node (lf 64325524299797) (lf 950352988990685192) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728595) (lf 936852081955274764) (lf 1728595) (lf 1728595)) (node (lf 8121147509) (lf 882796793409601574) (lf 8121147509) (lf 8121147509))) (node (node (lf 86441664369572064459407374) (lf 927828392979054622) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911211163) (lf 950363986388828202) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608356753915930) (lf 765699907515662356) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178765) (lf 936845486496284720) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3293521) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131685) (lf 837769594571014198) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747289221) (lf 6789167505832317108232) (lf 117111747289221) (lf 117111747289221)) (node (lf 108807751488355205487820872) (lf 828759099197292592) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 26939175854093) (lf 10939727968) (lf 26939175854093) (lf 26939175854093)) (node (lf 11216124835161333678124) (lf 1144046255204073536) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1695823) (lf 846766893925957644) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 6936804524210208047140) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573011789929414664) (lf 819738703387082776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091735) (lf 116011093688332) (lf 105015777091735) (lf 105015777091735)) (node (lf 134705007206597) (lf 6493920524759159963662) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389500989) (lf 801734199140040746) (lf 8389500989) (lf 8389500989))) (node (node (lf 319523) (lf 94566053478444) (lf 319523) (lf 319523)) (node (lf 68723570860077) (lf 1062965522482430002) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321749) (lf 7674584206371291693076) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 8707800049377184710706) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13490004103) (lf 3195235) (lf 13490004103) (lf 13490004103)) (node (lf 33538124849165) (lf 100063880413238) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 846751503716155400) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 882806692772347960) (lf 16040943787) (lf 16040943787))) (node (node (lf 97317584773257) (lf 79169132544016) (lf 97317584773257) (lf 97317584773257)) (node (lf 63225610002451) (lf 954875277631717452) (lf 63225610002451) (lf 63225610002451)) (node (lf 8781650092566125265038) (lf 792726996127137804) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132506990543024) (lf 8707800041680603316260) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 7969822190145161576596) (lf 83571206193176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279136309) (lf 1062965520469164052) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777815) (lf 6936714440123032567822) (lf 1777815) (lf 1777815)) (node (lf 8523849793) (lf 8707746001783609655338) (lf 8523849793) (lf 8523849793))) (node (node (lf 1026915284114751620) (lf 94566322470956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356244511) (lf 950373883738456132) (lf 35738356244511) (lf 35738356244511)) (node (lf 12986944728738600517712) (lf 9002803822876323872788) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227943) (lf 936849884542795832) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p27835 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c36d8c8a8d4f1b3431e86a70ce61b5464643ed89ba30d425c83ed190e110c01c845487db1b34018822103ca190c36d8c8b07da186435248a58a9e154464387d7888e011c32184668d1300c41108c750e8a18a426e8c3503ca22243d388a70d121c721f6cc7d0686307483e83ed07e60e5c136831918c6007c33c82588947137461a803103ca128c344c5510d11128e62c803103ca128c344cc87008e190c0ff44a39912193c1108c750e8a18a40ef84dd186a00e434486cd0cc2221c44487a30f4e1fec3eb84a3000e04ba344c4dd186a00e4644864f0062088463a874503be1a243d187fb0946014461588bf188d1a2622186291086221c45284550cc21c7425c868913f31aa464549e39162201a4c2c031044231d41a381df0e06137461a8111060a205c3d387fd102a1e8c4438c890c521d1432784a30cc2014462386cd185622fe07c82f089bb00c40f2804309ba322c31e81fe89bb30743438043006208840f284dd18c607fc84f86430c82321c26b84c5191e31d4644874514911f1600b825689bb09c434380430062088463a81e503fe190c3208c89190e323c262874513ee135e26e85c309ad00c60f2825d052a0a4c1438c8b18fa3074631866f012622fc4c28c87088e190c10a822118b231d4644864f006230d44f189f908ce0f643e249f98c4e111c2a78563191e1d8c19987450e3a229c45487a70f52222444b86650d2611fc25c84648f8b111c3e2846893c70784087811718de0e741a38247101622b418d881906011f1601285ef0abf12bc26c43d9803211d409e85ab094100c6644862718ea111c3378c1d18fa097408f80310662278c4fc8c6f07b212e423284690b4e157c25084750f5f41640d843d98e12024c33781e1015e1efc3e287a30f5e201c44c82470d260e5c1ec83170e4e28e408d85eb036127e66478763186a00c4049866f04ba2d1c4fc8693015e42b644c909790de1f124fcc4470972119423489f38b4e27962f6856893c700c4223809303c20e740888247100e1e8c3df87d5015e04bc25c854f08d1211e3e188ad108d261660e8035052a322c2628293050e318c049825d03ca08541748c591912193c4c287a3213126166458c1d0c5e110c049866f03c231f43fd880710fa421c12282470c1630ac15d8397073a1c046428c6f062e006400f81170236033c0e281a8917f024c33781e104ba07940098027008e010c6438c35088618bc26280af0f7e1f0c3d187a9100e211c1238455072e0e742a88c6f191e22f638483168d63024c13880ae859b274c45f82bf0596318c61582cd0132094a166c67f191a19e464586830cd62d2412889d3059a279462c9097059231ac64283ab077631f463788bd13c610844c289f900ba1ac427c89f2917b22f41a38c7504423154644863106461b3c34781f1112e27d645687f2930b107c4c280ce93cb19fc34189d3059a09446468679191619ac30a88bf00b6084c8568c85056e31ac10a8c55191218c436786490d1e27d444982ef0f46034c4f2889d09be102c35950ad80b60eac1ae841f18fa31d44f280cf087231ac4c2c0f9188d0b366468b49185613f416689f3190a1ac405f89f908462612855c631006e07da854c9db117e0c7c1948c7518aa427c6358217212d429e341809f04b1428e38483b1062d427e84f8c352146088463a50a5876231f2851c331063e0ce463e8c6f191e0ec4850c6410e120c5c00981fea13f010c0ff82210c22190463a8c8f06660c8463e8c6f0762045c18b509d813222fc0ff860f04ad426e04990990f461fec403820504820d0c17a8397062231ba84cc7bf015d425e62c88bf059e274c84acc5705620acc849cc2b191a0264848c67f04ad423e312863d191619bc36f8243211b1a3c40388b11125422e1d488fd86220c4c009861103fd1ab660e82cf1856041c06f88fc8d531aa430786aca113131455f508783c2014415e8206a10b02ec562508391761f8a83dd07b15b9035606a801701ad42063848724a0ff315463e833b186941f663e843b18e941ee3c6877b0f222b7a499c90d12661c644a050778e8241da83cc04f0c9e081a83bc6db0eb62cca83ac6e509122bda839c18d20e3027c2ed506f8136176a836c0990cf2096a835c6550ce61b2a834c2ed0211315e62c8c6b054e318a61bc0c920cd30c66188c370652315a618c32d065630c2833c189039541462fc9050a0cb0eec18c861904b5418e0f583bb062e186412a47558eae1d543115061a07e074c82fc1930049417623984750425128e3278208893b128c2bd849c8cfb111c2b1863f08d119ee33e867b0bb5416e2d58180a0b3062c0c68024a0af16ac0c1505590e619a645b88628ccf19a43008666a0a717ec2c8876b0bb5414623884fea09f1d4c3ba504d8ea61c2c18b504b8cfe096a824c5f70b4a05041c681bd208f058c822c7e311761f72821c73b085541061298257031e1a040c2c6830bb505ee0c2857f02f50f261db809d04b10f1e1e485d9078d1a36337868c8d6f192433886b6a07f05440c881d2a07b06540e6503b86f60fec81cc2f506a140de2c5857d0116127a51bc08502f925760c481cc870325741c08a6706fa29024aec96912ba0dec4a94381870e0e0451b5035991a322c3698c6aa06718743079031808607fa817c1e105860e6c121502d822e0c52815c1dd03e5) (q (ReplayFast.packedGroup 6 0x31ac0f283ef190a418c63a821718b20acc1588c8d185619fc04c825b04ae0eac14790a598fa32246358c8b0dbe10f46458c7d0dfe1d7c56e506383ca0c6c18f832118fa30d4647828d0d8f010c32081fe8ca715742b18591093a11ee224805d09ee194c23e43ef806231ac0f282b7055e0ad46468c59185619fc10b809918ea095c18d828d18f900560188c6b03ca005461a8043022e11ec81981ff0c2218f4320902d062e32246458c8f0dbe1b1c85283ef2162095c8318099190a0ad461550a584ca09ec418d0a518c50fbe16f880f10221e8c3d38807106242cc63183b118fa1d8c1f750b38cde090a363c015186a0794021847b03fe184481683430c82323c08b8317006231ac3638c7d07620ea46318c85130a10d463a46c7866610c463a8355190911ee00a8c3508f61b1c63a88ab0686311c0b683948d8f42cc00a8c3503ca1b1c8168709191e0ccc1fa8c7c8d8f42cc0fd830b0d8e0a6463e833321471c8464748358cea19dc2ed46c788f6318c01890b109ba201c3d1880f216609746358c8b0d8e31f41d490a28d8f322c12e803118d610e437182de89bb00c426e8c6a883b204441a82df083a1b3436f86d70ece322c64686730d8d42c663190b118d542ce23d8c6304ba005461a8117006231ac0f288bd0622323c1a188ab18ea0ccc63e8299183a322c049866f048e201c40487a30f4e203c3fe908b2163315c15483651909422e63a811703ca0c5c385861f0622010c0188c6b211642be1b290a39912321436f843505bd422e1a18b4716923164101804b00a20094615809b012e23060d385da915722ac631447b802a30d408b803118d60794146828f18fa322c23d88bd0622323c199876318ea0d546428431152111ee1478c8b051a31f40fd825d022e010c0188c6b03ca0eec1e283c304960934642843108f6187c3848025191e012c1998c75042e316464482af0c9e1b7c10382df0ac31fec458880e88f700c46358c7d190a10c46458211191e0ccc3b18c75042e31641578a1c842307948168c85022e010c5a38b4908f6084422585db0ac21c9a108c623004a084446048c3983a322c2238c8709ae131446148c18c46009439e815906e911ee0f2902d022e010c0188c6b168e2d2410b835906b60e4c62c813d055e157446085910c4611ec0124015802a318c849828d03f631f419f908aa13f007c1258316a1270794849860f0c221904647833f18fa0ec418b801f04b1424e0f281ff0022004c84983170c320962849c11f07620f0c63e833f191e42042f681b0802b00c46358015211f098c60e4015802a0d0c8499099191e0ce463a8c89046a00c410b8c5718b231ac84f863d0c86423c6458c87098a307284fc64f03ca07fc0098027008e0c5460e8c870c32426c25c84c50d56322a84cc1e50c821c240ff80130629424e11a803118d609740fd909318ea085c62c8c571912193c84c8c8b0cde189c36f8243100e1e8c44388930cc21a3438a908aa13309740188c6b053231f460e82cd100e1e8c40786e70d4f10f416f4015846a00c4635801521261a9c63a509383f60ce4845cc8f13f31c2439049db98d6315c371843f05bd00564c28c7506620ce463e8015191d261611a88ab806231ac353c21718b2315c644864f040a1ff43d3880909bb3074166c09304c6090200ac03118d60794320870903fe004c00a8027008e22f460e8c870752024c1318c850552090440388090f461e9c40787fd059a316410b8c75191210d416f90990d9a1b7c25c89f8859b081432386512132188c64684c50ce6322a018c1e50062088463a84dd186a0b3418f909f06620ce46378c6318fa323c10a870903c2190462c8c8903fe193c00988bd062a30741cb83a90686321442482051156128e3fe83ed91662022166c21509ba30d4018822118ea079462c81df07da323c32084a3190a0d241668c7d03fe00440098c89183a193c3538849040a1ff43d38809102e22ac63188bf214631ba45fc111060122ae04982490cd619c43378c8d19161bbc35248498576212463146a7872e22f4637839f04a6318a166c03118b21a9c63183ed191e0b3401883ed191e1904454c1e5002207fa40dc7ab10350b360f2864104ae19e4166484985920b1c84946a7844231d42518c85085e31640ef82bb07363074049826d07d209044f1882e89470fb464780310946322c3538c7d1092318c13788a9008e307464384d7098a276a454c3ed191e190401888a583ca07fa424c3ed191e128c3538c7d0c82316401881e5059b07fc64581e50022011c12b8c1d190e135c33f84c5050a0b3464646a79916190401881e503fe00440238c1d190e135c26289db04e2318c1d5825289470fb4647864118b2077c26e8c350062088463a81e5094631f40ff83f7001e00441cb83ab075232246318c6f0c9e04441a38301102e1e9c3fe9087188e30ac0e280f9019d128e25183ed191e190401881e5168e2d243538c630cf2095412b83bf0782027c2ed871d8bde1aaa353c26d1839128e11083d320fa00c44ec43ed98b2128c6448031130a31bc1a1822118ea0d24642868918fa1d74018822118ea26146378343069232141f6868983ca422a1f6c22118ea1d1431484dd186a193c344866508fe229438e88ab0f56212445487a9106619844c28c6f07da1a9a453c447008e190c23246a78062) (ReplayFast.packedGroup 6 0x24c60e49db83c21fec4038207000a09123e0c8b30f8120be1668c6303c2205c26e8245073a19bc63e829919151ffe40587ff210d0fa641783e88d5b0b340188c570d591e863d0800c8d5b205c00489cc859b0b3440b80090062079435682570cf219fc81a89da8d5b0b3440b86ac918f30746458447190e135c26288c6a0c7077c1a383028d5b004435647a58f4a0032818c709191d2af60e28c4693bb1c9c64749db8df227724c2c67904ad23f64538c869157322c3b183f0902f00c46358817191609f460e489b8d02176a440c56105c9205e40b8c1c90ff110c319855108a9205e12e803118d607941318c630cf242dc12b47b383ca40c2268c4d10996176a363c8b110291a9e2348c868ca701742c843ef888e11a217dc0610b2107f633781e1012613140fe424d916620420ffc099209507f68468244801307f4004839703ca09340ff8c750d8e31bc17d8c8f06720fba17dc1e5214107fe12681fd00120e5c0f282fb0c8207fc0098043117a30d46378325073f0fdc63e42fb849a07f400481e5191e0bec637839f18fa194c19f8c630d4e30d217dcc890c52085c62c864f049a07f4004803103ca0bec17a832d186a010c0ff863d0c86322c64384430d4e318c62b866f040a182c3fe88b310fd1a9e819804303fa00241cb81e504b242dc35643ef986a010c08b81ff0c220c5a1cfc24d03fa00241cb83f68697079447e424d83fa00241cb803118d6079412e834b18c60e7c637824d18ea085c62c8c571912193c3298c7d0532307464580930cde189c36f83ef048a0d0c40383130f461c244438893191e198438a868c8ca70e5c1cd8c8506aa0c4c1888709022e323c19f8c34849b0e7c63781fd00120e5c0f2824d19160a6463e8331066630d464784a3822e22f2126c379073e31bc1a58c6304ba07f4004839700620794337824d18fa307404984a3191e0ce461a8117062242c4122880710121e8c3d3880f0ffa422a251c34b18c609741cf8c6f183a024c33781fd00120e5c0188c6b03ca1c2418990b1048a201c3d1880f215e276a1cfc34b18c609740fe800905ea0e7463e8299183a322c049866f07de31d41908c8f063e30d40fe825d0696002417a8c63073a31f460e80930532322c33783ef18ea0e7c64281f903f600c463581e5168e2d2485a84a31912189c36f868f112622543d187a7100e222412282ab055a30ac646805b0caa084c1b6836f0ca61c9c6448c6b0dfe187c64586df087e1d1c55e866709ae11fc23344a398c619bc62b8245100e1e8c40789da87df318c018821718b2315c644864f040a128c122434b83f209740fe8009006231ac147828d191631f460e83dd049a31bc192906307de0c9c17a8c3518ea323c10b90b518b2322432782050c4e1b7c4028695060f1ecc44d424d83fa00241ea8397006231ac0f28307022e30d419f8331191e31d4384821706263164644834306aa0932183c1fd00120f541cb803118d6079445e8311191e0d0c1998c75042e0d5462c8c89049b321432786df055e427416f421191621fea0fec03118d607940ef81e103c631646318c6f042e31d40fe81fb051a31f41988333087230d46478117117a1c24125824d07760f141e1821083fb077c62c821718ea078c63781e118c607948498c350086045c0ff86110c820c5c64783b1066631f200ac9e3048d002600a8c6f212a002463a831b063e0c8483186c718fa30d46478c6304ba07e414c84dd183a322c403866f0f46224c85a81fd0d1e189c64441fd80621b8c635400983fa0024166c28d051e00c48524009a11e322410b8c590c9e425400a8c6f18c622ac26e82f910121e9c3fe820700120b34645862721210b3610b8c591912193c84a81fd18c6137440487a70ffa081c00480050002202c3d48881100e1e8c3df801518de22ac17c81f903f6423c0188c6b053231f460e8325064e30d464782cd190e19f425c80ae859b203c3df862b0c1619ac16680af09721a8a166c6cd0d4d07f68478c89042e31643279095002a31bc0188c6b03ca42e40088013004e011c0fe8043183a321c61a84430c560c941968c7d191e0c1c6318985059a426c17c880b097213143d48c8b1102182c33586aa860f0444643862b0886193c854867904b21aac1d584b9190a0d2c10287fb0ffa1e8c3d38843102e1154183854f0e021c92854cc87183a322c26b84c5215142e68478c89042e31643279095002a31bc0f281ff0c4a18f432186411916321c64784430e0642443568c62a13b204c10287ff8f521ffa356c1e503fe190c643863d191600c46358c1d09ae131484e86aca12342cc337880d110b182c3d98884a11f00c46359091211e318a848c25d1912085c62c864f212a0054637803118d6079485b9091191a42e40ff860f0c4a18f4321864104b2322c6438c8f04f619b4221870318fa182c1d5887f190a1e9c1a587fd040942e6848825d006231ac0fe8c1d04fa322c33c86fd0d49424685b825d03ca424285bc25d006231ac0f2801103fe307431e827d1915425600a8c6f006231ac0f290b704ba1b1c63a8217212a3162363c1e5063e0c8461a86c7191d42de00a8c6f006231ac0f283ef18c6315c10b8c7519120c6c18f832118fa30d464780430c8207fc14c8c1d1916024c31386df0cde091c40387a311261a3c85ac4b9098a19f464343ef8062))) (q (q (ReplayFast.packedGroup 6 0xd5464281ff072e09340f583e90762318c15d883101ae322c60e800918aa07746428c59057642cc40588ad0fe600cc0f940d7801231540ee8c1d0066035c5028240906307fc096c82f183900560ff800918aa0054645812d050209ac418412d802a322c0048c55025a40bc647863503fe0e5c0ee8c1d0066224c63e83b118c619bc0498a05048d224e0048c55183a00cc00a8c8b025a40bc647863503fe0e5c0ee90310ec6224a55ecabd019d423645687f303e127863b189e087e3278c3f7401583fe0fc40c78014a05f07ac384831487e304b40f5870b062900560ff824d03d6002462a8b471692005425c84d1190e307431b803b01ae20bc1f848fd90de212a417c00918aa09a413f883087e3002462a81dd015e23f43e140d7811e024c631828b1309005609681ff072e09340048c5503ba20bc12e8297051631f46318c1d0066024c00a902f048e19ac64480d70fe622b4419908b07e240c60f5800918aa0cf48188314a1171a8c31c875d191d421e06d80a6a05f002462a8033101622b43f9841c802b0a2c6318c1d0126002462a803304ba07743778c89191a035c33880150fdd31ae10887ee81af002406b8c54912707dc3f988ad10660fc2417c12d03d60c54187c6110c321aaa096c1ff0012315400f812d061e31f41d88826861f09740f5800918aa099c1408c63130a322a096c009022e30d40ff830f021e20bc83f8893191604b46478639111b002462a803703ba22323edc7db03ee21bc3fb412d8012315401b81dd0c6a04b2449c117001220bc83f8c5503ba30d485587f3115a20cc44b889318f9315e42489cc9127002462a863103fe0e5c64486db0ebe0fac346843318c60eec642482f8012315408b8c35006e07fc1878397049a07741f483b10752318c642882f11260d046478895191642cc502c80b11fb22b43f981f2912b18e43904893801231540ee81f70fde22c440390b319160a5c4e6482f8576086c62c439f8cde024c11f89e3048907fe1cf81eb001231540ee882f06860d541ab8c8518b21be4644862d0c9e07cc3f788b10ff60824102805105760b246158c6303fe3232446c7270a9e04bc3ec889f0fea0fa40fb482f873e07ac0048c5503ba0c4c1888709021e045c6478c350c6a00dc1a0812d83ee1fd444f87d9025a20ae0ad8394904f318c1348c1c873f09741cf88198012315413f8c1c902f0aec1cd824304821814002820a902b1b6c34647ab8cde1a4a3d1c475004911a604980ae856f110c2a88452849b31ac23487a3072e0d5c0f5800918aa1eac40a82130caa3224646862d0dae205c63183b1077631f46428273056e093240bc1eb001231540ee825f055a19c4121880b115a1fcc0f98037205a30d240ac35703d6006418a47ab872e0d5c0f586170c321c241098c8f002e016c6158c890f56318c12b83b10776097463e8c85056a1b9c12647ab8012315431a81dd0556097c04a8241101622b43f986ac8f4711a41ab81eb0f46185c21ac43504251ea636481b509be030a3d1c1eb06ae0c4a218c1eb0c2a1864109801906310b7e338902e849b1e8c21887f1049a0b7a3d3c11703d6002462a81dd205a0c5c1a183970762080c63187fd07da09021f4c00907d231523d1c00918aa09cc3d146ad8d5a07ca3d1c00918aa077437c83e903e51be60048c550d5b00cc60e46098122037c05344dd900e1fec12182410c0a00141034469801208b221ac019062110760048c5520560fa63168c888607169c2c8423f847e322216ec00918aa07740f742cd8ac61ca211fc7ef0012315401980d78c5a40aa018c0450cf900260f2803118d6205c1668c6303c21ab410b8c75191208fc0048c7d0872035c642839b09ba201c40487a30f4e203c16f82dd0dae323432a8c1d01be30ac02d82130686107206bc03118d61ab410b8c75001231f421c823f1912205c845823f210e1ab41668c6303c2079441784dd18de0e5c1b283110626006430b8212801308fc84381f903f61ab4644821718ea0b3463181e1102e00240188c6b0532322c60e88c70cde1b7c313809303fa091464388070f46203c44982df05c21a3c21a80db01be12e46428c471856229c23481c500b6169c50280d7094213dc37c423fa10e1ab4644821718ea0b346318817001200c462b834321624234637909106060e7411f8c7d0532322c60e862707d20e44414882b0f4e1eac44a888d0d1e199c25c84c508fe23f21f4c6ad1912085c3a38c748607424401882cd18ae42c46378c630686421c0f0881700121ea4304866f0606322c40a82990f460fa463e47a9a12200c41668c57216231bc1a1908703f61ab4644821718ea318c0f08817001230740498247100e202c3d187a9104e20641c883030e8a1c048515091806231ac3568217087e31d2845c8070f46203c84550878d5a085c63a803118d610fc843508f9026222e456888a98af1ab41668c63006231ac0f28c56a11b00c463586e71911065e0cc81970049421e40b800913b1315e15682ab191a30ac32a805b04251ab68438c570d59422e37382de98af205c1668c6318b200c462b8c890c9e422c4ed87a31126221c63582991916307436f862703fa198c3478c8708fe12e4453508b859a00c462b8817001227341668c630cde322c14c908798fa0b340188c57001231ac21e8a00905f0b34631882f206b) (ReplayFast.packedGroup 6 0xa5c645866f006618c464481f30fde22c44038247072e1fcc456889701860b7c6438815047e00543ad8c8f0e1218fc0f887270ab2060216fc00918aa00cc31881dd03e61fcc45687c3098a02ba11fc14b06ce109a0f8c1eb0945012e025830918c5012e00a8009045e005463a800918aa31f4197825d03ba0ba41cd87ef1162201c025865505be3234615810f8ce20b1404a82448097030c0ad8c7d04ba005463a800918aa0cbc1cd87f1116620a408787ef11621f2440382eb03d607745a482130032012c02d8061185602540f88c85047e0b146468241072e091c335866f0d92322c27d84ab07e509060f58310847f02540048c5503ba090412283970cd619c421387a9191907c604a83f9058208fa087c01518ea002462a832f06860d941c7842f1909030e12e81eb0612318c0f88c590186016c0878c7d05d20d5c16f8212821f043c1848c63206a0f621abc10f03e231641848c63002a31d40048c5506ca32141cf8c7d065e10bc500410f83d607c462c80c31912016c1848c6304ba005463a800918aa043c63e832f05d20b7c109834306ca3214217835a85bf016c00a8c7500123154197839b0fde22c44038617041a1954646867105be32141ab801f15790d5e0f5800918aa077418c8397048e023c55e410f8612318c60e8093001231540198297191619bc318825d002a31d40f581dd03e61fbc3f888b11166201c4148247072e043c642840f07fa322430d88bd191e0cdc1ab461b802a31d40048c55022e30d419a835a821f0c246318297191619bc12e800918aa077460e8093100e091c1cb889d03e23164061805b03d60d94109842905d2185c32386550ece322418c8c8d0d9e007c35984df01a5030e0f88c59021e0c2463181eb169230ac06182c1058a321464683650caa084c175801900c21b2464484fb0956186c63e83a90621186e00a8c7508760fcc645875f083b1b6c56e43f384ba005463a800918aa0cbc1cd87f3115a20cc21d908b07e5030e1848c63012a07c462c810f04ba005463a81eb001231540ee83d918fa0cbc11f836507361fbc45888070f920914120866f0ce20e5c6458c8d0dde1954364821309be012c06181b5084d0e6e0048c5503ba186a11fc25d001231540ee8c850736090440388b1047e30721ecc30918c609740048c5503ba0a5c6458c1d0c6219bc0198a05048907c61848c6304ba005463a800918aa0f6420e8c2b012a0af402881f1066a0cdc1978c35191e31f438487a683e3014415e81dd0ca6081c300860503e20fc41ac465383ba1fec3fe88b111661fbc40481f10c060d621ecc00918aa09740ee8c8505760d241cf8c7d065e0f6445887ef0c371be40f7439f84ba002462a81dd052e322c1cf8c1c886301642c8441d988e03e41c8c1c503b50d6e0ee862d0e8e07c41c887f1116620a2087c10f18390d6604a82bd04890b7615f865113b5043e335830918c6097400a8c75001231540ee80330126043c64582970ce631f4646832f05ba1fbc4588807048e091416f8397057e321462c836508610b7612e82dc86af1d141c8410f80120c2434382a318aa18c4019861904ba005463a81eb03ba0d5c2a783f5062e043c08b8c35066a1f6c097435780120c2462a863118c6024c019866b0c361864307825d002a31d40f581dd06b213141ab8c870026011461a833503ee1fbc4588807048e0e5c18b43598012315431880330c32183c0ee80af0f8622b43f981f7066e27721abc4b9098a1a9a184cc1d051231f412e828b19161d7c0048c5503ba18c4019801518ea31f419781f70fe622b4419907d07e509360f583650632419430b8017042507fe09e80d78bda06ba024c09904ad005606b801506ae31641aa8c8503fe0c241858343049a07ac1ac812d06b6318c004907f18fa0e5c20e87ef0fe622c445687fb106601246478c57051622aa024cc35001231540ee8c890c9e081410488490096001c145824b118e0094024863f111910760048c55186a00dc20e435b8012315461a803718fa077413383d911621fbc20e435981ae31f400a835718b20d546428343049a002462a81dd06b20d6c12e828b18c630741ec88b1047d0f663fd8807102d0d6e0f5801506ae31641aa80d703fe04b4642884918fa27344e883e313a90d6606b8c7d002a0d5c62c8355190a07fc18481eb001231546458281183a0d64424835b190e135c26289d286b701141ad839302790d6e63e800918aa322c1408563191e0cf44f04359801231540f581ff002a0d641aa830906ae316406b8c8b0d5a1fbc45887fb183a00cc0ee834318fa0a044038c85102e318c3fb886f109618c41ad8b471692092c34982c718560f642a783e9190e111c022855b0ca600921ecc00918aa077400a834301ae31f414086ad0fde22c4403835718b20d5464287fb102e318c0ff824b03d60c2460e87f3115a1f0c41884b9098a321c223804508c60f6401248318012315401981dd015e001441882088d27002462a81dd002a0d0c06b8c7d19160a0435687ef1162201c1ab8c5906aa32143fd881718c607fc12581eb0612307401987f3115a1f0c44b86311186224c64384d7098a284c50180af07c6001434986050415224e0048c5503ba0114012804b041620c63278c888d5b035c63e800918aa0a0431881dd0d590fa622184c508a9035e00a835718b2)) (q (ReplayFast.packedGroup 6 0x182a3d0c8b10f41213e458889c8f9322c43e4460b90fa182a3e9c8830c1516fe43685be8aeb21ac2ba47b190d215d2237c84f08dd044e3e98112801b1ec40064a058c9e08260ef82089407051c0dcc5f7037128062cf85ff8be217fa4f9c3bb04aa186412989ed803e0c5a2b2c5a70bd615924f5c18903aa052c0e6431183d60c4216ec54705b921fe01c887e821f0784087404983d2012221bc5fd086d27a62fe906693cf07a483649e58c8242024f0c1e720b927762fd904e93b707ac82649d983d2412a230c44708c1119e22384668e1b152c38643c983d20f2208ec54d0239084e0f3821284a707a4129456b8a8e15aa2b3c5470acd12de22584b688c7111c2314465888e119227dc5f909f511f6224847c84b707a412d425583d2095212cc1e904b1095e0f4825689fb17e427e44f98bf213e227fc5f909fd14062fc85008ef317ec3bc47718bf61dc23bac5fb0ee9275e0048c54802b0054637431783d60c5a18cc1eb06310c560f58314862707ac18949d583d640b20e8c5fd03a125762fe895c839717f40e541cd8bfa07320e7c5fd039d1dce2fd87728eef17ec3bb47a98e6a1ea24e9c1e9214d27462fe903e83a717f40e949cf834a06742ed49cd88e616424c2c5ef03551fce0db85bb09c90d5e2cf85f102c61fcc1ab47db82821f6a33ec5fb084a19f24c1c14506a522ae09488aa917b22f44f449818bda04ec0d548c786720d0476f48c3905a1f920c9c5fd0325107e20f815706e1032606280c9004922f64f5878f13cd21462fb814103711fae4578850886b1fac21a8440917317ec36087710eea1cec213412d8bfa109409648b58bfa1b0406687710b1620222aac5410aa922ae38b839a9127215c3e547ad801a21bc3d64841828205820f7c5fb03dd1f8e23887e28fa321043e8488d8fc21f3242bc8bb10ad21e60f489848acb151c2b242cd8a8e0b3243ac52b20a1219e25585da90c705041cd417f826e053c2d4817e90b717142e383ca909715043898556909313c406a4075810201d40124821830e208241fc54713e520861a883a5104220b645b882c907b15042278552903f22ec40f48339176219c2ba48318e6a1ce4311482f8a8e2792414c841107d209e451885a904701a40b148198e5e0dfc81c48178bfa108c81e4815889e131a405c54b0bb5202629684fe900f166c28e85fe8fdb21043f647fb915e208a3f9c8750fc322bc3f047e38d8213e23efc14508221f6a251c5f1030e17fc43888bb0282104c25144dd89ba1f8a3edc59f0be2061c35381b88f8b1d443a786228f53152c3a7870c8f4f0b147d845698a8e15a22b2c4570ac91be62f7852909561352359c147073d19f60ab867c8d5b151c2b24311822e0c42353d04502c11a4e0a0839e8cfb075c4ae465388ea164230dc6b90d7a188a26ec8bb10e1128e3f181b8886f055461b4193832603140e543f3870e0fca1cdc5990a820e6a21ac87910790fce2a08599028204a40b087dd0fbe22ec45b87e310c606e42d8855687d722ec45c41ef884207ba09ac1870e9617dc0a382f508220e9441688b70fca06e2098c135026200921ecc47109410ed645b88b4873f17dc1ff818703710e6e2ab8161071f218c45b87de86d7218c45b87e486d321e43f5435b8fc622ec41c43578b3e17fa0f9c03b03e50b762d385ed0acd0b362f584570acd09361c685a502c5090e03687fb11621ed20f8c6590cae16420f7c753025b1cec3b9411b8c521d0433040c38c32187408d8316809718fc16640158096005400482328097005463a800918aa04b4025832f01860ea463e404b8012315460e8033025a012c00a81dd03e20e5c1dd83a9105e318c0f780930fde1fcc45888ad100e1f0c41982470cd619bc3388c8b191a1bbc12184b90156036c178424398fa422c83e83ea83e307c400a8009045d07c60f5824318fa20641cd87ef11621fc445988890ff6093463182dd191a04b41b281f085bb04b4403801518ea07ac0048c5503ba19c416e810f18b230ac1b2805b04263224323862d06131d1c36a8660849b04b402581eb001231540ee825304aa007c04c86190cfe0c641268c2b191a0d0c62c82cb00a2080a160c09d0bb5090e02583f683e3195421a412d83e204b40f88397190a012c00a8c7503d6002462a81dd168e2d241848c630486316442484dd11621fbc1cd8335066e0cbc61a8c8f18fa1be41da83b303e618dc3188c8719160114268867c8487002462a8c890c5a0c2463181f1190a012c00a8c751692090c1b4836b086e27644e88335065e30d463e83b50ee627b420d8983034240f2121c397190a005463a81eb001231540ee82c10426195464686710586090c4e889cf10160dec84642c1990a005463a8b4900b6017c61582c113a2273c217840518fa26041d981d2861307c4642804b002a31d40048c55076231f4197842f13b10b7e32a867f0f8a084a0f8c1f1018632146448015009631d40048c5513ae10dc1ad840f139907c60048c5503d6012c0f88c8b104e08fe33c825483e3002462a82831839030e00a8c75001207c462a404b802a31d40048c5503ba0974061815b00960a2414b8c6319163074318866f0066024c0f987ef0fe222c44598807105209141238397047e321420783fd071e07c619a8337186a07c4647423f80960a246318c1d012609740048c5503ba) (ReplayFast.packedGroup 6 0x1bfa83ac74120e945068a08eed04d234fa8a0c26d04ce338a89fcf731a1609fc75c5133a27e44cc682826b19bd44ce1389132a27f350c77882691eed44f689e826d04fe3aea89ecd0f04ce339a89dc74720e944e613890168383070404b80cea26f006c00e8830a26b1b943314c8b8b26322a3e8c7d110f543362c990cca2670a0c75a4f7b84fa3dea898c2631a4544be33f82549cfb39f418e8e30a25b294c54f82f514f944ae895912d04d609a4694512d9db209c466d512b9ec23ac41418d009fbf3f7c7ae826b1dad3806700912b1dba0ce46eb512b866e0cd47054e019fa638041a08ed09f9f44ac7f387431f9d44ae3a387411fa544a68948cdb04be344a894c26904c63b02893cd011e9a09d4758504b8caa412a892c78f132d448e27391218b5e17fa88fc11f059944763ba87770e721f122dac5b50f61446e4478662a2331bfc27886f6a22f010c0238566a22b17b435651138d8214b437e511187f21abc4ee50ff8a4e43fa887c7e9104e1f9c2fb80bb08da1ec42da84e4a21b063c0d7510b8e12225282fc7210c7e159a4aec535094119de0f88212859b169c16641d18cee12da0d9c5ed027606ca064c95d0191035e82c80d6819303240aac95d03a2073c0aa905ea21320c43bb51078bda06240d55105831a062c881c08300ee00920d4c1a90b8e06ca1abc51d06ad440629590ff8d821bf287ec66321f721a43fc50e9811243a209ac3dd026943e684d8450a1ef14d408648af832222ba4aec15112b943d6331806d21e71eec4474819894e139a1b4c81906d23222878c1fb10610e6e094839a9177055445d4819828e2062877c18b096e176a412c18b04810da61b48824a17f02fc85f81be9033104440c439b8bce0e6a876cd2104d23d623e1c9f50f8543ae14d89e7054943a629a849c949b1c543898a4ca1cf3d643a08f54a1c3438487490e71ea209fc67f50e984be09d41398d04a1cf099c1348d16a1c343847628cd904da3aba870d0e119ae09e475a50e584be09dc1398f76a1c7099c1358faea1c3098c1308cdea1bf097c13a8d10a1bb010c86dc64111494366008801f0279218e2ef886292ef16744bb46a782821a9c42850d7808a0fba1abc06906ad25de2cb85a512ed43564bc859f162d1c9632087248aab113c2aa490f8e2e243a869c70913a917d61a982cb0be943461f688109847325461180e91ad111c6238852b0941415e0458393029e415a867c18f2145116e22d813b05b9433626e90b6a197141c25380bf188d43262998106876b0ed43f250c78022023242ac59510a9431604c8024a18713c429d50c18cfe095a85fcc3709d142f631f8724a177149c27e50b98896176a85bc5df0bfd42d636084f8a167420c43885f0a163163c0e950af883202e40de50ab8f8a1dc2854c187214f104c0dd50a58fa623f422850a180224282851c753079542862f787aea13f211c2284c878176321c273509d817606da84dc84d0ff1425631d8464a1231dc43b986af07f24244274509388fa1642848c85d0fda06ea6a5c44f1a95423684181baa117185c3905081895e136a83fc7070e4141f62c584a0a0db11c427c5067829a05f2832c53309b141862be858f02f941762eb84d8a0a318fc233504f817606ea271c46d09c54136233863b09b1412e02d8212a0831d14742503f89ba17fa81ec14b032610dc09850398af616340c050358a6a0bbc24e8233008a40c632183eea05f1abc3bb502d8b1e060a647c82710ed322e6458556991b1554645c66910e617fa644c411030e280a643c5bb036d321602a822a839b10940e6415f8252057c63ac5e702521c642ab4c6f82ae1cec212837098c7083439e865a98b3014c0464c57884631563a98772988f1dcc3b883f90d5e06f42738c37904e1fa2329c0590ca530ae094839a983b12b43114b49832a074a5a3c03d01192af63f388590be519ee33d84f5096d284e25784d4918f11b427248bf8082118a0acc6390d49054e0ac815290cb420c0de4855889e1554263885510c922ee0a880249173072c0ca8428916f18fc2324729895613e2391c7290c221c8a45ac46d1167129c27248b18b761392457c151023922b632a821291471eb43e9438f8e761dca0afc38f02bd228602386431149138e25384e2913f0114232489d88e21262448c4770f89220e01e80410acd1fce0ac80570b21054e0a980248be717cc3f9487d916a22e2437c5fd20c121b60f490408947167c25143f38bee0fca0fec27103f9202619f88c68fc714ac3f148078bf220222f8c5f1100d07ce31b81f2847f07a411f435983be0d621f4c62f07d10b7e0f482de90d7008484f476983c622fa0ddc5f70375080e0ef8202860b078c182430183c60c02103c1df040d082e0ef820a840b077c102424583c20912123c1e1048d09260f0824888a3110c22844538886114a22ac44308a907de0ee81f689cb17cc27245578a82155a2a9c5410aa506fe2fb81be836f17dc0db41bd8bee06f22fac5f50ed113ae2f984ea89d317cc27444e38be6138a273c5f309cd07d60ee81f48f7322b43dc47a591661e92422c8b310891fc645987f090ab228c42a47cf91461f3a3d8c8af0f6116fe45b85be90a722dc42941139176044a41bc837114121a641b8890909b20dc426446f90de11ba42fc86f10bd1eee43787ba8fb3227c3ec460b9162)))) (q (q (q (ReplayFast.packedGroup 6 0x48145268a54939b1cf44e6520d87ea06c2230c63b08c1481e0a783930301111e2d581d9026e116c03e9147088e481a905c3931d0d48261768086a0b7053c045839320b5481e82c9156a40b293438b8b18a4071a0c25b52018eaa176a58fc5830ee1293e3918e868f472c7c5278a58889311243d151ff87160e1451944998c7612628fec7c10f6d2a762278a9ca3f71cec3b85071a0e221b2121d079009e090a8f8c5c523e147e62eb81b0a3ef201c0d880cb208947d64ec91df031a176a8f9c089094147c62ec81b0a3df104c50b508b8c1a422a0a9c15308e947b67fa833b1dcd2c7e5278717163d112e10984770caa1402098c44b096604c28d9d1b3026143de02980ce810f021c87b5031808e40c28f5c6ed0ee147a644680f2a3cf010c43251e5822e0c5a8f1c1ef1541478634582db014a347a8efc09f04b511d623a8302a3bb274c2ed51db83ca07a414d51d98c8615aa8ebc6430f65212e2cb884aa3ab15f42bf837080ff11d403f849ea3a7183c30c8720a3a33a146e6815d1895473e18e8e08a39b1cec3bb51cb8e124702351c6110c321a8a81ac0892069219631e88a48fbb21943ee51c98bda46f641f91bca38f420c2a2511b8bda176a82fc5ed105f417c4174445888a446a046c08d046547162098bf89213144428b8908990b1a64311408d990a02328a1d1430ded470e2ea8770a1af18ec86b51c18c821c828dfc5fb0ea641c41e64a4f8e261c5452751bd914e15aa8d4c5a9235146ee11b83a6910704dc8d8888302f946e60c783f5035d46de0078011019d30de61b84e4a36b0c5c1bb48ab8bca22aa822c13302760092126c3ff02822fe4822824c947746d438a8713147546d65218717159d46ce0c681aea1df007c2a690eea363451c2d488b7235128de2be858f146d46be6908551195d05260a4827d04c63dfa0a4cfbb04e23d4a08ec149023946b62e285d9035546ae2c1854b062e0dca7bdc2631ef501ce2d5808b02f901c6038800100e502068a391a9010222da03ec14d00fa05f28d4c137105d460e39d8735062915562f28554a2af07648a8439b8e320e6a8a4c09904a5057e2cc815ea07b075c81e467b8b8619ea20dc41b2305438e1319156a1ab0c848a44c8b8bbe322a1a7c339069d42be12f90e2a0cb25dc86a4545828e42ba237c5ef20c9044e2a28112888b111423743a38c7e0e8a770c05f1dc1284e2f78a12839b055c0e64c758b3231d23f1c5fb0fc507ce0ee81f290a30a2c11f43e9806a0fa22abc1290b3e177c2ab886121062142646c5930bbe323221bc1d7086d06b60c481d50359469e39c87350f8a186c3ba43038a8e0c0a474c5470bda23762ed867b813619ea247c057091e11f246ac8dd0f2e1e3c46a48dd91ba1e7447451a59fe234bc2628feaa34717bc0d751a1888e112c2f7853309a9451e2f69146a33f111c22584daa283380470a831d1bc544fe8a0913ea33b07b4899828122790efe1df85daa297452c14e50cd8e764332827c417209d451e2d491469a9b35443a08d4ca337345469b82651a0546662f68566a19b053c2c841b9a19a06e28cbcdc3065636f244ec3a9062d031e06384b309f514ae295889ca32b1abc37b43a38ac6119a1d0c3a30b7a0e825d2c09921812da65688ac90f062b325b0c00f00220362510c0bb144126fe05e89be96a32e945b08b5105022da28c9cb2716661df459a519183d607a41e7507983be41e25d0c0f901a92e561ae842c96b32e545ac8b6104e62d425cad191172a09e45d0519184ea09fc5e84bf9830e21425d2cba5050609fc5fc406b8fee1eec0354ba597420a145d2516384c6458a4f7c4c513dd46063bf8b2e83fb18bc0fe4a938cde091220dc5fd13222a4c20d8415133d2a4e2fd85fd1366104c549517d8bf646048be8b370f162cb28c0c5fb15ca2b5c3c18ae0932346044c8518f88362a4a8c6ca15017623fa8c5c66d0d1d26462fd85fd1322283c2068988932317ec2fe83ff08022642515c7970efe28aa868ca170efa287a171d0d105c5462606e80a6a30f0374026806aa30b1fdc84b80a6a30717ec2fe8a0d1316105c50f51818bf617f4205840907fa268a8bfc04f041145f62fd878522f71e743c88b30a2f3014c06c51778ce20912577c5170a12144c57751758dae192433151738ac6435a8b8c05105961944103516f813227628b6c871216f164c85b516b8cc645a643488048ae7016c06c434f86620cd477a434d869e15cc1a65167806a114442380a8a2cb19e41458048a1fb192487e51638126181287ec62d21fa457a8b0c6730caa1bb427886c8a2bf00cc815515d914e11940208232a2b7125445346058ce20ab417090d104891586028864f05620b842b082068c031804302868ea2b321343de515781260a9c1224fcd88da142c2724ee18b1e1dc43b9865506da084a708d1531c223b841948fcca2ab0cd418f8ec0a2a7454c70383351dad454e18e831f1bbd3b668a98335063e3b628a9cee306523f4235fc6bf08ee13e2269c5eb0956149c34d845d09a513762b685710bfe13740dc41398bde06c2040c5a9010204e40be5151826e453e2f681aaa29b345c76282831f5d452e1528254a2931c0c8315147826e159a574c4bf0dca120c57451459d9e09fc6904ecb9d963bbc6a082751f593b2e7658d1d04e63392765c27f04f23b2a8a1c6c10a72) (ReplayFast.packedGroup 6 0xe1c1be8a688be72b843c58b36873702fc3ee816082bf0b3457c413382661e5c2f941338282057c0f781330f2e15040b18acd07020e6a0afc77d0f2e25b43cb895f028204cc3be87970a8206d40ed8ad10a660e6c0af837900ca0bbc37e86ff046608c434f886520d6011c37c41338f2e04cc2f9c16312d104ee28780bb0b3617c423688710aa6215c2f941338f2e058c0a0859f191e247c55880798bf617bc0c785470ea6176c257880b03de153c0b185331b32068409d81332322009403c8ca29b3317ec3a9880b0a9e0b34651cadb14ce286c5598419017e142c23685530379323e3cb81631295321e13e8cde95bf0ea41ba4adb91a62b342548ac49403328c0748d988d7715342a583148a8328040b1879714b511be37c84ab0d76150431d846e95632b843c98ada9403058c520478795c61e1c56d495f92be2b943c98ade92bf1e1c3be8adc92ab323c272494b95c624be3be8ae0923f06d40ed44e189c242da35dc7570d76126a458c857210602ec0de81bb0ae222c248ac1410379126e2fc84ab0a4e126c39448dba3fe252c1bf895491af11ac4ae48ab88262972433c0890465218e38791a91475210625780a09017152485c47eb82d608c23efc50f1555146e28d89150a422ac21edc3db1521146e28e851b123d1f560c7920c8eab12ac29384d88e7f01940c046bf895642ea254c5470bf212ac29386bf09511a862fc88668b7f02fc49745bb8bde175c26d45b1908a22222d7c5ef0d420a9432184da8797061c1e5455780d203ca2a9c7e92106209c438912109c915062fc86bf06a513868e3887089a71dc43b986af07f2122c0dd85b10b7617fc64784e682c71e743cc878f15ba1e0c3ce878f02c62b92254c4d324010d4e311875510150bf62d885fe82c70bf40f781630f3a1e3c2ce81b51246076c46a8a6906a62b042f085170bfe21c4841854514390d4e3a985fb031e17bc1a98ac70956126c24043538bde07bc534814711b21d4c2fd818f0a1e02ec254887106a617fc56785af0a8e451c62385db08ba155a254c0bb2106215c0de9111190d122e3f49083104e21c489144818956149c85a42fd82c61e743c7859d036a248c0ed8a91030e0bf456085170bc217fc4389083143a0f2e05c90a685fb061c3c787830f3a2b948be859d05fa29a40a7873b143a02e420981bb0fce420c3f5887106a62b3c2a385a9228e04dc1668591089a2ad4235851d0916019490343538bbe42dc2f8850f156a2b1c25587e285fb1e3c3ce83691485058e3c1879d0f321e3c0ec855311aa25ac8be88d915ba2b94534895f070a0f2c56085ef0a66058c0c7875305fa151c2ed84a5095612b4563835310621a6c22e84d686a71e3c3c1879d15ca1d4c2ce8c5507f2287405f81bd188e1f9c28587e1156a447c42042fd8f1e1e745678a431476218a0b1c79d0f1e1e6456e853314d21cbc4b5838512be1e0c57288d711b616745488369191210443ef87e70fd2047c3f087fb104e058c1a8835300ca00ac17e804f09022b3c09782cd0faa2ad43d082ef21fe041c56380b309523f32240c59d0f1e1e744b58a69070a257c5488c890fce1f840b1872f08221f940c3879915ba14cc3c18ae511aa17dc0da85410bbe06e43d884e109022ad48f992228797154c3c781d912be1e74534878315ca1e6456e88d922fa25ac46a84b90e7e22ac2df857d0e6a417c0d087350b16151c3a985ed031e176c0d889d5079e0f2c341809f0ede47dc25b48ab8bc22a44644908310e248dc500473f8aa61e743c78a6903b225ac1c2895f159e22ac52145bf8ea61dc43608a1d21962b1a2abc4ad1061154e0ec879d0f321e3c2ce923924761cec0f7896b15ba2a445608a1d08262fe43f287e70fd2420c41687e1104e21c42a98557023e21041c58a428aaf2a4420985ef030e0b3455a85570e9217542ec846f03621a7c1e991bb1179155e3b8887d0d5e2b1c05f850b2245154e3c781ef0f3a2a4450e8413030e2b3c5218a3b0aad13862a086690a6617bc46c87490baa1d443a785bf08de135434d844d0c46154c35f873f158e13843d851f9a3f2135291dc7830f3a1e3c57248638252218a91cc7830f3a1e3c57285e103b21e743cc878f03de25ac56e8a91143a128c91bc5110a0e2ad4563887d0baa1f8a91ac7a90c3540b62be902ca45302241749228a34f469c3b952338c760fba918c18f23210e8e02283a287e71c5c1f94a07880a281a917c837100922de2b388b70ad148b60a38405037948ae1ae8772a45314c408652278d3e0bb415252258c7618e43565223884e1dca8f9c58b0afa47ca50fc413143d488604282ef0219487e343919b04e209f47a7443180ba10c254ec5330219257e0a0814712bd2a6601681f4952b2a5454e8a98a09b413426a521d85a20b644814a23944602ec481521ba15a1a3a90cc2d701e5281e2048a06a42f14cc0844529895614a426c504f830e413a833c0890219212e02d80ce89c7141427145e78bce212a22fc457228d01d68ab85a9026e451c0c6818b08be009403a9066893716042ed407988ae169c2248079093548562f581370355054e22d81532089282e20484051415484e1fb908d8d3e13624a4d08d10710e3629a86fe87070e0c1c4838d129122ce28388b2a423113c2cbc5970bca154a0a6c14d08e9483e2f68137036111c60458470949b)) (q (ReplayFast.packedGroup 6 0x43963288671057e4442866c1d513d12b7610391690cc12ac628890b68b6b1fa441387e70bee11b405f85b509d52666558878f0f322b724c9c999132530f62a58316839b06240e649978296072a4cac9991329264e4c98996940f1c8c73749999332272c38c89c293331c5438b89c4930f330406e8c3c8633186418c43fb940e0fec4cc83fd130d0fee1fd8403131142fe42380aea15f121c8b349938e26264a823c5fb21993f2e2278ab2940f0ffc50340d1812e06240684933926638a258ec2711d5d24ce72582691981243e499890f0fd928ee51d8ae1159a1c6452040578922015c23e4a998c6a2a623d1c7a31666295c38c8b1c941328344c5841114113bc60a7814b084d243e389890e9dbf063c1e090709d6b07bc647912f0ee12fe65fc90e5215e3d425fccec51de2099475a4809a08e2fe23eec7dd101247b2768c33d1da10c9e1938fcc9da73b7c19083371da53b7e76f832b1f9542c627b80d4974307145d050a5805618a4243855108a624d62d8866482d305e40b485909263063c1dc90708c6318c4141915e923711b485f47ed8fda246a42ec74b07be46ea3f6c9310f2e24d20dfc5f710b221743d887ed037d3f5e201844106b643fa0b0c145070a05823bcd0b10ef1280e1bd843514053b7634d86229657110c85248e58ea60fda3ffc6db02350d663ff835891c312f424284508f0f0ca41968e3c8f031e1c595907b0f321e0456c42478cde091a46ac69f09ad234646a88d111ca1e444704e0b9c163b745138791142d3b763cb878f1435382e5178a290f3a287245cc8b90859380e557850d1585375e6eb8fd71c060cf41918e0a9baf375c76e8ef5065a3b4a76ec325067e3b726ebcdd71bb60c9c6f14e039fae380c1958e1a9faf0d0419d83291fad4486899913d050a09bc66b4e17a24200dc01d8e16a243376c01c8eeaa23f18b40fa5111840e0014122510f82ae2c540e9c5d903a543fe05f8c37828e06f2411c6c1106242aa2d1c5a3104506460c881ca89bb02fc20481bb09ba30da040c5a9088e076403a8080a1970d541204b3588e6127a3c4c019003e034a3c3c787166a1e243cf8b2e966b2c9c3c58b34a0f741ec595c7850f361e7459547878f0e2b5285dc09904b51f463e880f0a17308cc1158055042542d6211819518aa27742c78ba503a5429e315848700e245642285093899e0a82842c709062541ae52d87971481413e2f784ab0a4e423203ac1d900e940be026802901ba01b236ec6270c9e122436e86629feb18ac83c8451108a1ff26ccc0e91885321e6cc8c869fa723748584fcd9f9a3b747eb832f1fa53f367e68ef5063a3fd27e6c31b06463b9a23cc4f909fa11e40674e15812202aa706c0510562081a6eccdd9065a3b9a0e7c189039d36666cc8e0d04e609d46a14e0d9b32347c13f914c9b330a0414182771a2d321e6cc8c8719b20a148a64c8784f6321a6cccecd19ce09e47784ca383e2424a1c1c3830701323e3408254966f151c2a587268aaf14742ab4b258a2e40fc2a24b158e761de20dfc5b7037d06de287846f036e2bee43882fc8f4b1d4c3b840a388861ff440188450f4a1eec22880a300d92b6e009801107620a3412c8619062d2b460148627098a2a9e243845094170d948254991851e219202ec05900ba16440b983949163090418980190c2e084a405c0db0a362abc28f8ad28fbb383470a833d1bb11a0e34182568f27061c1ff81ba8adf28743c98a1889170dec220445f88be1e2c3cb8b2488bf2b3c3be8ad085fb06f40dd856f05f906de3f4848b104e15b4274415f82c6057c28781b682bf058c0af81b7958a1e5c589415f9322061c4058163017606dc45881bb10e2167c85b815f0f2e1f720dbc99108be202c0b183ff15c2178c0db90b70be2057a0dbc3ff0822299c39d83f9017621c48418857036e15c481784e8932301e40b18a8f12971e5c552445f901601e40b1894b1322143c22f499182c62b143c58b1488bf058c505899110e242dc2cf845f0f16057a4a5caa70f162a3a2f9c94b0f2e17ca4c8c0bb030e413c4c881ba9417420c82788b113230ffc57141b7830e06dc1cf90848cf7175c33d496d8a6a47ca2aac5950aa901f62d5807c8837264420d495f8d06477a48fc50d221d035e0d980d68b3f166c28e80bb0b3d202e06d891e8a8312b4342449b8a1e11bc8b6445f9646117c57d415f959a117c559413b83de29a203cc16300f2057c3cb8ab080f3150403c81d902c604ec2f7818f0ea6126c2fd8b1312822b8405d850f101611bc43890b7164207bc2a391a9228e117454185db0e42051c2528735188d202e2048a2e827717bc0c785410ea6126c2fd880b00f207640b185e30f2e07bc4908ac514ce286c2878147083222c409d8871216e2b3224dc6c1093504ee0c785ef0a9e117c56d813b15651f76590845f15f1167e23685528a83323c4af446f8a1e22c21cdc69f0a5e1362099c18f07ea04e203cc163026625fc03c813302c6057e558879f166501e64b681ef026615040b181b503b601e43ee859f02822b844738b21145e282c237812907362c4a03cc541026625b40f787dd036a076c2cf81410bde063c3a985fb02c6151c03c85db14161294255859f028228bc58980bf037a1f9c3f487e1104e05847e6811f02bd25b6099895f82c617ca237d1a10a66063c2f7846e8fbb) (ReplayFast.packedGroup 6 0x456216cc7b71ca618bc1f68e270d0e197c16c8223042a396c72b8c3b0e8a24d465f42b780720ada3dbc3ed1c4e1c9e12e88a08cbf1a1c8ac43ed84d60a0c65f42d984ba437486d8027008e00fc16c8e6b0e4e085411083ed1cb2373474c892b1d3e474472381e10126110c327804f00de1ed410887a122fe04441a190991ced0fb61388dbf1ca6395c7278e3f090e2b440ae804f109a1ef403742d9995244f46688ccb18260854110862f199e32f466284870c9e013c0ae806f0f6e1ef4422886908a21a2c33140d18c9e2b72033c0d100ce197c1f682691876089c32f83ed04d2097442782831cb20b6472d8e4f0e8621fa16ccb85170e0b6232fc06701a2197c1118727989609c461d465f80ce034412e863d04461ecc1108c2f188221940238c4519a6313419c8c4118921d1c6178c4d0aa2472452843ed80ce034461c83ed1c6d1196020909487db089c716874707da250449c879712410fb60528abf161a1e5c58342d98c721aac124c6190c720fdc39385ed031e20d2033c0d104ba0194033884f08ca09c41348e391c6e1aa43798e3501d612241248e33093a0b62124c2691c6e09c471c825d0d521bbc71d86490d9a18ec3558619049222241f688951c790fb631487410cbd0926134825d04e238e431d86ab0c321aa43778e3b0126092444a8e3d0bda243a124c3ed17062e0441a83f70ce20e5c1d68249058638c2232c0670052034412e8e27050639642328dbf05b6396c72b83410e82447c3fc88690d521b3437986670912395216dc63905b511960338e270506396403280d104ba11940188e530d521bcc72b849d1caa121c25f80eb1249119672d80671c4e395c3a084651c9e21fe19b890d014a2922232c0d100ce389c1418e591cb6395c3a0887f0c6a245c729863b008a119423f88f1110e08448d4839504360d0c71f894f8c9e45fa48bc9171cb521fe0338e271cb60a0c72c887f21ae394c48bce5700ce0344713863500521d0424388f111121fc44228a99154e114c38c80a5128123c6332864f043638fa43fce5b04ba03440338e270506396472783370e862a643fc88691cae21fc23f848708c2394a43fc6670d9a0bc2427c84f1c4e09fc728484f84da09a471747158cca43cc037406784ba034448b884f00ce40c47298e570c7a01943d982210e2a36fc0bd8e4f1cb615440ae874512f1019e12e80d1109e18f448b903100ca334c0338e9b1d2e1ecc1108dc702f639fc0ae874510fd019e12e80d1109e245c8f3825d206201940338dcf044237143a18dcb090e1aa4379849d1b9212fc575487f92e6029447840678886024c13681e1005209740338e9304423a1c0ae8ea1042a121c724864f009e01bc3da82110f4241e4104811105760d0c73c86891d29019e221809303c200a403285510fda029443f884d044205ec4b88067001a0484523484f81a2245c4a789e50c4a190c54b8221109d2a5e0148a97042a24d41388e9f1d3224ac723864f009e1994444888f108a1eec22880a500d924d672c8e571ca638fc56884870c9e24d2427c06502f6213a4f2c25d00ca1ecc11088a502f6011c427c84f04e236fc72d8e571c9e05743a2833912a5213e0bd884f1d46474474c8dcd0aa225e24a7c06504ba43744f290db0442011c0bd8e4b129e09c48e88e851b9a39dc18f8952929f01940bd8e591b7e393c7298e4d02ba131418f894e922f2b2c48b4e4b9c9609c472b87471c9d392e74f87471d09334e3208b0184ba0b6a565c25d21ba17b40d481ab125b063c494c25d07ed245e565825d1602245c2f691c919a6479c2d3855b125224ac13884c51ca524ae74f84871d31245e496892b0f2e245a580c25d014a2c042f68cd3a37a475c3564b018b4e16a44b9806915d52b2e06891c9152f097454b87b30c7a08844274a9784e2396c72b82210e8a393a427cea320823a7a26fc4df1d0e1d1c75044df8e861d0474142d9897e2492068c25d22b2034435b863d09be1ecc023803f05b2098c6df8e53187603a438a8e5b0aa247243f647158c7a0b6a16cc0d10d6e456431e825d05b2335416dd1d30d550b6606886b709be00fc6098047199609748ac863d0f6632a42a887150fda0b6416d80ef199a2b2c3768cd3199e19243a090a48e2b1c3c31e87b323911ade35b8cbf04be32ea35bc27504c6389a26fc25d10ca4562068d15904ba392c66082691c52034426f804710c9137e12e82691c5218f43d98dc10d56474c7378e650aa217b43f680a51606291c38a8b0081a333041348e2904ba18f43d981ab0d521aac30c86731cda1c8466082691c5209744328e6f198209a4714825d0c7a1ecc8e486cd031e37040078047007e39942a887ed014a261c43f8a971ad2210c11b80d1109e137c35b8e68a2b339ac89e514d8e160c5a735ce6b04fa09c47254e6b9cb2098c735513d998233441328cbe8d4f0ffc0c386a6a13746c42314b478c6e114c84d81f295032d1c0d5455595021552899c1370b52060281fd03f14a941ae0c4898494ab294c52a8791147940fe835878f14861e7452d4a8190c2215c271473f86f21cfa53dc3cb0a2e40fa532c44106b61a4a353c38702521a9a461ca8114ca1e5c53d485d91862172891c5ef031240f40d5444780ea111c8d851118bde46e2553c62b154d002e0ca875308460f32002c00b000a0d1c18286070411))) (q (q (ReplayFast.packedGroup 6 0x45bc178909b124a1a1c28c85771996060410a81a1054514660ed904702de26d42ed81a50a3126d60ed819d0a3314643918927887628fc70c8339203524960e280f903b646dc84d8a61174213dc3b684270d820e4c29082f109ea17e44928e01052a14641178a0b124e411c0b79153147d249e21d8bf28a4305dc10e8ccb208d146628a843b0a321b943a38b270a3a24f228cd01117ea1214823817718fd145628a8af115ee058c4da45158a42146428a8926924b273c7244521924a148457349cf88762ba48238177139e320489d901c95d32d9c6008ae918113926603843b139e405a70dcfff20ee400a6f1cc772002402c83a90049bb7162c3b784f881e302940784413938e104c54f4d4d8f3a1e44584893b14b602946a64413965a104c49c4c138e721cd437c4023a36e0ef41d783730046212a539c34f147d292e3918a4a94df113c5904a6195ca1e2c3c2877f165927068db8181004643da3eec1630f3a1f2e3c789b081e3145c3e580f08e272704389875d0fb91c4e56b871315a91f7622088391076420c334922d14de29f46ec8a7e8f5f17bc26c434f8fba1ebc1a78ddb066e386a52dcaf5089e2c62193c3271da63f3252cc42114ea29843c88a7294af2afc55d878f1581292e5c08a3f947e295c52d87951481290e00c801f019d28fe5258a430f1a28fa525c79b0f222962193c327182528e651c8a4b0f2229223d7c7dd069e0cbc1998de28047005c01080230f5d391e21391fb08550f068218426877f0f041df4e3f9a8a3bcc14190209c770d944584a939cce39947348e29198212fc2418a92952f46bc68c4933952e24cc76182631d6524ce13a82691e9d1ade35b89329c030a5c1784a23832a428a2dfca23017216fa6ecc71324213736243845294130fec5044dcb805e3fd26e4c02f214d220e2f68882952700ec5494dc78052461a0b0c5a502c11aa604c86a888df14342374b4780762d1a6dfc73b1d69369e13a915e836f02ec0db4ccb8a9a332a65fc023197d0256132809489770d5425d467b8b9e19ea04fc09f24051a0e04f86829aef0b5c16988bc99f719fc8fa4cd383ae0422441c5a91105333e0cc91be999716148d548558bca215265fc02121412576044895c990f175c90a487783ae06a242ec22b02ea08b2209c1870796104c42e47cb8f961f3c841887705f90a9664382a4997b37ac1348cae854b0a942a14cb182ba01ba1f7c5ef0bda0fba654c093217d2a4e31b90f903e502561558095152532966598cb9064232c2651cf951d9a0ca46fe4c9999320acc1588ca4993333ec15c8c98970f0ca45c34c85863a38a24e0c9c113921c4c4e341bb817e10240dd4c4b8b1e315a419c72f028a20ca61dc59b09c6215c61d4c498bb206ba46ac5a7222921ee2d59046905314cc46a44e58a0a129c236887110f6215c41484e309ca0ae42204c45817e42a22a9c425221d074e212812d02ae074a285c46d0a16154a5c0cb811c020c841958dd8987721c42ba4c2f8a8646748904c139f9a304c7688ed298273f341998ed29183067c4604b87866a39c25c1c2d7088115d628385748acf16a42b34b819c02450418f83291dcd2cbe2e885cb0b212cae33c8048964b3374681826b1a6d1f463e885fe95cb2b942f98b2e95cb45ec572878f15b12bee7d087431f89161e2c38583034a067441a4acb9a721d1c6ab4aa78e8e3e9237cc69d19090ade3148487056d1aa60e290f68d4b1aa433986a50c1a18ec37c86c89533037c6094a979a2a337412f8d02948f077c328888494333b6470949ff85de1bfa46bc0890b4e235a4fec1d723452796818822c92f339f473949738296433248fc91f0f6216dc84e4971884a47324a4c7471aed24d63a387431b7124ae7b48fa1054e0aac795904b1b4d246e88b90da922f3cac6d382bd1ed124361bd8fd691e3365c470c1c501a9224e770859f85f6328a0c2c18507a111be05d859f08de2bea43fc14106ad213e85983ca9043178459244e9805e2a9a079c06908da02f428680f3112613a23e6c41921fd1ef678d8d97057a3d423dbc03d027912a62f584a88f4305cc0b285908e63252422046a78b321a9a2d9c2f51041150e2a189fb13fa1e4445e45438a8616cc45e472d80d247a42d146dd830e050448d45b393fa1e744ff45758bc217fa2a1c7971179139e026848700da43cc33344bb87520c4a1f6c6730dde056216cca19144a1e5c516411387da0b641388cbb02260b6413887271995111612e82f08227044c16c8271199d048e2d486ac82270fb416c82711976044c243812305b10bfe1a1831482270b6413883ed022600bc65d8123824609c41118c12824709c41328cc082270fb416c826504e2044c6608cbb0c9e048a089c2d904e20994660811305b209c409183ed05b209c465d4123842a32f2089c1130cbe0b64138826507da048a089c2d904e219bc13281e107da08e415e82bf0576044c091cc131982088c65d41138c5e110c02786dd110e222444782110c161e8442287bb22fe150c4708aa708a601bc036814505fe1cc434584bb0b32048c07887cb0f9e215c08984e70b6611142ba46dd809e18bc22186650cc61b743458aa71656210c426872d04221e843de917f00de01b40a282ff070a03c41a887fb0f99197e3278487005e18bc7fa90790d1645aa16cc2d91c9e0fb471386870442) (ReplayFast.packedGroup 6 0x1c180831517710c065df83490b060de42c2820106ea1744180841507fa1dcc53544218502099c5e3406b805a0cd40ae806b03e90f662f584d884c309846a143c184ba09943d98cac877b0ef41e08cff04de345a1e0c28504e23d421decd1f1eae09b47d7436fa43e466c1318f6a86db487c7d1436b86d609d413e82631d750dae1178ce704be343a117c26504ee335a0e0c4c517fd03e631c8b36804713046004021838a03e45218ba10bf2008442484ed004610b421387530f4a160c39a822f0382033c2ed8099034a243a117c1c5004610b407c80211092109c3d287350b06163c2be875307822e842768a430bf2014c0ed818f046e176c0d281a30302088418a87231bae08ba11bc5472235008e07c81c507820084424802323f605ba117ca5502c64492011c1c501f2290c0118221042a08bc2be857f06e60ef48a6422f838a03e40108ba109de1744117842b208e076a117c3c1084205be5728a610f060f62011cba1004213bc220802306a608bc1b6836f165d008e22081c501f200845d085c5078246dc2be857f03b60e4c2d585a902de08bc011884b06ca026411b8527149508de0ed909b0a7a0bac11b836b07ed08de705879d0f22150c49d8b091542296c05282371a1111060e280f903b605dc0e280f9174200840ed816b029e089c2e885c509de411c21583af1381104e1a783a917010f065d0802109de071407c88490a0602cc0b483c10ee21e9421385d103b6411c43d85a90882104c2588ab2882713545138b2d082627ec3ca82eb164d135627a887121061e4c4a543c182d22e8401084ed038a03e428185f907f202cc2be858f0b061cac1e0873b0ed6063c2ed81a50bde068c2f681db09aa0f3c179844109e613dc513893914fa48b40a387e70fd21fec3e783510e7e486227bc4f510e2420c9168797150513d63cb90b7164113560e280f90042076c5d084ed059e0fe405986a903020de422084d509e72afc5668a1b12422b542798a6689ab110470584d50f2e2c345908941150613ce2c9882089ab17742208b17165a29f45838795245a2c9c3f287e30cd21464389845d8b2a20f2220c9af06c3271c3cb89ca86a70d7c1b08b2e82d329840b4402181f207140ed81c506a6008422089b313561df44d8444180420d4c0b4816315b20f663bd8ad682d32b8c4978ad480430d4c0e280f9236e2e842fc80b3004213d436084f70ede145422083f708ba0f6448e8ad3147a202c32e8c05208e05a4531837f1ffd11761fb8ad5135e286c490851b08ba151c8d8904700f2109a22ec59b159a249484d8abf089e20845ff904714cd11062d4844115aa26bc50d8921159a146c85b8871210642a42a28a8f0842299a220c3f707b224745648ad3147a202c32e87170e46409a1ecc1630f3226b2010cba1004215ec2be91c309f100860e280f906a623448db8ba107b20fdc2208ddb09f211e43b887a508ee00842e287c5096211741b5c36b02c61f2a1b5ca8d123a26ac50b8ad707960dac279445d89aa117449244f3a3622aec6ec8ac889632b544d78a1b15c2248454785e3109d11060e2835301f22e841ec83f711a2290c8db85cf0baa175c25584b3096213cc8238e470ee246c484d80cf226e1ce439a801b0e46147c37a86f9117a11043ee859b157e26bc50d89211042299a220c91d15762b2405285131a950fde5578ab302c626921ecc3d920d90d4e5d080f9038a0d4c0ed83f720da16ac1ecc3d9096643da1fbc1c501f229841a98a43236e2e841fb858b07821cec3b58ddb0e52063c25984b12362426c06791370e46110428fc2f107ea07ec35186448883071407c8ba114c20fdc6ed84b3019e006c1e08a4323060d4c8db858b0e5246c439184b1226e212c87b909b094a063c3b587350e761ce446882cf07f202cc37a868722ca1be431e83cf07a608bc1bc8441107220ec84188530a86382c6a685190a42147c52c922d1371147e28f85e5102914863f68a790a8a270a28fc5130a2224e228ccaf90f2e2bca1fbc1c501f229841a988d114862e843b887a50baa1d3c4ed84271de213e423c8477004202643e285190dea1be431e869b0c720fdc1c9832714722954484913f0a851466178839303f60dcc10e913320721c8c0d08327147d0d4e5d080f9038a076c1a985158b56022c1ec4353838a03e40ed8ba114c21b0417884f7236e0d4c2a391b1026e16a40999047084d0d4e07c8ba109ea07148db892514c2146421080f917421b0417883f5031e07140ed86c30eda1b1427a88d1148646dc2fc909b06a6068c39186a30a4214544938a3f0dc20dec46145158e46392428a851f0876408a351d1650d46243e18a83ce8a432e842fc80f9038a234427a8a610d8a1db436186c105e2146421081db236e426c1a987230ede13dc2e0816920960fd429082231369147e487851f0f45148607c82f105461aa4117435387ea48c40c785db06a61aec0fd83cf0e4645943224519838a03e40ed8ba114c21b04178876d09ee13d48db842707261484492909b0a32273c5398723136b26d46f14a7381f20bc45d084f50bf2380414a822f1416016c0e085db17aa2f945cd8323147d273e0d281a30e4626d46f1829514e526d63918e1b0a2a1b843d18c79090a3ff2492c5ef209914665d085f9038a03e48db84f514c21db436081db084e0e4c77884f70a42)) (q (ReplayFast.packedGroup 6 0x2ef410a822105d22eb45dd802d062e332c5dc806b06360d1c2208904805b001c59f8005172208545d6804f178a00ac5aa8029052a2f1c14985d30ba2152c2a3854d079a0f3c2208315068628143fe8803108a1eec568806d178211fc3eb402b800e2cfc0028b91005a43745ba802b042a08845d68bbb178a013c32780411782121c65887b5042208241a1834721322ee2020c00511422e42016c007000a2e445e5802d042a08845d68bbb178a18a43a291d7178a193c59f804f0b0215dc5e0849f005e121c3328887111e08443dd820900de0df4522402d800a2e440168221177500b60038b3f16ea00ac0028b910a8e057410a8bad178a013c32786290e8a42945e087d708fe1c52003c00504462e42002c5470a9a00145dd802d000e05bc5ba40378c9e3832003c007179601140f68037000a2eec113802c806f03e414f4007808a097401b8bc50c5a0d040fb802d000a2eec0038bc1015e2eb41138bc5005a01043fc8869008a07b42a38bb701fa119c23f849501561ba45e140fd8c760a7a057c02d000a087c5dd40ab8c5a01c63278662800f011412e8037178a18b41a081f70fea1f643f78211005a00145dd854b0a9a154410f8bad025e001c0888a0505fe2ee2016c071176e2cfc016800517762f1431682030fee1fe43dd88690156036c057847f091201a45e18b551b8e0c145b68bc701fa0c04327814281fb1b34367853b09e22f22057c071176e2f1459f802d04061fdc3dd87ef042200145dd821b175a013c502806f068620aa055cb3f005a080c3fb87bb212e01c45db804504ba00145dd832f17860d145e483090de211fc5aa80af097202ac0488b6d01fa430a057c47f015e14f21a2c00517762cfc0168071176e18b410187f70f761fe4434832f178619241a28305178e1b3c18043458c921b54331432f89120c26036804f0287086c5d64071967e050c5e180ef005a080c3f888110ff221a43fb885f0f76011412e8b390a7e2f14374848900e2199c3ce82e682872cfc167830902862f12184cb3f005a080c3fb87bb059e01345b68b5501d201b40278bad178a2edc022825d03da2d5414f916117921b5c87e4143808a07b4182829e80e303bc016862d0dd2122402686630cce148c03680710a4a1924326864b0b4a129c0a187b110b213aa182c54708fe121c5e084cf08c10c062a585470cc6046c2438bcb217a2f02101c04504ba0c1481541f58a8e15340b7c1710f6d0116022816982de05a2022c1f5000a2eec2e885830ee201141018301178a41dc3528bc6860300145dd804503ea0bbc101c5d10b061dc42c0857705e21bbc3788227178e2f0c5e28b3f09421d6c3a0848915f108062438dca83eb2f2c07c8bc70a860a0c5aa4045976e150c13a8b54807738341a44005800a2edc0228bbd04e607b414d8542800b01145de843b000a2eb401d8bc9043a2cfc32a81e70a9615242c0857703ea19cc31186390c762f145e58bc1093e1d142438ab283eb01145de8421117a2f1c5de875f05d610745e241038dde19cc36440af82062e1201dc03b000a2eb410e8b3f178a00b43168649223e1fe4434830880d72efc21783790b0616145dc837107320d1452e404d809a038c0364045807600145d681e703da15242a3854d09622dd401b8045167e01540358bb7178a447c3fb909703ea2f2c3a28a510aa22f040208b55004a09d404789df015e0a7c25c923283eb01ac5db81ed01f22f1c13b80f903bb0a7c2a1406b808a2cfc002821d175901162588b7500760de42c2857700ca05740c0804517962f143a28952808b2d5401d80f9178e15dc25883790b0a01940c08b7502ba07b41418543053e0bac4a886db178900ee197833509aa2ef2002c3790402080c002832f063a0c046658bbd07522ee2002c30516aa080c0fa87ef04221b1c3fb8045178200ec03581dd000a0f4c2e985470a9a17040d881af007a05ac09e442d807a15242a3854d0b82231409e816b00f646ca002cbbd170a110c0d08b75045208041bc85830b0a0dcc5dc8347000a04443b487ad072e01441a4cb6d038a109a114c54b0a9a2272035c1f5008a2f0401d87f70f76425c101820106f22cfc027844100d601b45ba8b8503422cfc2428bc3088200ec0f68547177a09fc114810300421fb45b6844f1c2901163fc88690fee1eec84b820303da151c5aa8033008a10b45de827f06922cfc027844100da11fc23184b901610d265e2864f09e62f0c1a4847f22690d262e785470b820d22279c547092a118c26782a30a8510b63fb87bb16aa01143fc88690a8e10b42798b3f092a22fc5e29051099e193c5e587ff178d13ce101804f088201ac26acb75096306845c2444181ba1102022c2030082011459f8b75009e05740358dc7088303a45b68b8500422eda216cb55178610b40208045167e2dd402780eb00d510b65e187f910d2173c2a385c1178a193c89a847f0693413423141f5860a07d2101c203060b18b45e2420384061ff43f8858306f216141008375060207d60fa803316a9080e2c183790b0a08041ba8301177e0d2410186c70fde0c145028bc4860b000488f8bc486030c7435d8bb884070c045df83490b060de42c2820106ea181c2168bb9060a418c003820307fa28ca216c58306f2161410083750d750c065df83490b060de42c2820106ea152c2a682050412) (ReplayFast.packedGroup 6 0x3bbc1428ce48d8b0a041418d408d873554781827f203913ee04f83be821703340eb852d09f62344177910302151aee1388c768d5b245c3098d8d1e1a15847a746138c26365415e8f188c3b37dc7d2832d1f1d184e15382ab1b0d13ee0eb84fa894312847b58b2504d23b8a27dc0cd0a5a1ab42c684fb0956184c30e90690d5627fa356c0cd13d11aa62e383ce8d4b1a94354827304ea351a354d1451f651a9677a8ecf04f233a2351c3411f3119b689491268cbb35641968d288bcb121c2f245998ade1662314c2b1110200da2f2c04f0c9e43d215bc6290e820ada273cf790572363a22ec02f09cd0b9684782e484c309842a1427b88ba179468a827b1a6d179614282791f4511767cd8d2f04fa3fc21dec5e508b909861de865d0cda098c130466d8cba3ddc13c8d0e8cbb09ec13e82651a0914f629e8dd48c9b0ac4787464b8c421cdc012830d0e19186e30b873d236913ee29684fa8c0f044c74244b1822639621b5c36b096118061299149013a072a2fcc2631bea37fc1908df68bc709f47a645dd8bba37bc7b6832d1eb517762ee8df3063e3d8a2eec339064237b22d8c3210b2916666f88deb04fa32b22cacf591a2209f47c6459384ca35622b7c56f04c609c46fe456f995e099465b436f8f6618448f2425984b22b6c452436d86de0db22a4c91b0d5912c6258854905062c722a4ccd904d633fa29fcce904c63afa29ec27704ca378229dd1cf143114c6298853b1bee0ca47c7453b866a0c746fa45319d8645546ea452586422e5a291c27d17990966307861113da0962290c44f0a22323228fc3130482186400f82588a3709ac6fe42779be237ac13b8dd28a2b0b3c07780e3140113de71a8e81063a39d227ac5eb21010f6634f88290a66489c15087d712be0f62279c189130113563a983d089630dac7668f5704d2347a207c11f02c1066612b868304aa06642ed43c987560f248ee43fb87f62824258840f0832267a258c8ab13351286592827105063aca249c5831fa5118668983211a4111062118a2288731b3c8c5442f8c5e00d422840d38132034a210c6f10941091633882bf0489090e0148242883b10742108a16885b044c6688e5904d238e2210ca250f2a28a220ec56f0f2e1e7c51643999f0a354c1348efe86e341944bb85930b3225ea1a4c4930b590d161a791e5064d0cbe3a787510c36442218dce5f190a3972184c78f15990c162ce859316410c062c5877685ff0bb42a142b780a2193c1588adc853b16a4417429b8f2229f214cc2bd058a3cea14ac29b052343842a1428d8b362be2102c29d17f2150a0e0c54d1879008e01181c1180d0576159815c84070a442a141f78da619b4262868e83db1d8c606416f851a150a011c4bf00450576328820481fb20dc35a406b8ba22c7a016c2990a8500ae3b18b44800f0ab48bb4005800a2e440358225005600145c8814317962f145dd8745000e2edc5aa80fd1782173c2e0863d178e136c13e84c503f627da015c005172200ac035814317962f145dd874516aa03f45e0803f0b9e1704452829904322f1c26d802d098a2ee41908a488287152c2a3872481fb151c0028b910fae01ac24a90310056173c2e084d905322282035c02b000e2edc0028b910b9e152c2a385c1167e03f40ad8bc500d60a645aa8bc701d21b7c0978bc120621f5c26c852f0a621c9449e890b0fda1c5c5e5412f898a372207ec005172200ac59f8007176e2f145aa80e900d6097414c8bc70c4e1b7c07e8bc1090e2b4426288fd1132223c300866281fb00145c885cf0a8e15342e090310fae011c26c813d0a5e14c45ba88ef121604a43f6406b978a00145c88b3f0b0215dc4508bc1093e121c07e80f923ce2f2c0358b7481fb2f045aa8007176e173c2e08bc709b609f44f7406b967e00145c8806b177622845e08487000e2edc2a38551056e27c4421821704222ab45d682d120f102be2d8866280d72d545e28b3f000a2e44015837900d62dd40ae85770b0a06040038bb70a8e160407480af20621f5c45084a1053214bc2988bc70dbe23ba057c007176e2cfc0748bc5000a2e44015837900d62dd40ae85770b0a06042c08bc1093e372424384c5129a2f1c19c80f9179501ae2a3854d0b0a15dc0218041827a00ee0d08182805b152c2a685830b0a0c5c56f83148057001c0028b910ba617442a5854d00560f341e7831506ca0d5402282310ba6151c2a685c1007e04f40b581ae805700ac2a5854d062e2ef40028b910ba6151c2e08045008604f40d7816d00d62eea015c54b0a9a0c5c016834300762eec1ae8bad16aa001c5db8005172208945e28b3f01d200a4015403b96aa2ee45de80051722160c2c2837906360dcc0208219167d00b65aa854b0a9a0c5c5dc8bbd000a2e440168b3f043208945d68bbb068e0c6c2e985c1085a06c2016c54b0a9a0c5c5dc8bbd000a2e440168bad0076085c02040458ba617040d84041800e2edc0748065177a00145c885d30b822eec21c81b10a8e15342c28577008604f40c181d9120d00ee0028b910636085c5dd402d8052001c5db80e9000e01940028b910a8e16042bb802d20621f5c4509093094100b65e2864f000e2edc0278bc1090e01b43da8b85042200ea015c04f000a2e442a38a0510061eec036847f090e1f5c5e04007800a2e442a5854d000e2cfc015829316aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c42c8811503fd017642586b90d821bfc02e810503b213c4118889711a2079419784fb0bda23441ca872306aa48d2278c1e505be07ec44884fb0bda16b202ec8d10bf6079407d916f174a026427881a903de443436381fb0462170406c883100b91d4635c86c10dfe09843d888d5044a456c10c88931c160b5c3a88db11b6632846d08dad0e8e422246ac6c10d7209843d880e31125225e0fd8dbf072913ee36088d10d7a17ec27d48939336265227dc5b30f8a0cbc2a584fa85bf36fc16f48918d82234435e86b90bf616cc41887c50a96224a27dc4fb19f51ec646881e5174a43c43d1c0d518ae45ba326c64d1b1e0a9c6c4475181be0ac4679464d85561932368c0ef01d234fa367c2370e451ad62f687228a6f08ac32a90b885b33aa46bf8eef056e3bd2056c6f7015a0a947d68faf1f621b4449e90771f6619044da91c084f745a483c41f7927e13045938797166502c632886b4815b07dc15286f705b209ea001c0ad000602c221cc18923450b664ab81e511a224dc16c80750f450b664ab821704c20e543c086cf23f60b6447a898084f707dc37b84b912ae24fc21f827b1fde3fcc7f884390c4e192444b888b0cc213063ce88aa883b1d4c3a887c52212083421341f7854a10740fb4411828e104220ec6f7044a255c49f84c1087e1ec48ad91a486a700a403641f793821bdc4ab82a503ca24f41a985fb08fe23440fb86432062011c2a384470b4e10741ca91cd23f60d7c4e687c4883b24fc21f84c10e2609ec6398d2f01f6243c6d041f792ae1bdc4e08353127e10fc468893d01b60a940fb8217083a07ec46a441d83ca15ec4488b350f8a47ea1a9c9570dee0a9445389c101b6098449f843f03ee085c1a981fb0a860b4420e435391a224f40f2857b11221b3c8fd83530ea214dc482489183ca270c0218395088e1e8e0ec87230f463a4a1a9d1cd23f622441a949c3835247c40ec91fb072915ee2bd857d1373196c85548d58c82150c46a87a31371270637b8957126f24dc49f82d7083907de697827b18e63fcc7f891a51fd600a4058862f0f8e0c1c0fb498193023cec1588db48543306c076800881c7038c60d80df185109861508260898324fc21f87b11a5e3fc42608fec81c7038c0748ca09373351c13e9022927f2664569493da0f6464a49bc93f126e1e3c49e49b5a0fe1cd43b849ad93c643924cdc76912821e7449d47698f221da24cac92312421e3c48e4993a1a228724c3c8a10939139e27382ad055636d24c0c2b3057236224bbd17118d607ca4acc5ef10d90136243804c92af1b8c36c902088d311a43e1915e88d300cc23449538c06438a4a8c0df0ac1081e153820689e3195433f84f122de412c0f786ca929b278c0034931854e18b432780ab110e222410887f1040e0004815404d805e18ac02690f322e9243e014890f23fa0132318c0ab21f618c248cc287013221b2048c091123124be1438ba4924f00d407684bf213e02c248cc0e11231249601a90bf08a1246e0ba81710351246624184bf0c56459a48bc627098a42ba487c091231123d634090ba9137226c8c680b9017e246244dc8f5135202f44c547598cf2257c160825a8a7b257c44d451b8d021d6213bc53d04ee097c28d411382263a3a3ccce8f0f3238ba091c5a91142246c09148159de635141348f788ad316a440a85688e6f0bb490b441f9b32331a185c7370616107a485ce91057e3942484c79123c605a2483c1fb0ef5241685d810691fb0e4c81a905a91df162c40348c783f6150a2dac5a10b691cc616b8730918b1e444e448c398d203746cb48bf889a40da45ec671009e194415f86b5840e48bc35a47eb82da1faa455c79b0f222ca244ec1ef02d122061768a9c90f7255c227895890eb291c40241bb837602fc3dbc7b70fd1217e05e8d9c90b3178453d484f93262652425c2ef071910e63138438845f09f4117483d8c5637320cac753032913ce0eb84f2885f1314217483b8c5a369a33dc017197d188e2e4867a8b671af435c88d10c45028e01480a2882310442d9483787ea24c2419c5a5106520ae0ea91229053308c4c380e315312056384829c8f6f209c3db41bf837e1eda405c73524451cc605c87308abf14cc2af450b8b36142a3ffc79716191bee360852d0f4a304c37d47b7894e1eda3fac83123d51fb617485428fc7115c26b47dd85d204123ecc40514051f3e299908c8f6f141446347b58f122742085c2d7128d031e063810a8f631ec43cf879716151ec6582879516111e9e34f85428e2b0214177895d0e2a43a20c8c191021511c62d584708f330a0c663479385d6150a289c5131611101e203848a88b3135c26c845918391c6638c8b2c89bb129c28384dc8f071b0443a477d9506100c517477b8c1a42e23b4c7971271034e02980d28e8b1e54596473f9b2e1e9c7a8473d88462772394cc570846163c5a44195884606541e847138e2639ea392c36b03b91c564f089e48e2710fc730450b817e142c0dd4297852e150a386c4a7017e42442b88c468dd30c24564445f96d21ba43c2845f16351ba658b878b16450cbe19791a68dc303a472f46d7884a0cbc09646d38d2e3b72367c1ef0f011b2685a800a86131b243cb83088d932c843ce8ace8d8b1b1455c46c79896205a249c753032a17f42118c5709262772362caff0f2e2c0a361c6c30d8a) (ReplayFast.packedGroup 6 0x3ec46cb89771f511ad635a8e608ea33ea413a8eea856f345c67982b71941124632d849111851d163148ca08db33b143488d971f5200cc0f987c31c291b5607680df1b5d1b4633c86aa8d872e7c5e7827516bd13be27786c31f561b4463e46c381d603b463444ef9a2e1b4460d42a1854213ba348cfa9097e3eaa277cfb10daa3eb2150c6d90dce407a058c0b100b9043e6a28d05021e328214cc2a118d2345c0758faa81631b3436180090f1a18f40f281690ece0a6427788d10dfa03dc07d853301621a6427cc83113321dc2058c7450d22150c35584f904c619ac7878f79016231823a2cd4519e6341445e8c1a8d231d1478d44ef853205a436180090f1a234437e86910c7a079434f869910621d443b884ef0f8a11cc29c46918d86150c70584f98d222704131877c88ef13e46ed847721551e3636182948efb3c3c1598f788a0b2abc2828ac28ed714a47054751906226e23a2cf511f6222f4634473f91fe24043cb89028e3f16140c046c38d860a62364c5c5035d0a6614c8e0a8d87242c70546959dd23dbc1348d3a8d233c6c7a882bf1f61193638291c0883f107c73044e789ce1cfa22ecc691b2e3e6c7d48fad0e8e1172301c93d20950fbe32683ee81c71a443018694815b038c05646b581be35ba058c04f016115063b88541106119ee7b991391a7d034616580d08c9b193469f80dd1b5d193607580e5194114a632687bc86a7013c1a945199886331c0758e8a8a03171c82e42c58bde14a2004c00900b907de5d78be5068e2f6202ec1f70f3e01743a28ad480bb1e6c3c6400980ba0b1410a805d054600242f785010de20bac2a1868316a205a403589b5133625642be858f0b16027482942c98bde06c433d85d310d90b1602e82c50a320a1c00485ef0d060b2426d451980ba0b1400485ef0eaa146437885331c160a6447880d5004210e228cc4d70593190c02382eb11490b1602e8009054617bc28c86f105d6150c3a88e0b1c7e0b2416286c3229200848864519854617bc280c4d905d61a0a27dc89309f6147428688bb16221e4456144fb890a2aac2878aae89130fdc242c5190f3a1e4457a43ef98fa306c0708c2882ef1ad479a4113a03e043c6d840cf924a320a03fc3ef00fd0026089805d042a002203fd011091231ea004c11300ba01fc37886cd0446088417582ef0a8605dc80a8009202e3cd469f8fed009e189c138874701a23dcc497912f019e36ba0bbc2ef05d6088c378898702d2224c360817687df120c2428c7e822701fc02e82a305d60bbc2a1912f174a1df470580cf82d2224c36086c9017a02e444d8993117501fe1f7805d042a0bac089816905d61a0c37a82ef042a088c0f285fb133626d4468857d0b1e162c3b5807f0a02018c29c849f008e40c482c823680ff26d439a857d133601ac2fd80492292246404c80210c1e1cf42f680cf20621c7c03f8e8f1d1a3a2427d8e928227150c7058113053127066a28cf3057e34124ccc5c51891242e478802112150fbe02e82eb07de05a23becdb319420a0c6bf46c39dd24034318c2831a750b16162877d050627021f7c54316a21b0c15186830dea1b340358dbf1c160bbc4da857d0b161ce44cc85010c6214e43a8821d0426127c007801704ae21b430783ee8c630b14280853908fe1df431889c1a0420b2c6d949b58ee21e94647499b93ba323c3ba49998a860a8c8a489dd00421e623a8c7511e71263e2df898e8897112c10985d50cae1dc24c9c79d1379044e478802102252496630810f1851243e4c98a2b14521e2c518490b9216390a478c90f11e23cec15d8f78921f3dbc80782bf1e6123c616482c31e1d230e23b85388efb3bcc1658d7e8ea333cc1418ea8858b35141658ca085470a8c617429985323cec78782c51b110a663a88299057e36d23a8cf790596363a0bbcaef02ee14742868afc8d6b40641658dae89f71d043ad84fb14de2c3227dc7410eb62be2278cfab01223ea2102c4c5124901763a8805d1f5e07dc36d8fac815b230c68b405d8ea22f3c10280ad0d5e05a436086ff054a1df47d986410d6a0e3413085330d7a1b0427d805d0b8e17b4042803f0202015c2d684f103511ad610288d10d7a0a9435786c10efa3ecc32087c50d7220c45e78bd10d6a09842f7819919f644444878c570e4604dc0ed46b58d5e1b04152877d1f66081435a826091772c4c5628797161d1ad632086b509f51df67d68e0b1f5e1d043ad8b13165a2b8447888bb1f4e1df41fe81ef154923c637f838d0a662be461d8b0c9177382c44980bd11e239820bbcae715d61e3c576416782ee059c2c8420583ca07a4102424b849622ea150c6d1054126067b982a71e6924f60f7916e8ea31d4449e495784ba09523cfc79f133124f649e81f6927f3f5477683291c311e363c68ad6927b1b8c373901c926f05b40ed490f8cf604cc12d49059d1a390c2b08d6e91db1e5c47648f5877e33ea46ad0111b5a158479947eb9a7a037c6d647b1917627a23a8c0ad0ea205a415282610dfe14cc3d888970a851ec60f286c111a21af435c85fb0bde224c0fd87b10b661f14071854b19f6086409991110e521fac0ed489791260b4c7054751815a05a415286c111a21af435c81e50ea2212c130805d007e021403b910508fa1bfc08081a901ae06bc2d685c109e207ec86c825689e3234435c85fb03ca)) (q (ReplayFast.packedGroup 6 0xada058c73b2455025e004863d00fe013402d81e700ba025c449816911a20a6420f832f0dda0714058841d0c2a034a04bc05d00fe002431e804d00b605a446880970dfa14cc07d80d10d56185433a80d3a3f6084a068c1e70c7a0cbc34c80d31062071c36491ea812f05a403f81e700ba002431e88d1065e17ec026805b0ce6412c50586c10b661db491a86d701b2152c04d80970bb61c7434f88e90e4502b60b4805591a20cba026c07f015a0874056804d00fe002402e80d111a21bf44498e0b02d2139c02a8dbf0aa6034a02ac0090cf201ac2fd86fd11a21b3410f821900aa079c85c844b0ef6191c32c8657065e02c44da825d0d3e14e423f8497092a164408781c30d6a345a087c10f0fd618ac33188890fe218a40f9811281a3017402680d1001102b60268009015a017437983ef112509560c783cc815b013405688928227037c6bf410f9a82037c6d840d38d3a1a64058c1e7083a1fd2026c04d01530bbc02e40838d22306a026c0d30a860174041807f01621bf429a8533042e036c00490e10cf2013431d86aa809b002403f82170a86438433c8ecb043e1b34089804d006a1aac31c86a50e82043c44487c1108a21e404780a9107a31a413a8c50815300d412a8485089e02a212acfcb14ad013668b8ca1183601346a241138ea234f2069c07f0162087c082805d00121a6434e808311a2079c0b488310ee2075c20e40cf8a0a14442838aaa816302c42a1808300ba01fc00480cf0432438437e86790a661aac0b48dbf0ef5033e004805d010602c42a186cd01b6041c86485350466229c31e86d108ba139c27d80d3019e1d1c21f82e5021f18ac3338661090e192464140d381a634f2058c08300ba234403f81e700121a7434c80b10dfa040427c816881eb1e3c55940b180ba0024041869f04ba1b3406d81070a6a08cc453828f08ba02c421f80cf9fe634bc8b18f6481631b3406d8295020e14d4453845d05ce204c407888b0f72278c08780cf0162034c315848722ea40bc6da40d3a026458c7b840b182263dd2041c05d00fe00243768083043e041a048c02f1079020e004805d0dda01fc0b480830a6e08cc04480910a860b7c058409183de17ec00486ed00fe195446886cd03ce097434e869f0df21f14232854b01b60a5408484fd0eb227640d1808f1c2e034c173843f1b423fb46978fef01223faa069c813102227d43e080a70c51020e004807f00ba1bb404140b1a1c2020e10c810680ff01fc0b480b100ba1b0400486ef01ea020c14a80d304a9034637680d111250956058800900ba1bbc37680d100fe224a041c16903ca017400480b111a218f4197808300fe1b0447086ef04aa150c44b8e6084ab0024058805d0dde05a4360807f03ca1bb4468863d065e020c47080f5044a1c4c33988310f461a7c4498e0b14ae1b540bbc5090a2e2b0a041c0090162017437786ed01a2020a07ac05d001202c4377822d001202c402e86ef0dda13bc03f816911a21b0433981e50c7a20c419780f50f46238436c873e81eb02c402e80090dda1bbc277808380fe020c39f879b0a51020e14785290e7d01fe0b480b100ba1b0400486ef02ee01fc116829500ee03d48b780990d8e036203fc177001201fc044808301ea089443280090162017437787130c7a1bb434f828f22ba382c52b86d505e2126425f8e8880ff05a40f2805d001202c437688d10c7a0cbc0bb86c10dde04340e28b6110ca002405881690bf60174360817703ca19cc37688d10c7a20c435e87c5065e1bbc08681c516c216cc2a5869f051e382c36a807f21d240c42d3865301b2025c474407f838a425412a807f090909561fb8a570a2214120bbc0db00ba05a400480b10dda1bbc36685fb0ce6041c0448745052a0a842a182550d861d4c0cc85ef08ca1aac31c817705b213c2150c0090162017437786ed0d9a097434f856108ca0a8427e88d51c16121424186e48e8b02c402e80090dde1bb4083808310ca02c402e80090dde0a3c3b545619f5636bc80a85611e691bae2a5874f04961dca372cfad1e6e0ac46d846d99c8639841538e508dab26047d544fd8db2345a125c5fb0eda23d20aac1e902aa22e412584288233046412042a18daa0a8427e46d58daa1bac3728fac8dab3eac37390148d2331841348c508c53337c0f98d3c85431b6417388d5102627d40f98ea91dde18a46bf40d181a21b5415044fd9a2e33cc3a28d4089e3365c2788fac89f73dd41318d40893333cc1538d04892317bc8fc42f18d22345a0bbc7bd1d9503464368ca0816302c4004879f00ba05a4058800901a2026415b869d10f1034600480b10d9a05dc33c86fd045a0bc429985350202020c06d909501a209743be40d18a861aac0688eca85e305dc00480b103d219e40b488d1045a1bf4178869d0d3e20c43b884910f890bc633c854310f2027476582f101a318e406887410d490bc611686fd0d5614bc3c6885d23450ade468867903d220c43d289e68543365c0708faa8517234433c81e910621e94428417780ba0bbc00480b105160bc4058800922ca234414581690cf207a437986831c1626d427e81770afa162c418849909f5034676582a10c4a18e435282b705b23c6c7d88d9700a2034216cc27505b121b668b80e71a7d1ef615b86a48f3f0a3c3cdc63d115221e23c6c017218d1df64828f1b1d8a) (ReplayFast.packedGroup 6 0x6621e0c3c10a85147e12e851e879309741e447b984ba35da36cc6d90a85092612e824885b7097416d43ed84ba0fb23d9c25d11c91ec688885428f3f097485a479b84ba323a3ccd04f0a851e1e12e91488d070974341477da44e150a3bdc25d21b5056612e8158826704cc2a1476b8faa150a2d7c5af0a851d9691485428eb348242a1475784ba41c23a8c25d10c91d3612e91e6847f097411f474584ba44ba39fc25d21811c7612e90dc8e3309744f9471584ba1eca024c25d00911c4e43585428d130974344470d84ba42621a5c25d06951aae12e903283f307e42a142938526150a143c2870a850a261448542849f093c2a1425384ba094a34cc6990a851a7612e86aa84af097412b42e98d3a150a14fc7dd05d2089414f443587c2122a201c1d70d8d014e2018052873f0ffc21a839e8df70abc32f46918d223ac475f83211d650cd619a831f0c1d1be610889ac8193234406441b391a206ca172c8d105c9054e468815280fb234403e44b791a212da1adc8d106b511de468847682ab23440aa454191a2150220ec8d1083915ee468857a8dcb234488e42ed91a20bb2370c8d124691b4e46886d28daf234436b46d991a21be236ac8d110551b4646888228103234404044a991a212a203ac8d100e91b2646891048d77234482240d791a2035a35ac8d120791a9646888308b1323443e2419791a24162012c8d10049060e2bb85850305016646885890b0a01640cb906f004907160e28a1f136512063528b8709011a966e18dc5063a36f2292c52517362fb41958bd48a4b1a942928ba88d4b0c7419b8be08c07177430185f88d3f1a7c69c832b1a451a7e18e83371a5919b6336853112660c7418f86788c070ce419686028bf317e465246918d223db418e8f628d230cdc1958f5a8cf3374c1318caa8a0b14143cc467586da178c132827108c119661968e86845f19642f1831f045e37aa2f1c5e31a0119662b7826504e20c7c6894243890e090a329c65306d9195e1b6864b063e18a230fc61f0cae3f44196900a8caf187c19c831f1fd1194e32583211f8e35641318f8c8c973e5469482631ec119262c188c08c5315bc6f8461f9c4638241908e128c2b481438c460f8c1e374a29dc53b1d7d183e6f08271195514ee782827119d10cd629d8329066a3b641358f5a8a7714ec1358def063a37b2301d1311f1d1806784827d19d516360a48d088ac33c7c7dd82011f810fbe1f790ed1d9d064e46884370326411224cc58d11a616342b0878f11b1052e24c854280e7052c09b8c8700e6220a2c6c5610f3a1e5c473456587c21e4a2b0c8cf11c61e4446f41e78e76079c0f5842502ae0dda2aac6f30545154e1c383d5056d0a460f481e523b60a422a8c8d10426005c02d87b08a6f274c647853704a515261fc838f07f514fe21e80088a7b3b04767832d1ba90b1e6b482c71cc510365458a85089e2a1a205c40b1312283c2068a0c8817102c204918e8817268c205899e8193075c0644447826e17b40c781b0836707640d984468a6f08dc86c45298ea6063c2fd90cf1dbe0f3a224c18f00f2468a064c4f3019109ee13d86628607116c224830285cb10dc06b42d985b20b92175c52705d5146654691ef135514463868ac2835b04dc0d64509934e058c55f45058a0a0a0413f8cd08a0b32ec1428e3889fb0cac71644f5866a3b3a22bc8a10a910b3605c8a20840b2bec3a08aa6833718bc10241538a8e1cec2fd85ef0aca115c1668153033612bc27a85db0e9e225227cc4f9027113ee0b1899c89f31a7c28044f1961a272c4a08aa510b228ba277ca4d14a61c6458b44e78a7a096a26ec32706220d3a24bc52f0fc5105e24b85ac83f7183c0fd841680fb04dc22d807d20b110463a687330821007605d801c896f20c462a42c7858e390224cc0792221123e18a8326890338ac18f8e2c88bb14cc9104459956241541de444b91f21e3c47d441fa32a15520c8c57d0e6a20ba0a8c78f12d503362d3895c818f14b4066858d02a2031a066c0cd0326064220bc69d22950c0628b830085e342d4178438384be24c2117c27d045d03461c280d0843b0e0c10e42ed85da1bea20ad19f08b1100647e871487b3178426e41858eae06121e0c2ed07b108be1e0822e87ef09c4654424981f209221fac61f0c950fbe86f853e879b163c7788772837305040dc43b58a1e2ada0e2c40103890e066fe8fbb0aa23f1a1adc1e9218a21ba175c4ab05d50cbe21289ea8603178405287d085e344bc300858f13690bae36082e71bb61e92173c6c106021202172c395043a128216cc39507061282161cc2518420ca4613405380a6151215bc3ff14c90a3e3a5828f0ec90a86897899a85330fd42a1405386b6122a00ec46d0b4217dc0a3872f123e2af200dc18900360074540401b83122a043c6800f0036014c3d84167891e059a147c3b52389087646d8380838f12dc11b41c5882e10544c541138f0e39e41a08e2a821f31043708cc481a728ec52740d18e5e260a00ac9d7186a0ca400a40978252387a041c0eb193501fe60c86bb18bd01362049048801301fc04b821d0012025c02e86ef0de60344026916505de0bac2a18e0b1126020c89f80eb102a1464682802105861a52068c07f042a025e03f804d0012025c10c80d100b9025e02e8097009a01fc00480d1852a2cac34e81690c06))) (q (q (ReplayFast.packedGroup 6 0xcb475341319862313a066cf69200a09c469a4081a07e39341958e2680a7014c3ce81690262033409a818707fe0e5c81f849907a624a40408a2f00ba25fc1c385530d4e1cc41678b211126444c589850b07b22be458681530ec90206098814f026a0e5c49480530f3a05a4066818707fe06d424c8a2f00ba020444982d701721e4c0dd8b1301aa11bc24d83d91ad22be45908153161906ee3cc8471051a13c2040c79d0932076404082ff010e11741848af9161a142c2908b13023e46b443e40cd8f2e014e06688ab019a1e44514903f026a0ffc066879100a60e8453f83d3030e0e24398893b05fe1e14598823d056e25f40a086930d4e09343f287e916320194889882d104e2c4405f82d1074e0ab40dd8b0905e61f120ddc0bf0376129c24288d709d50bce2f6849902a61f3c24284a508da13aa168c73b0bf60bfc24c85b90e9247ec62386af0a0613ac28a810708da0674474815309090ade0ec814f06f61d641c9845d1106293a11ed03f026a03343c8838909320f4c15b839f12fa04fc0ec837b0102281a066c13507a60bcc11e897b056e03341688a26819b40fc09a823d12f61a9c58b85ed0d261fa441387e5105a0bcc1e982b7059e03340c383ff165a05a402e874b074e289c15582ad05ae224c279911315e62c3c23684e309d62c1c25287ce847b12640298a7d029e08f404080cd05e60dec391920a847b0bcc09a818707fe0f4c49c8731144d03361798135030e0ffc1e98a27019a07643988938819b289c0b485fb026a0e84596874b033a0694179818707fe06d481f83d312f6076c34982b70d4e036c02e87950fca1fa41678b17105a209c2a383a7047a18141559113161e0e942ed84a509d611ac23680cd09090e9609a8169036a076c81f897b0742017417983d3056e0b3c5139113161e1a9c58b81a1034a061c2ea874f0f9e20bc58385a703762bca1d0c54302690bce0298a7d207e0e1c4bd8379026a061c1ff8397036a0f4c513843f12520dec596805d0e961e4c1d083eb03b224e41e580b90fca20b41d282f3063e14c46af802d223203521f5c17f140d0e860d08137140d0dee38791a909dd04c6029813100a61e5c3ce8a82869b1e745524135869a04d43cb879d154a0d36029834d0f3a1e5c0b481ef15050d36029816903de04c614d8a7e819720d431d869c80a7032c098879d00a60a644a540cb8196014c14c903f028e10141a181b507a60bd40c386b30fca1f9c41687fb074a40ec3a4872b244504c60298299026204d65508791153d04c681f8135207e0da459640cb80a60a6481f837b07a6032c208878b0efe2a82065c053053240fc0658aa3026a2cc2065c053053240fc1bd8147080a0f4c3cb8aa905ea0e7c64487e50fce20b43fd83a1069a0a9c518405380a6032c3ce85f280a70f4c065879d207e0dec3cb80531c160b447eb8b1280a701743d9805307a6101481f86c10a5a1dc42c58807016648b4841883909160b3c37e4053a07e04c41e9889300a6382a098c0cb0f2e4872065c0cb0f2246040658929207e1e441bd840507a6017451382d100a610d47eb876910722c3c84186c1245a1e9405988ee81970fac81f8405068612641e98b31125228a40c785fb0f660b44029893b01960174098877300aa151c2f691570afa489441b845705b104c6277872305de3eda065c40707d628a416883d3207e014c49d892916620dec20280cb1fae2c42065cb2d098240fc24c86c10a5a1e946ed858b0b8612cc27f80cb0afe2c641f9897d026228da2bfc4990d760642203c3eb14520b441e9903f00a624ec59884050bee076448684350fb225f458888390b6e420c48a80b3165a130441986c108d6201a1f5ca290e6640fc1bd8147080a0f4c16884070fb220e42de9083103e0fac2fa922c830306840c04543872e24a228ac2ff021913ce29a9066896b0a5c37e441f894e2154343841e875f1c3c8d4884e80e3189c03840dd8a2a280406e8d1a84bb3ed478f82bb1ead06160c28198832718bc3d541558b2a3f1c1388d2081933d3432582711a25031e31585e4813f1264064818922ae17b406281d7086e031c2fe81b50356064c35d857f0b1e055c0e486d5013e0ebc24c80c903ae17b40c481ab0326072421b86bb036a031c06284f322ae15fc2c781570daa027c05085fd046e0bfc0aa820301831db437b409f89321aec04780db0d9a175404f84b50a8624a417f81050f3e09740ee915b04320874356860901823d3c68a8fa303fa3e7a060c2e1101e20443e487c1018118266d18da9193e07f46c640c181820004028860919e11e7e8f584288a8717b414c854308ae0bbc1b546d5893203240eb85ed031206ac0c981c905de334a2a1d2250d390ebe11b80a1075e1e6a062c18903ae10dc24c85fd0a6617bc4c285430d76031425780a1046e0ee490945438a660bbc37f818903ae261424c86d50a660bbc086803d21b21e9c3a887bd0d6d031e0eb80c6853f1e7c005425d853e150a12cc25d04b114de12e8536861f0974187452984ba14a222bc25d08ad0e6e1cd854283f707ec2a147dd920e150a27cc4f90a851f5687585428f9f1f3c2a142a184ba0a82178c25d05e11f4612e899a85930974164415582aa150a16fc25d05bd048e12e81228e6f1cdc2a147c59102150a176c2ed0a851ef612e887886df09741b7419984ba) (ReplayFast.packedGroup 6 0x193c3f787f9042221a401b866308fe0e5462c834302ba36ea076c00100be18b41018297207e0394077832b1eb234847e480ed1e4103be3168f171f2e344c7a680ed8df21fbc8af406180c20396000805d05d21264073406182d20a5c02f862d01ca01743d382e900ca03b429a889f00c21fe443487f7212e000406d86990d9a080c24c86a50ee2162432386610236439c69080930066029a076c4b500b90396046806500ba0ba434c802d052e12640d080e5021a1bb4116816900aa0f2c21286b507290396072800100ba0ba414b849901ee039c37e40e580ca0684072808d00ba0a5c08281090dda087c64c8e0a81cb017c06d80010c5a0194101803322be1fdc84b80a7012640fc0d08e4d0656396a046c00100be18b4101802d207e1a7c348803322be024c3fb9097210e000402e8499011a191c055c6d90f5205a2046c065005a0a5c02f8233007a0174000903f0d3e18b48af87f910d21b34330866308fe02340b584de813717ec391855d211603e408e83950426059417d4001800201741ff806500be0ba4055907f074a017431682970f4e00c403087f910d21c8c2ae854f05d21b3424c86ed01362d1c333874702d23e7c448821f0939026e24c809a8157422c02e84990db21c1c00083ff00ca1e9c01882e90d3200b481f87230aba0e9437681691c162244368849d0112087c44982d70342295c0bb84f6800f0fc4003409b88fe22440b44001805a0a5c115805d07fe0194016805f052e08b4174907f08161c8c0a687a7006203e40b883950fe6153c14b82030002017436684990342230435d809b02d247ac084878d08fe02ac5a38e44800318b4443888904221fc40f9915f2056018467a8d090002193c103406183e6457c68c405f81ca01743668203052e40fc02f806101de0cac7c58fc51aae402407690270dda40a48b180e9043e3242076c05f207e03bc1958d57052e3f141018f8b00ba0ba4366849901da458c073902881df017c02e82e904060a5c24c8fe71a4e3e4c7af86350066024c81587ef13c6001c7f280e78dc205a2030c31d066e3f9a02fc06500ba1e9c1018297207e00c402f80e7063a349c7ed8f931ebe018404981f30dda1fbc4a68fe481cf3e847fc8d351ed207cc04980ef0fde3ffc4f186ed000e401a030cfdd1a4e3f6c0778f9280bf03e4072806500ba080c24c80e701fa018402f820f0db21c142c8814d8aba1c8a07ec0e500ba0ba40b480fd023b12641ae805481fb422c10940e78bfa17ec2e585cd172a0f4420d8bfc81cb0394032805d0f4e080c14b903f01ce3e4c68e8f5506563f140188fb90c6e12fc23440e781ca019402e87a7207e039c7928cf706563d1c01880ef1e7d039e072806500ba0ba43d386cd040640fc07380ed01de03f415382e11026203c4fa89e3080d03f67af832b074103be07684bf07e607ca001d0970005039e1018d0d054e382a072c05d04060a5c0738d1d01ca33da073c05d0d9a080c14b80e71f7e3c747aa86ed01263f0c15f86510ce20914487880d0ece03f2073c05d0406039c7a18f110dda3d141568e0a81cf017410180e59c160a9c1598f830dda3e22070cde706523c8a041c483010503761948d12810718ac493406580ca0fac02e82e9005a0a5c845907f0e46441c0ea8083025a05a2041c395217101f60ca816880cb017403283eb112a1c14174907f23d605a2032c16900ba102c1f5872305d241fc14c870f0f4e0a5c34383d300fa067411b808301c2019406e805301ca058c2848969151e286c57085e1051d0396029903f15aa259c5468519071616940a0880881bb037407287970f3a272a072c7cb135d03860ed88950e0a041c311877081bb26ac46289c6810700b402e840b07d61c8c174907f00fa067411b88950e0a422c07c8297093240fc8a381d9023a039422d814d004a026c2598167010606ec225805302c62482041c08301ba005407380e1182d039602e807d07d61c8c20582e920fe067411b908b0f4e1a6424c91b100221b440e840dd81ca0372041c2c3140203bc041407d87d6017439182e920fe0a643d38499229e062c03e83cd1105062e016903f09020e5402e83eb0e46453c0c6818b112a1c14016840b05d241fc84587a70d320a5c24c903f00aa1b44058835f045a0c0c364917908ca224c11e8a9301ce0bca205c5fb02d108f611e8d6287d7017424c802d02d21ea436c903f1702080c08983eb032a22bc0ea839502ae1094106861a87d700b481f805d093205a417486e1052e2e04205841d086a0d7481f8113170208b41f586fc886b126402a441d884e0fec1bd440b89320174174869902d21a9437087a4873f14f41cf8df5065637fa1cfc3290d450dee1cf837a838b07142054411a30a40aa089c113232e373a203c95322bd101674384fd1ce10ffe382889487e71f0c00143b3876620921f5c1750202076a1ecc4990d4a41fc3b843cb8d4a10743b843a79d923e441948dfa874b1dc40b443a19efa45cc7c543778e760dda1cfc39f1dfa0cb476a439f86820ca47ec437b9c0a37741958e1c85a30b447808ed7065a377a168c2d11fc60ca471042ff9c6a39d41958e9c85e7399c66680df1ae90b4619583411c0d0ade3cb89ba851b26f40298ac2849b26dc0298aba847b356c1948d6a837723dc029891c82a715a4391414fa0c20e5209acead1ba2)) (q (ReplayFast.packedGroup 6 0x2d6a133cb7f18220cb45ef425998062dec1968bda84af16042bb849f0a9a151c021808b027909162c085770489066e049819a848b088c24f423d848a3adc13f823c846708cc36142438c0617742fc824304c63e6418f8fa48487180c1218d388493068435b42458d2a09b411e42438c06329418f8d2c847b1a54683826719c10196032869f19b908ce5ab8273169d08be1058117045b0c9c81f422b99aa32ec1958cc280c30184202420f9bae40fa106c3df1221082e1a7903e840f0b344c680bd1379080e77d8d4904fe4032031c0630b7e23ea100cff104e234ba012c5850b02153401241fb9aa609b47c241f58fa20a843b9873f0b06333a0f9c683077e079a0f8c1f11aae1d0c69a41f18e822b2a0f6c5550529079e341879b0582094a0e8c1ef0439072e39a89d5032106f60c489fc835b129c2838409017e00dc0de82fd0ae225520d5c43b0011067e43a820a832b153c30a418b8f2607ea0b9c7930fb90076286801c82cf1e74484416583ae0b920aec1e70dad05661248000815f1c2c057414d84b205ba091c5ed0359047616d80008237076404341118e6a1baa084c4770dc903f62d5840081cb02fc3db891481c71714354406381b6018c4c740c987ca0f9c52040638b7e26fa012c0630049031e3b686fc815f0f1428d407d8ba2173c03e81ed17e902ae1a284dd061a0c9a013cbdf063e2dfa007c0270e4e1c8c06487270e3a1c8c8cc85790bda451c320907f23a647048e58b37015e009c1bc877b007e0044007903f03ca47541e4865701560b6c494818f061612a408d914e815f02bc06340c9a28e0872063c687004e40fc38e8641239608ba057c77b0022474c12b40278ef600448e9825723821c24013406da0f2201443488030f76193c027862b090e080433191e100d9026e78f8fc10ac20294121407d981630242ed402781fa085c03e877b007e009c39380c7013603240a480e304e2180431784c51eaa317432784e90db6121c05740e380fa1c9c04d81490886078c07e82170ef600fc013903f0e3a18a47ab8c6d1e3e3f040888093090e013c327862b01ca1eb405182f920f208ec3e940c7818e09f413180e301d23192063c1090dc6031a084cd0f183e353c67c8d55054e121c315864f0dce09ea063c2650c0216346868c150cbe1ee406340fd80fa0db432081e501fa24a41d591d3096d03f603e877b00220db43c0873f0ded03e65ae852317d503be2bb871e80fb01f40778641021101f649680fd034a4704187870701f21a8432089f901561dec01f8011001e1ef4494807d0237076c06c90c881fb190407e81098bde2c0207ec92d0e3a06aa077c1230e4503b613286010b1a341c68686fb1829038e13181491f0e3c4c0718c6481cb1dec01f8727013631b47dd8f1f1f82013c502862b090e028a071c6e7018d02ae8e9815881371dec01f8c170e3a32bc01380110e4e3464221903f1a3e18bc8e086190e021c2468981e3063e044468a82171a3a33b404d804f0c9e095c67f866f0472228a04dc2250e4e305c32f8d18811b2a3c5468163133d020e071800380062262040c081066e0c745f1408197560c845cc40658d3e0202030c32717020684032806100ca0c9c5c081a11c7901961938b8103420cdc18e8e7880c30c84715405b97de0cac5ce4037a10621c43f488270aea15b445940018002017417484990159006600f801901b2075c3c4402d82ae0462000c001075200b424c805d05d21a64352803709761c2c8f58355084e04641d98617219617ec3d386d121de06940e5878924420e5201bc001075238ec02d402d805a00041d4842906aa0a5c018c365045500060b4802d040601740008061006e0ba434c803100c9020666d832119d1019681f83d90d22382c1568edb1dca0c84783403182d200b402e800100c2019417487a709321bb43708031034232ec71a8e37010638ca01bc0370002080c016808d010217f42fd85cb0b9a2e541e8841b1745023603080370002019402e86cd040600b424c854b000a07d459e8b4f0db203a432a9163174d020601b806500ba0ba4040849902d201543d4835d0db202341ca4081813602040b4409b80ba0ba483f83ff074902360b2817303e1020601b805d00ca0ba434c84990d4a026c3704061852e00040168065034238a202fc6a50f4900de14c8065006e068402f81cd02d1017e02f803700c210ac2fd8065034e067c0d0805b005a0a5c11681f50002017417487a70406382c0558eaf1d4a020415982b11d7e3af40468d7a8157068471482a71c49023683f88dc80c30ddc0b4405f80b600dc02e82e909320d7c056405b805a0a5c115403780ca00b414b822b000f0e540b8822c800300b414b8007045a0234032803702da001c03082970002016c01ec8291125000601b808d072601940b9816d02ca00040b4903f0bf619dc5c6832b171d00de046800100ba12641ca820d0155001e046821f011a01940b8803d00c2017c02e86cd040640fc076803706560394003864f01de34ac680867107060d6423f8c59193903be327862d107625443f787f9042221a41ca8663068611fc0ae8c591b3d001e7938f0b000e33ba01bc05f01da023403280610002017417487a70d9a080c24c80e7006e3c5467e8f4b000f024c003883a806f05c401e862d006e07cc8af8d511a22227c23f8382806f) (ReplayFast.packedGroup 6 0x38611c805080eb38440f782d1046624fc1ca83a700ea08e413b83291dfe099475c4075893204743918e0b00ea0b4c44940158ece1b34119893f05a238440c18227002a08e410d823501c108e624c83ab18aa01542be80410e4508d67ae8fdf117a0fb47f041839dae1d4c119893f05a212641d386ff04be047434d818307563d72119c2331c0e0cec76b4233864a0c8c6ef40e181c23aaa117c22f06720c7c7cc422f9bfe0c846fa420d86da194c23082650b62178a104c2091a5a0c7c69c420986720cb469142039f8e37f41968f94813731b412e809a84031c9c007903f03c608042b782650cba353c6ac83a900720ce46a4836d0552089460f821719f201b46aa4201801e078c393903f1a1e1654656832d067234041b683a9044a085c07641e3a07e098c13e81e283ef0d0465e41df84ea097c1a08cac80a30e640ef828300a10116243864f008a19920f1cf8d03c637c40d084b083c71c9c7bf863306723dac1128c65006a085c1108f871e263d5c243864f00da011416a866283c334441358d5883bf338c6a9826b1a1503ee07d839080971c8c025914682270694089418587560ec41db8184839f0fe458a83fa833f08f434a40af815e176a0cdc5b30ded064e01b87cc830727743b986730d49045609b81a880b3016408a881680b31d4c211881700b2073a0c0c163136105ae0ed8606828710cc0044125845e123c81f40ef811a0f7c066c9b115c2058c56b40a589f62a0a03fc0a500fe083449140a587ae0f944898a9b0a1e2a82051c3d707ca232a01dd03f07c200ea050c20301420a141408ce0814318c477440918b1e0604816407f9c0614743ef407d8f661dd2028ceb904e2338a014c4a1019a0db4014822300fd00a6014836d0942014403e8271042a3c3203ec21519e10146014807d005e110c31384a103be193c027865f0092253c1a180911a0609bc33782bb047234bc698903f0d1201446914091805201f424380450db601c203ec36d094201f413882851ece09cc7b2407d86da12846998d0304e609bc1004049900a21a43fe8845090e13a4345807080530db42508f6b1a6e078413680931fe240fc111827300fe3fec2438029088618ac024900b0e3a08547098f2d009e01f43fe80a3108a0494048407d809e193c0f0894f20f20d0c11d870d1fa2014617b82f9114501261368ff104e63fec3158487207e110c0f082151e5a193c02286650e2e1c4404888430422182c11d9078808b121c444888f108a1eec27480a506a50106308905e80770f9c1ed402b8eee1e94213402784661b0c13c827f1725009647988ed11d5008e33f86f6800b03e42a387d7004e001402e85470b9e170426d86c5004617442c186f10049008e0118b6316ce12f45b2402780ba00142a385d10b061bbc012c77108bd00162e88583000a017437783a4800b08840f2854b0a8e15342c18585000a00ec021813d23ca0c54013802b02d6009410a83bb06e900962e985d10b9e09541b280210142009201dc045000a08842a5854d0b0616141148315042a0dd2015c2210446060a013c2210b0a15dc111803a800b08840158beb17be001481f8293004e0c8438e8c10800b00ac5ef85c10ba62fdc0208005036208545d980ef04422fac1a3828703c6151c07c87d71802110c38e82670c661c0c03e839721aa207440d8801110a0144335804916dd03be3278c0880a32ecc028820880fb1c0c1a387450f0e303c5b78651059601440cf866b12ad01065fb8bdf04422fac2a380f90fae30042e785c109b6174c2e88235073a0f3c21d840c8057085411085470a9a16142bb80ef0086088c02082230b9e17042a380f90fae136c2e985d1048e0a1c00283cf028600ac5b18b5f16b609141ce8a94805717442e98287079e00142c1858504420dcc2e785c10a8e03e43eb84db005601f45f8828f17cd01f62c1858506e600d4262819303ee29d2015c5d10ba60a1c1e7854701f21f5c1108005033600ac12b85c10ba6121c03e424781de160c2c2822106e6173c2e0854701f21f5c26d827b052e0a8438e8347048e0a145f88bfb098a0c8451a42478a8e03e43eb8b63048a29d42278a708327024c35887bf0f8e278c183824703260e743b18be081df088c2e785c10a8e03e43eb84db044203bc2c1858506e6151c07c87d7207e0ab45f38b5d16862de45f484c5090e04a44b742ad855a0df416082bf16b50b0618f834716e50afe2a380f90fae2f6c5a08bdd098a121c4b742ad8a8e03e43eb82ad057e04a418f887b17b50afe2a380f90fae2dec5be8b3b098a121c53642ad8a8e03e43eb8b63169a04a443d42a196ba0a145f2429797b20a145ad427b975e0a145a942738e4e0a4a133cb6b050a304207cc0f90a8e40c439385cf0b820e6c02e425994d20e144b5402b80562d2a0cdc25917e2066c5af42598b0616141b9826704e61d8c147825916b609ec5a9428f97b62ec413dc39d068e297a139cc0304b22daa133cb5d17ce096601a84c507ee10ba12bcc030ec62fc2122cb5f0ec62daa07cc24504ae0a5c01f82590ef61d44112903f01f20a3c13d8b4d06722daa12cc25708fe152c2a685c1054240fc0a1800102de00143b5831704b209cc0cd8266854317042e9825703610a5e2bb8581093d0a3e07c8b7f0672304213dc68704fa03e45bb833917a509ce5a68b6b065a)))) (q (q (q (ReplayFast.packedGroup 6 0x6ea018c0310002001c02e879303b9013e0e88168806300c4003903f0e4a24cc02d866d2216013a02dc00700620922027c3ef047a077c19c8678806300c40278929000e05a40f782d8809f001c01884a1207e013c0d081a50422054c11c404f800e10b2018c05d0dde00c40b480338c7217ec0ac83d880631bbc1778929000e126481f81690f4a277439a87390752104c36980310342019a018c065207d005e04a82ab05c5001e02d829900ba016c0b780010512001c2a385ed02d217ec027811d018205a402d8001000e151c14485fb0bda05bc018804f023a1d3c04e80af0132023c2a78499207e015400b86251c1601840d0829d105e076c37f80db020201d401980b10222044c06e8559073e0ad40bf4113806a0fa442380a68223328c15a8d8281bb360415a8ec681630dec77d8ef918a618fc48b8ef680eb053c06e82b519c234941948cb480c3016c02780990512382c0308cc919820ad464a406180b600c40b4804f011e0264144816f09320154705862500c202c415a82af1aca01d46b140b1858e38a403ac21f105200ca030ce631ae238c406f80338066104200bc18913d6139c1ca80170022007c0ab835a8063001c2a3805b00020a2437b8031081601d2018c05b0512000437b89d9013a001c2f685470b9602bc0b4805b0512000437b80070bda151c4af81110496066c018882f23aa05ca018c05b051205bc0d0903f0636016c70581a112be0004144816f0dee001c2f68547049645bc81f8979056a35b46b5831d1ac5001e02d816f207e1c8c01880610062016c391816f00020a2481f804f002e0264058839512e61bdc20e88ad000d02c605885d10b8a016c0b4804f0132093c39180310bf6382c0b7800105121cec0e981350306044c1ae8363015a1ddc36083930dfe436432281f70692076c425859e8227044c6c582b3055e36ec3b68db683071c8c02d816f051240fc1cf81a11cdd044e15c82b505623cf43b68f4a8163016c0b4804f013200c4705872312be0a240c181d3016204d40898bd316e20ac45da41138e46016c0b485fb02de0004144903f1182044c08e4183809e02642fd895f00b605bc81f839512e6488c324841c809f016c0008289030900c602d81690bf6000414481c1009e02bc2e280310306007c0c2c9d90ded060e8c190cb0ee500c602d81c102d217ec02780af0b8a05bc00082890dee276400f8241230600c43b9404f813a013a057c95f015e139c2ed874f0e25037665780dd19b1053e64b8c930652327209aca3b00a6213a02dc92900b624a41db83b90d0605a42fd86ce80b70ec40a7903f00b604d411d405b834e016c0b783b90756060a0a7c05b02de0ee41d5814f034e060e0b485fb030631520a7c05b044a04d41d5816903de053c62a413580b605bc1dc83ab02d217ec62a8583034a061202dc89d026a016c14c425f8cfe12da056c499015a017209ac299072a097c1d883ab207e05a403e82df1c16001c09a425f87720ec41d5903f044e46a44f5823300ba05a417785fb00fa315444986830de2160c46080c305a104d61bd839f055e04d20cdc499033508fe0b488c70932015402e419f847e067a12ec57d20f9008e011826083f719ec0fd828504de342a115c22b204904d609a825d06820ca4794425d9bd20cac6f2420984120bfa0a4c5ff10e221cc42b866904ae052461d8819142202fc4d24257951226a44b284a3142909565638ac115ae30ec55a410b82160092123c01108c5091634d8054829b0154222408191920f7c46c4049801e40fc040814d001e40fc1b680490b3108f611e8339066e375211ec4f51bfd05260a489628303060456b423b847608f46e7831f1cf108f619083391b8508d61538d6483ef00048d6811d04b502be0e080ae80b740fc1d8805b0469077e0ef81f6846b40fc1dc83b10d062e0429288c084573e041388d50808b18ac0224209845603ac61f8c39065631320f1c36b0b3200e4101417f9aba35f41968d8482ef05dc55d40cb89a2032a0a4c6c518ea2b02098c7370f8a17ac2af917881db1c3c8d48232818704c40758d2d19720ca4674409b872605fa039c9af0f1e26aa036c1d5031201cc11b404f8186096a024c339046900e61a18727044a0d5410b803900da013c13881490c023d540248c5c809f33b468e8d19182e01260278049140901b613e80ec80731c9c04d81e30412343c6aa8d4f183e33e4154803900d9080e2cc903f047a080c0f1865c847b1664122827104ca08f2122c595065a178a106c20d0ca5026e68f809b1f7508f66898d21065a32ba108c21103c1083633a8029041a0c8413e8154847739c432c8dc4829b0ec40a640039bfa37e46578deb0cde000a11cc3352255045e08b83a923061dca001c62f098a000c34740619702068403041e18a76078413482831f1908d62ca815503c6164a108c337042108ce1d78053147505464b4815112cd08be4b380531285084619c860e84133dec6a482651a0d060e2c18184826304c46188c71068230ca08ed07303b904661b381188103187c037827d00e308bc30e406f8412329202dc08100b62f5a017c6270dbe193c027802f090e01c44438889111e084442287bb22fe1144229806f028a130c61540e186c21e7446240758bda33ea00ac0e100ea0052070c233127e0b4424c80e1023a0fb434b869b00bd) (ReplayFast.packedGroup 6 0x5a42fd8015000a190483f864d0e4608dc3b8809f0c4600f2016c01b002600340b480170312382c0e685fb053200540028007093200fc37f86f70d7a1b042a8802d0062190483f8723044a23a4036809f043a224c3098f4f1b1a037c681402d805a09044f480f70f1100c600a8013000a12640b480290ded006e00981690532003400b81cd20d60c4400d87230f52004c0b48005002a231c0cd4029918e1b8200dc017018a224c006906b0bde05a40e68005092e04dc1ca821d0036043a00bc00d002a001400380330bda005c3aa80291126382c06a8030805300cc2f68013002e1d540068130802f00cc0098169001a0a6400a8005000e005c22691470dfe1bdc70585030d5e1b04014853511262124018c05b105208640184029805200e428c8044807300a452b85e104ae095461d80f4802f05a400680050dfe1bdc36080171126212402d9143105212546b94017802605a400286f70d821abc7058029006617ec00686cd002a036c1c688a700723a6c320907f002e3a62022c28d045e26ac55786dd1519005e00280071ca6399400b82a71ae63914474818d0ae500e600a88a7005209543ad8e988067004c00a88c7002602b439181690bf60a6400284990dfe1bdc0cd86bd0d821b843b7876d084e152c08c83551c7600cc0098169000a1bdc37f800d002a001c24c81f920ae08c4042807b1092450c0cb884107e900ce002823100ae105c2c8402980a60382012cf2f1f4a0a9c7b6400d8342004c14c8005002a40fc37f86f70a061abc0b48e0b0d8200342a78723004a0dc401c802911260e3429981d70fae1224019813508b2113c04b822e8053068406d802903b500e60b48015093203ec463805480531c8c0b48299000a001c81f81d3072a0874014803900e23d3c4588612807302f416b80df03e22b12014c723000a36546d582d71475009600a8005000e07640ea88931092016c0768d9b194e364401482a70432362a006c0050dee004c0b486c10d7a17ec70586af0dfe06940ce81a10532005401286e90a8e064402c85db00c200342b383cd00c5003600980050dfe1bdc3578e0b02d21b040128299001a06840d286bd0dd20164096808d0322140c0a8804903b5003600a81a1034a001437f80130dee1abc70581690d820094374819d0bf6151c35e80590bb601840c8877300960a643668007207e013c0a8821d125601440eb899501f6070c03182dd0072011429c81270242110c31584b908aa21343e38065017a02d446680b70019019664f8da90d623632031c547008e15642648591091a22da030c56b0992472202cc01509321d3c2c491c123b101460278169034a06840c8801503b6488c299874f23824722027c169034a06840c8801503aa159c8d492230c8641fa025c013000a1bfc37b86af1c1605a436080250532005402581d50726109c11f404b800a1bdc00981690d821af470586af0dfe140c14c8015093205441ca88c70e7616240ae81db011a01261c6853304aa295c2f48073030e128c288402582d2005402980e103aa00941ca88c702b9009602980e103ae224c16b81d50532001481f8049004a1e743cb8b1312fe2a9405e838707fa365407d8f9c804b014c07081d711260b5c0ea8169000a005400383d3009619048e580ad02ba0fe407d821d170600946ca8f8f1e9e20e415e80bd225a207c0688a7680970b5c02980e103aa06840028205107e25ec58780f30909012600287230612081458b4045800a001c7b38f9f0556368a020c4c50d6218bc337921a807300140038df71bde383c6598e131ac20aac0fe4025800a40fc012810b12c2256c4a3897505ea02f46c94033a07e1b1412685df0292014c15b402981d2037c6164013800a0054003800f002600cc01481a103c60e52014c005005100ce0098033002a1c9c8a38005001e001c8ac816d0406078c1a5820104660552019c005002a004c37b8499031207544f58997223200cc02187150d56069c30686cb00b224a2019c015000a003c0038599040600e43444029800e4562009c169000a005402487b3000a00540078007207e083400a811706dd001605480150526088c0038499207e111410a822102d21ecc002874d0ea218f43778013029a00cc3b8857b1252460c21183ad012201bc0ed898500cd00160b48015052608842228223000e24a400286f10e7a1e942be8091009e05aa002c1690bf6005414987b31252063c22286f50d721b0402081ef044208541398223000e00a426b821d235200142e18623092604d402d822b126a30b46538d8b008a36e2002c015000a088c46085db034a05ea020c01504e60a4c3bd87230022135c0e3401582d20054020879300b9010600a8001000e1c92018cd69046a359a00ac7b3009617ec0188007093240fc494805d031e07bc1ca801521161c8c8e985470bda16a4036856903224664020915122ae13543b880cb0da205d4470889300b61c940a782c30de203ac0284015806224a40f7839500c6108c07683a900ba012c81f806100ca089c17786f31126030c00a4065806224a40f7839500c6108c076800707dd018e018892903de0e5402e800700fa27ac36086bd01da018408183ee80c3001c0f0404b834200c4003903f0f6624a402e81ef0d8e045c1ca80ed009605c41f781e105de1bcc104889280b7226c0318797040e)) (q (ReplayFast.packedGroup 6 0x5e0b48005207e0f541f18016802b001481f83d507c605a400a801783de059c552401582d200b4002903f07c20e540bc816d03b20754449801720be17b43b58014802f01740168005207e0f84391803500ca14bc3d380170fae016201ac0e1000a0f8c02e80350f3a0c140528b0d104228ba01ac3e316122c640ca800d220202ea016c04b000a017481f83e1015a024401a802d0f26397a01ac16901520e3a016c04b000a017481f83d507c60f84048835500a239741918e29044a008c01680350096227485d4051800a01742b2903e806b059c01a8aa48097001402e903f07c21e4c048804b015a397c734849907c60f544638b8917160e54112802d004601443a08e6f00c302bc391405180ba00bc09b81690d4a2a943d287a118ae1ec423d80fd2161012e002805d207e0f8404887931c520cf419d83231cde37048698e5c807b017407386f6806b027c030402d820a00f2013c0030f3100265488c451439001e3c986fe8007002400185cd0a02140c39380070095002600980030e4e06240c7800908560302009c013000600140c7807e8027009c00185d9005a18ec34b86a5002500b601380030bb217342e985c70a021bc43ba81f3006a190c2a04027800617642eb85cd0ba6171c01386970d721a140f380270d2e1ae400185d90bae1a142e685d30b8e0f0c1df802c804f000c01387270089009e2ec85cd0ba6171c0cc40038e4e000c03580270dde0142035c06b000a05a43a9807f81460202035c003099e18ec393806b0dde0bbc265869702d21d3c3a9858905160424352804b000a01fc390847318c6196c10d80b480d701c437e806b02d1000e393800280d71db402a4003806a1a0c3d78059000614bc26683a30061014620584d100d605a2013c05100b2009c26840c38a8e03e43eb400385de000a025c0c3009503767408ff70042369206dc48501b62acc3c78ab481b7121455740d783b20432068c1ef00760012062c1770a2e0ed2020c0c507ba2a340208a8680d32a2c1ee8ace80471a64011404d836a036c0268a2901722c24550897d00ba04cc3d8816d0f3204dc06a8723149a36aa026c069145202e4026400d801a0f8c1ea8aa1031e0342006c4b907c6035c1c480dd15ea00344be843d02821cb405c8a2881bb0f8c3ce80d7965a25fc57c85e1070e21fa068c05316322cb457a8195016e059c1de8a2914fe218405c9083186d032e0da816303b62be40298041164102ee06d8b11087a02ec06a8d9a812b047c06583e3005e02540ec80d1128a25f40b1897e81a3047c04a802f02522c644e281631641032e1f085ed0ed60f8c1ea8031031226840178aa102c62a92062c0c51521002e39e842304be002a062c96b15ae26c40c381b8815317142ec80328083116419f8520805b01040168753015100060008490818700040f640c18002067a011c001004502de0008142816b000409240278002009a058c00103f502be0008114815b00040d540ab8002246a054c00103e9029e00080aa814300040de409f8002038a04cc0010271025e00083c0812b000443b409380021df2048c0010a7d023e000852880fb0004223407b800206ca03ac001089101c6000829080df00040b2406d8002048a033c0010315019600084f880c700043ea40618002443202fc00104c1016e000844080170004005405980020a9202bc0010b5d014e000920e80a300045ac404f8002468a025c001227d012600080d6808b000414a40418002216a01cc00103fd00d600082a2806700040d74031800206c2017c001035100b600083c6805325246b6401b800210e200bc0010b7604e200ac74f1015004e3778770801f000414f40098002050c0e2400380020a8c00480a100061d1412987870f3602740b48779039d000e0008009001e0a8c3418b5100260f141e181690ee6160c00185da8027000486781688013000400782a30026094c1dd80170011004e000800f16a20a8c009801500361c64004401b813a0e4c29b4015913a004e000801f0546004c00a80010546255c004800f002f05a422089370002141200ac0010546003c340867f04a210a42138001054602745a8806b05e2068c3ab401387760c644ab400f80020a8c107820b001e0eec1aa851e801f000415182a516a2001c0b491f10d0608dc164820b044e07a43b9857d0b1605343e886450e7e1084123400d8a262bd2004c0010459001e2e385d3031e079a001c0010005001600080088007068c282400180ba05a400a800300021d4401f8005001e18f43a68007093240fc02a892903de0ea412186e1042e1e9402f857b072a163c2c3817c8007001437b8013001a005c00d802d006205a470581cd0bf600543668005000e126435e86b90d8200a406d809f021a14d421b81052062140c23e88ad0c4600cc05685890d4a1b841fc8229039223042c882310b5a0de40ad802f00063d547ab8c5d19fe04bc7a94003800e0014001903f006a13bc51d83090f2e1c6c1c08a9702561a3404990ad014d00d67de8fc71a4200d4020402f802a40c401c802f054e3d2467e8f411e8e04bc62d403987a613bc51d8309090a1e5c3ce8b13161a139485b402f800e40fc7c08f8d1e2a319c0178f8a8067004c46380148053004c0b486c1001a005c00d802d0062073414c8015000a126444988290f12090401440318312) (ReplayFast.packedGroup 6 0x354276823680270034705816900ba004c0118015003e184430b86210c321d3c39a87a90da21dc4001816918de06242fd903f00921c8c5488ae114d22b1c03788e905ea0dfc42f8892803f000c0b4801518de0174008802302e60034001903f00921c845488ae114d20bd47e7401582d201740018011004600542128013001a382c81f804911620904188908506262b84534801f014e472430c837f04b628ec012401583d60052011c73d0e52016c62b84030d821e248c14013802205a402e80a10f32008c211805b0026315a011c01100ba1e9c02c81890132010c02f80710bde05a44af805709b60e6c0ae84670ac60c4401e401182d20014008800f007500460028169001a382c003805d0022000400b8019005a00ec00ec04d017e001c0b481ef0066064c53340118022003402680071126382c16980b902d2001406a8d6902c603bc0af8ac503de005c01b854514cd0046006804d000e224c70582d3017205a402e86c12202036c2cd8301002e002e01384ab0a4e284c23c4007800e00340248ad6800f0034003816903de017400188cf009a003c0b9800a800f05a402e8e0b03de1d4c00185fb002200d420c8147000e0bbc0068ad500321cbc01187cd00621abc35e85b501b60004044884b21d225b44338231008e48cc77084750425001e006816903de004401a8e0b112615143f288530172051c00287610ebe06d43a9800315aa00ac06a8023003a036c01481db0116001c00b80c5094e311c45f84c680572b540b481ef002200d402e8e0b112615143f387e10fca19a4002875d036a1b04175802b002e15f401f8ac902d207bc02e86c100561cd42be804f00fa076a027c5ed015e20bc2078150807f37642cb80db089a14aa018c16900ba382c05f81b503de00ac4b680db0b4200c40008016806b0a6c5314023806a2b0a001c03f000600460068ad68007003401f816900ba008c70581ef0ea6000c4498011009e2b8453480b90b3a208400b82eb158e007428780db09a614bc12e403f800a00fc3c780c90006224c01f8797009e00143b0816900ba008c70581ef0f1e299c2a2908310e217c406d80b90f26052c8808017006e2b1201fc03f001a013e0b4805d0046000c026873d00b6108c62b86c100271ed48c1400783de298c02e82eb1586007406d852f093a004c3d38006807f05a401181ef007e1e44531814706f2382c20c872f0006224c2a287e70ff60d440c787e50cd20014027903f064a179c0298ac8809f05a401181ef072900fe0068ad48047003401f8169000a017401d8023072a019c0ae4023800a00ec02e8169007e01243c988d900060cbc0ea897300c2019c02780a90ee2008c352404f8d821b843c48240807f003401f8a8d008a2a4201fc00d00060de401f81db02a201340b480a9005e047c0248ad70a921f6a01fc00d007e013603989b0807f0034001889302d2001402e903f0092012c01f8ae10e76026c05488631c161dc439180b90d8203546bc404ba07e00340248ae1136229a41b48a908093003481f800507ba2a34022c78f151d0106002903f001a00fe04683dd0199005603380548007003402e8169002a000400b800503de0064705867d000600b428385e1207e00fc3c783dd151d00fe54889b109460e4c4b5400382d2005400281ef000500560028015001a000c006805d02d200141778071002a0064008803f207e0e540ec80d708ba01ec3ac802f0a06005c03480db023e107c016403f800a005401d4039951e0f7c57040358f222c3a00ac00d002900062998000802b01740b484030032382c00a802d0066299c4d787cd00ea02fc01b8016806705a4201805d05de00640168e0b031e1e3c2ce818114d226c4027872f028e106405f80170062036c08d896b006e2452018c46d037d00b6563878f1589005602e8169080600645618a631c1626ac20c80bf186e382c05f87e9104e01741778011072a076406b845d010e140c00b88b501b500460b4805d00220064055801480330bbc8894015802202240088169002a19f4002805d05de01c40f785fb01b640fc006803b012e019c11280770d92005c02a8045019e0fe44af804100d2012411b8101018d005600a8010802f295c00b8b090f222c1a00bc79d0ffd00560428394802305a402e80ab072a089c11281ef01a20114031802303a6096c0ed8011003e027401c802e80072b5c54683dd207d000617780010006011402c809314261ef2001c00301250006000853300b9000600a8001002e135a00ac0350fda005401681070bde1364280803303b212bc25685c900620b1402386430186028400c80d9027a156c218913702d1005600a803580060172016c1e50d9200fc0f285ef006600c4080802d1322135c26c84af011201dc35d87d6805b17bc01980ff00be00c400bc74d002b1e9c02e400d800a017481f83e10f2605a401a8017012202dc05680151f3a00b4002805d207e0f8c24c84231c1603840258b2d14fe00348808b11017e1f346ca87e711c21f840ec809502c225f2006c00500ba40fc1f18499005a00d47058091016e02b400a8f9d084603840258b2d07aa0f8436680db001a2c2402687a71a2a020c7d1400d81b60f8c1f0800d11260764176897d01ca2c42025c18f07c60f843ce8079161a06b4589910105da032a01ac005207e0f541f1834d1541))) (q (q (ReplayFast.packedGroup 4 0x54470580bd09320b3c5348259028a002c00b85ef002a036c29780dd07f20154122860d0c22105200ac5a3111a155a005c0070f3a0174000801105de224c3c78ac71c1602f42ce800a80271e740ea806d061200bc08f886319150046003878f0f3a05a4004805d0d8225c4534859d000200440ea815104b2004c00b86bf00420b9a009c14500ba00041778893059e001c0b485e106ae036c3c9878301660c02008c00902d201743608971000e1e743c7800105de224c00d80170bc2004405989730f0627a40a8825901b604fc1ab4011800e167402e800105de224c005c2cf06021e4a004c0070b3a1e743c7805d0002382c1778893000605a4066804d01720024360800b002e2164410813b1521002617780d5005100060068e0b000e05a402e80110026013400481630002224c05c801503de052c5338017104215142cd803701b6440456240158012004c0204001809a382c003816900020172004c00d00260134705800702d2017400a8001800200640168017003a02fc01b90a9008a002200ac0a900e20034009804d0022001c0b4805d1126007c0f7814b0029007e033854900aa391c35786c1036e00b200ac007002e224c28b804d1c1602e400181690bf6001481f804b0ea6063c00a821d06620ccc0578c8b061100566b68e8101a6) (ReplayFast.packedGroup 2 0x1740b486c1000e00243cb80030002382c1778893059e00143c980390e7a2774175804d07f2005c05c80f08013000c0068ae08007017400082ef1126001c0b4878f0f3a00240088ac70a1e000c39d897103a61e8c37786f101621e4a001c0070f3a000c02e80010012004417788930f1e2b1c28781690026)) (q (ReplayFast.packedGroup 1 0x2b142878e0b017a05a40f78a670832151427081b7006e0c2435780170a8e17b43d2814b0396023a005c05d000205a4005800f0f25002e0248008800b) (ReplayFast.packedGroup 0 0x12012400380090f2e002c026805d00020bbc4498003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27835 : (runProg 6 (evenMask 217) (s27835,get4 s27835 0) p27835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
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
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h84 h87 h90 h96 h112 h116 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,Z7755,(R u1 Z3 1)⟩,⟨Z936,(R (R (R Z5511 u87 87) u90 90) u96 96),Z936,Z936⟩,⟨Z1576,Z6638,Z1576,Z1576⟩,⟨(R u49 Z2490 49),Z7238,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z178,Z3769,Z178,Z178⟩,⟨Z1113,(R Z5703 u126 126),Z1113,Z1113⟩,⟨Z1844,Z6852,Z1844,Z1844⟩,⟨(R u113 Z2725 113),(R Z7356 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z397,(R (R Z4821 u87 87) u112 112),Z397,Z397⟩,⟨Z1275,(R Z5825 u124 124),Z1275,Z1275⟩,⟨Z2048,(R Z6960 u70 70),Z2048,Z2048⟩,⟨Z2893,Z7477,Z2893,Z2893⟩⟩,⟨⟨Z615,(R Z5208 u87 87),Z615,Z615⟩,⟨Z1419,(R Z6234 u16 16),Z1419,Z1419⟩,⟨(R u107 Z2232 107),Z7075,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3269 64),Z7616,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,Z7791,(R u65 Z29 65)⟩,⟨(R u84 Z1026 84),(R (R Z5567 u87 87) u112 112),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1611,Z6731,Z1611,Z1611⟩,⟨(R u113 Z2519 113),Z7281,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3825,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1145 u70 70),(R (R Z5745 u112 112) u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1888 u116 116),(R Z6892 u70 70),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨Z2779,(R (R Z7390 u16 16) u116 116),Z2779,Z2779⟩⟩,⟨⟨Z462,(R (R Z4865 u96 96) u124 124),Z462,Z462⟩,⟨Z1311,(R (R Z5860 u124 124) u126 126),Z1311,Z1311⟩,⟨Z2069,(R Z6980 u70 70),Z2069,Z2069⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7510,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z709 78),(R Z5266 u126 126),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1487,Z6316,Z1487,Z1487⟩,⟨(R u43 Z2250 43),Z7128,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3317,(R Z7647 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1063,(R (R (R Z5614 u90 90) u96 96) u124 124),Z1063,Z1063⟩,⟨(R Z1646 u16 16),(R Z6769 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2557 113),(R Z7308 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z321,(R (R Z4384 u87 87) u96 96),Z321,Z321⟩,⟨Z1162,(R (R Z5766 u96 96) u126 126),Z1162,Z1162⟩,⟨Z1959,(R (R Z6920 u16 16) u70 70),Z1959,Z1959⟩,⟨Z2821,Z7423,Z2821,Z2821⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4901 u124 124) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1327,Z5986,Z1327,Z1327⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7004 u70 70) u116 116),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z3063 64),Z7550,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z752,(R Z5298 u112 112),Z752,Z752⟩,⟨Z1507,Z6422,Z1507,Z1507⟩,⟨(R u109 Z2314 109),(R Z7176 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,(R Z7678 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1097,(R Z5664 u96 96),Z1097,Z1097⟩,⟨Z1778,Z6809,Z1778,Z1778⟩,⟨(R Z2650 u20 20),(R Z7334 u16 16),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z357,(R (R Z4700 u112 112) u124 124),Z357,Z357⟩,⟨(R Z1224 u20 20),(R (R (R Z5786 u96 96) u124 124) u126 126),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1997,(R Z6938 u70 70),Z1997,Z1997⟩,⟨(R u64 Z2854 64),Z7447,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z5007 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1393,(R Z6068 u70 70),Z1393,Z1393⟩,⟨Z2200,Z7043,Z2200,Z2200⟩,⟨(R u64 Z3174 64),Z7584,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5441 u90 90) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1530,Z6526,Z1530,Z1530⟩,⟨(R u45 Z2331 45),Z7198,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,Z7720,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3519,(R Z7761 u116 116),(R u1 Z11 1)⟩,⟨(R Z960 u20 20),(R (R Z5522 u87 87) u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1580,(R Z6674 u116 116),Z1580,Z1580⟩,⟨(R u49 Z2499 49),Z7244,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3794,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1123,(R Z5710 u96 96),Z1123,Z1123⟩,⟨Z1856,(R Z6869 u116 116),Z1856,Z1856⟩,⟨Z2748,(R Z7363 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R Z403 u70 70),(R Z4829 u90 90),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1292,(R (R Z5830 u112 112) u126 126),Z1292,Z1292⟩,⟨Z2053,(R Z6964 u70 70),Z2053,Z2053⟩,⟨(R u113 Z2928 113),Z7489,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5224 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1426,(R Z6246 u16 16),Z1426,Z1426⟩,⟨(R u107 Z2237 107),Z7086,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3273 64),(R Z7624 u116 116),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3582,(R Z7846 u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z1036 84),(R (R (R Z5579 u87 87) u112 112) u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R (R Z1620 u87 87) u96 96),Z6739,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2524 49),(R Z7295 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3845,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1150,(R Z5752 u126 126),Z1150,Z1150⟩,⟨(R u45 Z1905 45),(R (R Z6901 u16 16) u70 70),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2784 u126 126),Z7402,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z475,(R Z4873 u124 124),Z475,Z475⟩,⟨Z1315,(R (R Z5864 u112 112) u126 126),Z1315,Z1315⟩,⟨Z2079,(R Z6988 u70 70),Z2079,Z2079⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7520,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R Z5270 u96 96),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1493,Z6342,Z1493,Z1493⟩,⟨(R u107 Z2272 107),Z7133,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3322,Z7653,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3637,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1068,(R (R Z5629 u90 90) u124 124),Z1068,Z1068⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6774 u16 16) u116 116),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7318 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,(R Z4514 u96 96),Z331,Z331⟩,⟨Z1166,(R (R Z5774 u96 96) u112 112),Z1166,Z1166⟩,⟨Z1970,(R (R Z6924 u16 16) u70 70),Z1970,Z1970⟩,⟨(R Z2836 u87 87),Z7428,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4979 u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1365,Z6008,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7012 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3105,Z7562,Z3105,Z3105⟩⟩,⟨⟨Z767,(R (R Z5305 u112 112) u126 126),Z767,Z767⟩,⟨Z1514,Z6438,Z1514,Z1514⟩,⟨(R u109 Z2319 109),(R Z7182 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,Z7685,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z159,Z3719,Z159,Z159⟩,⟨Z1101,(R (R Z5670 u96 96) u126 126),Z1101,Z1101⟩,⟨Z1782,Z6820,Z1782,Z1782⟩,⟨(R Z2654 u20 20),(R (R Z7338 u16 16) u116 116),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z365,(R (R Z4724 u124 124) u126 126),Z365,Z365⟩,⟨(R u84 Z1239 84),Z5792,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2021,(R Z6944 u70 70),Z2021,Z2021⟩,⟨Z2859,Z7453,Z2859,Z2859⟩⟩,⟨⟨Z597,(R (R Z5018 u96 96) u124 124),Z597,Z597⟩,⟨Z1400,(R Z6088 u70 70),Z1400,Z1400⟩,⟨Z2204,(R Z7056 u16 16),Z2204,Z2204⟩,⟨Z3237,(R Z7592 u116 116),Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5470 u96 96) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1540 u14 14),(R Z6550 u116 116),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2337 45),Z7213,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3464,Z7728,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R Z7777 u116 116),(R u65 Z20 65)⟩,⟨Z982,(R (R Z5542 u87 87) u96 96),Z982,Z982⟩,⟨Z1584,Z6694,Z1584,Z1584⟩,⟨(R u113 Z2508 113),Z7251,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1130,(R (R Z5715 u96 96) u126 126),Z1130,Z1130⟩,⟨Z1870,(R Z6876 u116 116),Z1870,Z1870⟩,⟨Z2758,(R Z7367 u16 16),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z414 1),(R Z4849 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1301 u90 90),(R (R Z5845 u112 112) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2060,(R Z6969 u70 70),Z2060,Z2060⟩,⟨Z2950,(R Z7496 u116 116),Z2950,Z2950⟩⟩,⟨⟨(R u109 Z657 109),(R Z5234 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1435 u20 20),Z6298,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u107 Z2241 107),Z7105,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3277 64),Z7637,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3599,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1040 84) u116 116),(R (R Z5586 u87 87) u126 126),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1627,Z6749,Z1627,Z1627⟩,⟨(R u49 Z2529 49),(R Z7299 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3866,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1154,(R Z5757 u96 96),Z1154,Z1154⟩,⟨(R u109 Z1930 109),(R Z6906 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2807,Z7412,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z486 78),(R Z4889 u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1319,(R (R Z5868 u112 112) u126 126),Z1319,Z1319⟩,⟨Z2088,(R Z6993 u70 70),Z2088,Z2088⟩,⟨(R u43 Z3015 43),Z7531,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5275 u96 96) u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1497,Z6374,Z1497,Z1497⟩,⟨(R u45 Z2301 45),(R Z7140 u116 116),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3327,Z7657,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1088,(R (R Z5640 u90 90) u124 124),Z1088,Z1088⟩,⟨Z1754,Z6784,Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R Z7323 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z348,(R (R Z4572 u96 96) u112 112),Z348,Z348⟩,⟨Z1203,(R Z5778 u96 96),Z1203,Z1203⟩,⟨Z1986,(R (R Z6928 u16 16) u70 70),Z1986,Z1986⟩,⟨(R u64 Z2842 64),Z7434,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4987 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1383,(R Z6044 u70 70),Z1383,Z1383⟩,⟨Z2175,(R Z7020 u70 70),Z2175,Z2175⟩,⟨(R u109 Z3145 109),Z7569,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z775,(R (R Z5421 u87 87) u96 96),Z775,Z775⟩,⟨Z1518,Z6460,Z1518,Z1518⟩,⟨(R u109 Z2323 109),Z7188,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3399,Z7693,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3758,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1105,(R Z5678 u126 126),Z1105,Z1105⟩,⟨(R u107 Z1815 107),Z6837,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2694 49),(R Z7343 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4748 u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z5807 u112 112),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2032,(R Z6949 u70 70),Z2032,Z2032⟩,⟨Z2876,Z7457,Z2876,Z2876⟩⟩,⟨⟨Z605,Z5030,Z605,Z605⟩,⟨Z1409,Z6162,Z1409,Z1409⟩,⟨(R u43 Z2223 43),(R Z7060 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3258 u128 128),Z7598,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z905 u20 20),Z5475,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1544 u14 14),Z6574,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7223,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3489,Z7737,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3557,Z7784,(R u65 Z25 65)⟩,⟨(R u84 Z1018 84),(R (R Z5547 u87 87) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1589,(R Z6721 u70 70),Z1589,Z1589⟩,⟨(R u113 Z2515 113),Z7259,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1139,(R Z5730 u126 126),Z1139,Z1139⟩,⟨(R Z1884 u116 116),(R Z6887 u70 70),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨Z2764,(R Z7379 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z446 65),(R Z4861 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1306,(R (R Z5855 u112 112) u126 126),Z1306,Z1306⟩,⟨Z2065,(R Z6975 u70 70),Z2065,Z2065⟩,⟨Z2965,Z7502,Z2965,Z2965⟩⟩,⟨⟨(R u109 Z664 109),Z5247,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1467,Z6308,Z1467,Z1467⟩,⟨(R u43 Z2246 43),Z7112,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3281 64),Z7641,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1045,(R (R Z5609 u90 90) u96 96),Z1045,Z1045⟩,⟨Z1636,(R Z6764 u16 16),Z1636,Z1636⟩,⟨(R u113 Z2553 113),(R Z7303 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z308,Z3880,Z308,Z308⟩,⟨Z1158,(R Z5762 u96 96),Z1158,Z1158⟩,⟨Z1943,(R Z6915 u70 70),Z1943,Z1943⟩,⟨Z2815,Z7417,Z2815,Z2815⟩⟩,⟨⟨Z500,(R (R Z4895 u112 112) u124 124),Z500,Z500⟩,⟨Z1323,Z5903,Z1323,Z1323⟩,⟨(R Z2097 u112 112),(R Z6999 u70 70),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u107 Z3042 107),Z7535,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z747 u16 16),(R Z5289 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1501,Z6406,Z1501,Z1501⟩,⟨(R u45 Z2309 45),(R Z7165 u116 116),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3353,(R Z7668 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3683,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1093,(R (R Z5648 u90 90) u126 126),Z1093,Z1093⟩,⟨Z1769,Z6800,Z1769,Z1769⟩,⟨(R u113 Z2617 113),(R Z7328 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4582 u96 96) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1215,(R (R Z5782 u96 96) u112 112),Z1215,Z1215⟩,⟨(R Z1993 u70 70),(R Z6934 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u64 Z2849 64),Z7440,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4994,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1389,(R Z6056 u70 70),Z1389,Z1389⟩,⟨Z2195,(R Z7032 u70 70),Z2195,Z2195⟩,⟨(R Z3153 u126 126),Z7576,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u78 Z814 78),(R (R Z5433 u90 90) u96 96),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1523,Z6498,Z1523,Z1523⟩,⟨(R u109 Z2327 109),Z7192,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3417,Z7710,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z174,Z3763,Z174,Z174⟩,⟨Z1109,(R Z5695 u124 124),Z1109,Z1109⟩,⟨(R u107 Z1828 107),Z6846,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2714 113),(R Z7351 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z387,(R Z4781 u124 124),Z387,Z387⟩,⟨Z1258,(R (R Z5814 u124 124) u126 126),Z1258,Z1258⟩,⟨Z2043,(R Z6955 u70 70),Z2043,Z2043⟩,⟨(R Z2889 u116 116),(R Z7463 u116 116),(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z610,(R Z5044 u124 124),Z610,Z610⟩,⟨Z1413,Z6194,Z1413,Z1413⟩,⟨(R u107 Z2227 107),(R Z7066 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3263,Z7602,Z3263,Z3263⟩⟩,⟨⟨(R u84 Z921 84),Z5487,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1572,Z6588,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7231,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3496,(R Z7749 u116 116),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,Z7757,(R u1 Z4 1)⟩,⟨(R Z957 u20 20),(R (R Z5513 u87 87) u90 90),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1577,Z6646,Z1577,Z1577⟩,⟨(R u49 Z2491 49),Z7239,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3773,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1114,(R (R Z5705 u124 124) u126 126),Z1114,Z1114⟩,⟨Z1849,Z6853,Z1849,Z1849⟩,⟨(R u113 Z2726 113),(R (R Z7357 u16 16) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z399,(R (R Z4824 u87 87) u126 126),Z399,Z399⟩,⟨Z1276,(R Z5826 u126 126),Z1276,Z1276⟩,⟨Z2049,(R Z6961 u70 70),Z2049,Z2049⟩,⟨(R u49 Z2902 49),(R Z7479 u116 116),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z616,(R Z5212 u96 96),Z616,Z616⟩,⟨Z1420,(R Z6236 u16 16),Z1420,Z1420⟩,⟨(R u107 Z2233 107),Z7078,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3270 64),(R Z7618 u116 116),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,Z7792,(R u65 Z30 65)⟩,⟨(R u84 Z1027 84),(R (R Z5570 u87 87) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1614,(R Z6732 u16 16),Z1614,Z1614⟩,⟨(R u113 Z2521 113),Z7288,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z251,Z3830,Z251,Z251⟩,⟨(R Z1146 u70 70),(R Z5746 u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1889 u116 116),(R Z6895 u70 70),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R Z2781 u126 126),(R Z7393 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z463,(R (R Z4866 u96 96) u126 126),Z463,Z463⟩,⟨Z1312,(R Z5861 u124 124),Z1312,Z1312⟩,⟨Z2074,(R Z6982 u70 70),Z2074,Z2074⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7516,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z710 78),Z5267,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1488,Z6320,Z1488,Z1488⟩,⟨(R u43 Z2251 43),Z7130,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3318,Z7648,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1064,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1064,Z1064⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6770 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7311 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z326,(R Z4392 u87 87),Z326,Z326⟩,⟨Z1163,(R (R Z5769 u96 96) u112 112),Z1163,Z1163⟩,⟨Z1960,(R (R Z6921 u16 16) u70 70),Z1960,Z1960⟩,⟨Z2827,Z7424,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z521 43),(R Z4932 u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1360,Z5990,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7005 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u64 Z3065 64),(R Z7552 u116 116),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z756,(R Z5300 u124 124),Z756,Z756⟩,⟨Z1509,Z6426,Z1509,Z1509⟩,⟨(R u109 Z2315 109),(R Z7177 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,(R Z7679 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,⟨Z1098,(R (R Z5667 u96 96) u112 112),Z1098,Z1098⟩,⟨Z1779,Z6812,Z1779,Z1779⟩,⟨(R Z2651 u20 20),(R Z7335 u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z359,(R (R Z4702 u112 112) u126 126),Z359,Z359⟩,⟨Z1225,(R (R Z5787 u96 96) u124 124),Z1225,Z1225⟩,⟨Z2017,(R Z6940 u70 70),Z2017,Z2017⟩,⟨(R u64 Z2855 64),Z7449,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z5013 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1394,(R Z6074 u70 70),Z1394,Z1394⟩,⟨Z2201,(R Z7053 u16 16),Z2201,Z2201⟩,⟨Z3176,Z7586,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5446,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1532,Z6528,Z1532,Z1532⟩,⟨(R u45 Z2332 45),Z7200,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,Z7721,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,Z7764,(R u1 Z12 1)⟩,⟨Z962,(R (R Z5530 u87 87) u126 126),Z962,Z962⟩,⟨Z1581,(R Z6676 u116 116),Z1581,Z1581⟩,⟨(R u49 Z2505 49),Z7246,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3795,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1125,(R Z5711 u96 96),Z1125,Z1125⟩,⟨Z1859,Z6870,Z1859,Z1859⟩,⟨Z2750,(R Z7364 u16 16),Z2750,Z2750⟩⟩,⟨⟨Z404,(R Z4834 u90 90),Z404,Z404⟩,⟨Z1293,(R Z5833 u126 126),Z1293,Z1293⟩,⟨Z2054,(R Z6965 u70 70),Z2054,Z2054⟩,⟨(R u113 Z2937 113),Z7490,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5225 u87 87) u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1429,(R Z6248 u16 16),Z1429,Z1429⟩,⟨(R u107 Z2238 107),Z7093,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3274 64),(R Z7625 u116 116),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1037 84) u116 116),(R (R Z5580 u87 87) u112 112),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R (R Z1622 u87 87) u96 96),Z6742,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u49 Z2525 49),(R Z7296 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z270,Z3847,Z270,Z270⟩,⟨Z1151,(R Z5754 u96 96),Z1151,Z1151⟩,⟨(R u109 Z1918 109),(R Z6902 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2785 u126 126),Z7405,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z479,(R Z4878 u112 112),Z479,Z479⟩,⟨Z1316,(R Z5865 u112 112),Z1316,Z1316⟩,⟨Z2081,(R Z6989 u70 70),Z2081,Z2081⟩,⟨Z2999,(R Z7526 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R (R Z5272 u96 96) u112 112),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1494,Z6344,Z1494,Z1494⟩,⟨(R u107 Z2277 107),Z7135,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3324,Z7654,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨Z1076,(R (R Z5630 u90 90) u126 126),Z1076,Z1076⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6775 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2577 49),(R Z7320 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z333,(R Z4546 u126 126),Z333,Z333⟩,⟨Z1167,(R Z5775 u96 96),Z1167,Z1167⟩,⟨Z1975,(R (R Z6925 u16 16) u70 70),Z1975,Z1975⟩,⟨(R Z2839 u87 87),(R Z7429 u116 116),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4981 u90 90) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1371,Z6022,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7016 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 Z3115 45),Z7564,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z772,(R (R Z5310 u124 124) u126 126),Z772,Z772⟩,⟨Z1515,Z6442,Z1515,Z1515⟩,⟨(R u109 Z2320 109),(R (R Z7183 u16 16) u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3392,Z7688,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3721,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1102,(R Z5671 u96 96),Z1102,Z1102⟩,⟨Z1784,Z6823,Z1784,Z1784⟩,⟨Z2681,(R Z7339 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z366,(R Z4741 u96 96),Z366,Z366⟩,⟨(R u84 Z1240 84),(R Z5793 u124 124),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2022,(R Z6946 u70 70),Z2022,Z2022⟩,⟨(R u64 Z2860 64),Z7454,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z602,(R (R Z5019 u96 96) u126 126),Z602,Z602⟩,⟨Z1401,(R Z6094 u70 70),Z1401,Z1401⟩,⟨Z2206,(R Z7057 u16 16),Z2206,Z2206⟩,⟨Z3250,Z7593,Z3250,Z3250⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5471 u96 96) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1541,Z6554,Z1541,Z1541⟩,⟨(R u109 Z2360 109),Z7215,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3465,Z7734,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,Z7779,(R u65 Z21 65)⟩,⟨(R Z988 u87 87),(R (R Z5543 u87 87) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1586,(R (R Z6715 u16 16) u70 70),Z1586,Z1586⟩,⟨(R u113 Z2510 113),Z7253,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3810,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1132,(R Z5716 u96 96),Z1132,Z1132⟩,⟨Z1874,(R Z6884 u70 70),Z1874,Z1874⟩,⟨Z2759,(R Z7368 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z429,(R Z4857 u126 126),Z429,Z429⟩,⟨(R Z1302 u90 90),(R (R Z5850 u124 124) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2062,(R Z6971 u70 70),Z2062,Z2062⟩,⟨Z2958,Z7497,Z2958,Z2958⟩⟩,⟨⟨(R u109 Z659 109),(R Z5241 u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u84 Z1447 84),Z6302,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2243 43),Z7107,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3278 64),(R Z7638 u116 116),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3601,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1041 84) u116 116),(R (R Z5588 u90 90) u96 96),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u64 Z1629 64),Z6753,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2530 49),(R Z7300 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1155,(R (R Z5758 u96 96) u124 124),Z1155,Z1155⟩,⟨(R u109 Z1931 109),(R Z6907 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2808,Z7413,Z2808,Z2808⟩⟩,⟨⟨(R u78 Z492 78),(R Z4891 u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1320,(R (R Z5869 u124 124) u126 126),Z1320,Z1320⟩,⟨Z2091,(R Z6994 u70 70),Z2091,Z2091⟩,⟨(R u43 Z3018 43),Z7532,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R Z5276 u96 96),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1498,Z6386,Z1498,Z1498⟩,⟨(R u45 Z2305 45),Z7141,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3328,Z7658,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1089 u87 87),(R (R (R Z5644 u90 90) u112 112) u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1755,Z6785,Z1755,Z1755⟩,⟨(R u113 Z2613 113),(R Z7325 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4578 u96 96) u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1204,(R (R Z5779 u96 96) u112 112),Z1204,Z1204⟩,⟨Z1990,(R (R Z6929 u16 16) u70 70),Z1990,Z1990⟩,⟨Z2844,Z7435,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4988 u90 90) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1385,(R Z6046 u70 70),Z1385,Z1385⟩,⟨Z2176,(R Z7023 u70 70),Z2176,Z2176⟩,⟨(R u109 Z3147 109),Z7571,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z776,(R Z5423 u87 87),Z776,Z776⟩,⟨Z1519,Z6486,Z1519,Z1519⟩,⟨(R u109 Z2324 109),Z7189,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3401,Z7695,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3759,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1106,(R Z5684 u124 124),Z1106,Z1106⟩,⟨(R u107 Z1818 107),Z6839,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2708 113),(R Z7345 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4749 u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,(R (R Z5808 u112 112) u124 124),Z1254,Z1254⟩,⟨Z2035,(R Z6950 u70 70),Z2035,Z2035⟩,⟨Z2882,Z7458,Z2882,Z2882⟩⟩,⟨⟨Z607,(R Z5033 u124 124),Z607,Z607⟩,⟨Z1410,Z6178,Z1410,Z1410⟩,⟨(R u43 Z2224 43),(R Z7061 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3260 u128 128),Z7599,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z906 u20 20),Z5481,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1545 u14 14),Z6578,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7225,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3491,Z7738,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3559,Z7785,(R u65 Z26 65)⟩,⟨(R u84 Z1020 84),(R (R (R Z5548 u87 87) u96 96) u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1592,(R Z6722 u70 70),Z1592,Z1592⟩,⟨(R u113 Z2516 113),Z7263,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1142 u70 70),(R Z5736 u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1885,(R Z6889 u70 70),Z1885,Z1885⟩,⟨Z2772,(R Z7381 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z449 65),(R Z4862 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1308,(R Z5856 u112 112),Z1308,Z1308⟩,⟨Z2066,(R Z6976 u70 70),Z2066,Z2066⟩,⟨Z2966,Z7503,Z2966,Z2966⟩⟩,⟨⟨(R u78 Z698 78),(R Z5248 u96 96),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1468,Z6310,Z1468,Z1468⟩,⟨(R u43 Z2247 43),Z7116,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3282 64),Z7643,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R (R Z5611 u90 90) u96 96),Z1046,Z1046⟩,⟨(R u64 Z1638 64),(R Z6766 u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2554 113),(R Z7304 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z309,Z3881,Z309,Z309⟩,⟨Z1159,(R (R Z5763 u96 96) u112 112),Z1159,Z1159⟩,⟨Z1949,(R (R Z6917 u16 16) u70 70),Z1949,Z1949⟩,⟨Z2816,Z7419,Z2816,Z2816⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4896 u112 112) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1324,Z5962,Z1324,Z1324⟩,⟨(R Z2100 u112 112),(R Z7001 u70 70),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u107 Z3044 107),Z7536,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z748 u16 16),(R Z5290 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1503,Z6410,Z1503,Z1503⟩,⟨(R u45 Z2310 45),Z7170,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3357,Z7669,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1094 u87 87),(R (R (R Z5650 u90 90) u124 124) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1772,Z6804,Z1772,Z1772⟩,⟨(R Z2626 u116 116),(R Z7330 u16 16),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z353,(R (R Z4583 u96 96) u126 126),Z353,Z353⟩,⟨Z1217,(R (R Z5783 u96 96) u124 124),Z1217,Z1217⟩,⟨(R Z1994 u70 70),(R Z6935 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u64 Z2851 64),Z7441,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z565,(R Z4997 u112 112),Z565,Z565⟩,⟨Z1390,(R Z6058 u70 70),Z1390,Z1390⟩,⟨Z2196,(R Z7037 u16 16),Z2196,Z2196⟩,⟨(R u64 Z3169 64),Z7578,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R Z5435 u90 90),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1524,Z6506,Z1524,Z1524⟩,⟨(R u109 Z2328 109),Z7193,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3418,(R Z7713 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3764,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1110,(R Z5698 u112 112),Z1110,Z1110⟩,⟨(R u107 Z1830 107),Z6849,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2718 113),(R Z7353 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z388,(R Z4782 u126 126),Z388,Z388⟩,⟨Z1261,(R Z5815 u124 124),Z1261,Z1261⟩,⟨Z2044,(R Z6956 u70 70),Z2044,Z2044⟩,⟨(R Z2890 u128 128),Z7464,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z612,(R (R Z5048 u112 112) u124 124),Z612,Z612⟩,⟨Z1414,Z6206,Z1414,Z1414⟩,⟨(R u107 Z2228 107),Z7069,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3265 64),Z7608,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z5500 u112 112) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1573,Z6594,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7232,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3498,Z7750,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R Z7759 u116 116),(R u1 Z8 1)⟩,⟨(R Z958 u20 20),(R (R Z5517 u87 87) u90 90),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1578,(R Z6654 u116 116),Z1578,Z1578⟩,⟨(R u49 Z2495 49),Z7240,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3774,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1115,(R Z5708 u96 96),Z1115,Z1115⟩,⟨Z1850,Z6857,Z1850,Z1850⟩,⟨Z2731,(R Z7358 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z400 u70 70),(R Z4826 u90 90),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1278,(R Z5828 u112 112),Z1278,Z1278⟩,⟨Z2050,(R Z6962 u70 70),Z2050,Z2050⟩,⟨(R u113 Z2921 113),Z7484,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z617,Z5214,Z617,Z617⟩,⟨Z1423,(R Z6242 u16 16),Z1423,Z1423⟩,⟨(R u107 Z2234 107),Z7080,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3271 64),Z7619,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,Z7828,(R u65 Z34 65)⟩,⟨(R u84 Z1029 84),(R (R Z5577 u87 87) u112 112),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1617,Z6733,Z1617,Z1617⟩,⟨Z2522,(R Z7293 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z263,Z3842,Z263,Z263⟩,⟨(R Z1147 u70 70),(R (R Z5750 u124 124) u126 126),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1890,(R Z6898 u70 70),Z1890,Z1890⟩,⟨(R Z2782 u126 126),Z7398,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z469,Z4868,Z469,Z469⟩,⟨Z1313,(R Z5862 u126 126),Z1313,Z1313⟩,⟨Z2075,(R Z6984 u70 70),Z2075,Z2075⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7517 u116 116),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u78 Z713 78),(R Z5268 u96 96),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1489,Z6336,Z1489,Z1489⟩,⟨(R u43 Z2252 43),Z7131,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3319,Z7650,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1065,(R (R Z5622 u90 90) u124 124),Z1065,Z1065⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6772 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2574 u116 116),(R Z7313 u16 16),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z328,(R Z4422 u90 90),Z328,Z328⟩,⟨Z1164,(R (R Z5771 u96 96) u124 124),Z1164,Z1164⟩,⟨Z1962,(R (R Z6922 u16 16) u70 70),Z1962,Z1962⟩,⟨Z2830,Z7425,Z2830,Z2830⟩⟩,⟨⟨(R u43 Z522 43),(R Z4935 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1361,Z5994,Z1361,Z1361⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7006 u70 70),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3067,(R Z7558 u116 116),Z3067,Z3067⟩⟩,⟨⟨Z758,(R Z5301 u126 126),Z758,Z758⟩,⟨Z1510,(R Z6430 u116 116),Z1510,Z1510⟩,⟨(R u109 Z2316 109),(R Z7178 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3378,(R Z7680 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨Z1099,(R Z5668 u96 96),Z1099,Z1099⟩,⟨Z1780,Z6814,Z1780,Z1780⟩,⟨(R Z2652 u20 20),(R Z7336 u16 16),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z360,(R (R Z4704 u112 112) u126 126),Z360,Z360⟩,⟨(R Z1226 u20 20),(R (R Z5788 u96 96) u126 126),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2018,(R (R Z6941 u70 70) u116 116),Z2018,Z2018⟩,⟨(R u64 Z2857 64),Z7450,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z594,(R Z5014 u96 96),Z594,Z594⟩,⟨Z1397,(R Z6078 u70 70),Z1397,Z1397⟩,⟨Z2202,(R Z7054 u16 16),Z2202,Z2202⟩,⟨Z3183,Z7588,Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5465 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1534,Z6534,Z1534,Z1534⟩,⟨(R u45 Z2334 45),Z7204,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3462,(R Z7724 u116 116),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,Z7772,(R u1 Z18 1)⟩,⟨(R u84 Z971 84),(R (R Z5532 u87 87) u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1582,(R Z6682 u116 116),Z1582,Z1582⟩,⟨(R u113 Z2506 113),Z7248,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z189,Z3797,Z189,Z189⟩,⟨Z1126,(R (R Z5712 u96 96) u112 112),Z1126,Z1126⟩,⟨Z1864,Z6871,Z1864,Z1864⟩,⟨Z2756,(R (R Z7365 u16 16) u116 116),Z2756,Z2756⟩⟩,⟨⟨(R Z405 u70 70),(R (R Z4835 u90 90) u124 124),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1296,(R (R Z5835 u124 124) u126 126),Z1296,Z1296⟩,⟨Z2056,(R (R Z6966 u70 70) u116 116),Z2056,Z2056⟩,⟨Z2942,Z7491,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5230 u87 87) u112 112),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1432,(R Z6250 u16 16),Z1432,Z1432⟩,⟨(R u107 Z2239 107),Z7097,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3275 64),Z7628,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R Z5582 u87 87) u126 126),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R (R Z1623 u87 87) u96 96),Z6746,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2526 49),(R Z7297 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3854,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1152,(R Z5755 u96 96),Z1152,Z1152⟩,⟨(R u109 Z1924 109),(R Z6904 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2786 u126 126),Z7409,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4881 u126 126),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1317,(R (R (R Z5866 u112 112) u124 124) u126 126),Z1317,Z1317⟩,⟨Z2085,(R Z6990 u70 70),Z2085,Z2085⟩,⟨(R u43 Z3002 43),Z7527,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u78 Z720 78),(R Z5273 u96 96),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1495,Z6350,Z1495,Z1495⟩,⟨(R (R Z2294 u112 112) u124 124),Z7138,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3325,(R Z7655 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1077,(R (R Z5638 u90 90) u112 112),Z1077,Z1077⟩,⟨Z1731,(R Z6777 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2578 49),(R Z7321 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z335,(R Z4561 u96 96),Z335,Z335⟩,⟨Z1168,(R (R Z5776 u96 96) u124 124),Z1168,Z1168⟩,⟨Z1980,(R (R Z6926 u16 16) u70 70),Z1980,Z1980⟩,⟨Z2840,Z7430,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z547 107),(R Z4982 u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1381,(R Z6034 u70 70),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7017 u70 70) u116 116),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u45 Z3121 45),Z7567,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z773,(R (R Z5418 u87 87) u90 90),Z773,Z773⟩,⟨Z1516,Z6454,Z1516,Z1516⟩,⟨(R u109 Z2321 109),(R Z7184 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3394,Z7691,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3735,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1103,Z5672,Z1103,Z1103⟩,⟨(R u43 Z1789 43),Z6825,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2682 49),(R Z7340 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z369,(R Z4746 u112 112),Z369,Z369⟩,⟨Z1243,(R Z5794 u126 126),Z1243,Z1243⟩,⟨Z2026,(R Z6947 u70 70),Z2026,Z2026⟩,⟨Z2869,Z7455,Z2869,Z2869⟩⟩,⟨⟨Z603,(R Z5020 u96 96),Z603,Z603⟩,⟨Z1403,Z6118,Z1403,Z1403⟩,⟨(R u43 Z2212 43),(R Z7058 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3252,Z7595,Z3252,Z3252⟩⟩,⟨⟨Z883,(R Z5472 u96 96),Z883,Z883⟩,⟨(R Z1542 u14 14),Z6562,(R Z1542 u14 14),(R Z1542 u14 14)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7216,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3467,Z7735,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,(R Z7782 u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z1016 84),(R (R Z5544 u87 87) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1587,(R Z6718 u70 70),Z1587,Z1587⟩,⟨(R u113 Z2511 113),Z7255,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3811,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1134,(R Z5723 u126 126),Z1134,Z1134⟩,⟨Z1876,(R (R Z6885 u16 16) u70 70),Z1876,Z1876⟩,⟨Z2760,(R Z7375 u16 16),Z2760,Z2760⟩⟩,⟨⟨(R u65 Z434 65),(R Z4859 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1304 u90 90),(R Z5851 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2063,(R Z6972 u70 70),Z2063,Z2063⟩,⟨Z2959,Z7499,Z2959,Z2959⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z5244 u90 90) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),Z6304,(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨(R u43 Z2244 43),Z7108,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3279 64),Z7639,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3608,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R Z5590 u90 90),Z1042,Z1042⟩,⟨Z1630,Z6758,Z1630,Z1630⟩,⟨(R u49 Z2531 49),(R Z7301 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z303,Z3874,Z303,Z303⟩,⟨Z1156,(R (R Z5759 u96 96) u126 126),Z1156,Z1156⟩,⟨(R u109 Z1936 109),(R Z6909 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2809,Z7414,Z2809,Z2809⟩⟩,⟨⟨(R u78 Z496 78),(R Z4892 u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1321,(R Z5870 u124 124),Z1321,Z1321⟩,⟨Z2094,(R (R Z6996 u70 70) u116 116),Z2094,Z2094⟩,⟨(R u107 Z3037 107),Z7533,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z724,Z5281,Z724,Z724⟩,⟨Z1499,Z6394,Z1499,Z1499⟩,⟨(R u45 Z2306 45),Z7142,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,Z7663,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1090 u87 87),(R (R (R Z5645 u90 90) u112 112) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1756,Z6787,Z1756,Z1756⟩,⟨(R u113 Z2614 113),(R Z7326 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4580 u96 96) u124 124),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1205,(R (R (R Z5780 u96 96) u112 112) u124 124),Z1205,Z1205⟩,⟨(R Z1991 u70 70),(R (R Z6930 u16 16) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u64 Z2845 64),Z7436,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4992 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1387,(R Z6050 u70 70),Z1387,Z1387⟩,⟨Z2177,(R (R Z7027 u70 70) u116 116),Z2177,Z2177⟩,⟨(R u109 Z3150 109),(R Z7573 u116 116),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z5429 u87 87) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1520,Z6494,Z1520,Z1520⟩,⟨(R u109 Z2325 109),Z7190,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3412,Z7699,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z172,Z3760,Z172,Z172⟩,⟨Z1107,(R Z5685 u126 126),Z1107,Z1107⟩,⟨(R u107 Z1819 107),Z6842,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2712 113),(R Z7347 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z384,(R Z4774 u96 96),Z384,Z384⟩,⟨Z1255,(R (R Z5809 u112 112) u126 126),Z1255,Z1255⟩,⟨Z2038,(R Z6952 u70 70),Z2038,Z2038⟩,⟨(R (R Z2887 u116 116) u128 128),Z7459,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨Z608,(R Z5037 u112 112),Z608,Z608⟩,⟨Z1411,Z6182,Z1411,Z1411⟩,⟨(R u43 Z2225 43),(R Z7062 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3261 u128 128),(R Z7600 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),Z5484,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u78 Z1553 78),(R Z6582 u116 116),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7227,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3493,Z7739,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3561,(R Z7787 u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z1021 84),(R (R (R Z5549 u87 87) u96 96) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1594,(R Z6725 u70 70),Z1594,Z1594⟩,⟨(R u113 Z2517 113),Z7270,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3818,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1143,(R Z5741 u126 126),Z1143,Z1143⟩,⟨(R Z1886 u116 116),(R Z6890 u70 70),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨Z2773,(R Z7386 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z455,(R (R Z4863 u96 96) u112 112),Z455,Z455⟩,⟨Z1309,(R Z5857 u124 124),Z1309,Z1309⟩,⟨Z2067,(R (R Z6977 u70 70) u116 116),Z2067,Z2067⟩,⟨Z2972,(R Z7507 u116 116),Z2972,Z2972⟩⟩,⟨⟨(R u78 Z700 78),(R Z5256 u126 126),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1471,Z6312,Z1471,Z1471⟩,⟨(R u43 Z2248 43),Z7118,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 Z3283 64),Z7644,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1056,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1056,Z1056⟩,⟨(R u64 Z1640 64),(R Z6767 u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2555 113),(R Z7305 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z310,Z4337,Z310,Z310⟩,⟨Z1160,(R Z5764 u96 96),Z1160,Z1160⟩,⟨Z1955,(R (R Z6918 u16 16) u70 70),Z1955,Z1955⟩,⟨Z2818,Z7420,Z2818,Z2818⟩⟩,⟨⟨(R Z509 u90 90),(R Z4898 u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1325,Z5970,Z1325,Z1325⟩,⟨(R Z2101 u112 112),(R Z7002 u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u107 Z3045 107),Z7544,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z749 u16 16),(R Z5293 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1505,Z6414,Z1505,Z1505⟩,⟨(R u45 Z2311 45),(R Z7173 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3359,Z7671,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,(R Z5653 u96 96),Z1095,Z1095⟩,⟨Z1774,Z6806,Z1774,Z1774⟩,⟨Z2645,(R Z7332 u16 16),Z2645,Z2645⟩⟩,⟨⟨Z354,(R (R Z4584 u96 96) u126 126),Z354,Z354⟩,⟨(R Z1222 u20 20),(R (R Z5784 u96 96) u126 126),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z1995 u70 70),(R Z6936 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2852,Z7442,Z2852,Z2852⟩⟩,⟨⟨Z579,(R Z4999 u124 124),Z579,Z579⟩,⟨Z1391,(R Z6062 u70 70),Z1391,Z1391⟩,⟨Z2197,Z7038,Z2197,Z2197⟩,⟨(R u64 Z3171 64),Z7582,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5439 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1526,(R Z6514 u116 116),Z1526,Z1526⟩,⟨Z2329,Z7194,Z2329,Z2329⟩,⟨Z3432,(R Z7718 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z176,Z3765,Z176,Z176⟩,⟨Z1111,(R (R Z5699 u112 112) u124 124),Z1111,Z1111⟩,⟨Z1833,Z6850,Z1833,Z1833⟩,⟨(R u113 Z2719 113),(R Z7354 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z389,Z4805,Z389,Z389⟩,⟨Z1266,(R Z5818 u112 112),Z1266,Z1266⟩,⟨Z2046,(R Z6957 u70 70),Z2046,Z2046⟩,⟨(R (R Z2891 u116 116) u128 128),Z7466,(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨Z613,(R (R Z5049 u112 112) u126 126),Z613,Z613⟩,⟨Z1416,(R Z6214 u116 116),Z1416,Z1416⟩,⟨(R u107 Z2229 107),Z7071,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3267 64),(R Z7613 u116 116),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z5501 u112 112) u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1574,(R Z6612 u116 116),Z1574,Z1574⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7234,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3500,Z7752,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R Z7760 u116 116),(R u1 Z9 1)⟩,⟨(R Z959 u20 20),(R Z5521 u87 87),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1579,Z6658,Z1579,Z1579⟩,⟨(R u49 Z2496 49),Z7242,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z185,Z3793,Z185,Z185⟩,⟨Z1122,(R Z5709 u96 96),Z1122,Z1122⟩,⟨Z1853,Z6863,Z1853,Z1853⟩,⟨Z2734,(R Z7360 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z402 u70 70),(R (R Z4828 u90 90) u96 96),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1280,(R (R Z5829 u112 112) u124 124),Z1280,Z1280⟩,⟨Z2051,(R Z6963 u70 70),Z2051,Z2051⟩,⟨(R u113 Z2924 113),Z7486,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z5223 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1425,(R Z6244 u16 16),Z1425,Z1425⟩,⟨(R u107 Z2236 107),Z7085,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3272 64),(R Z7623 u116 116),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨Z35,Z3581,(R Z7835 u116 116),Z35⟩,⟨(R u84 Z1032 84),(R (R (R Z5578 u87 87) u112 112) u124 124),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1619 u87 87) u96 96),Z6737,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u49 Z2523 49),(R Z7294 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3843,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1149,(R Z5751 u124 124),Z1149,Z1149⟩,⟨(R u45 Z1892 45),(R Z6899 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2783,Z7400,Z2783,Z2783⟩⟩,⟨⟨Z473,(R Z4871 u112 112),Z473,Z473⟩,⟨Z1314,(R (R Z5863 u112 112) u124 124),Z1314,Z1314⟩,⟨Z2078,(R (R Z6987 u70 70) u116 116),Z2078,Z2078⟩,⟨(R (R Z2997 u90 90) u126 126),Z7519,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z716 78),(R Z5269 u96 96),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1490,Z6338,Z1490,Z1490⟩,⟨(R u107 Z2270 107),(R Z7132 u116 116),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3320,Z7652,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1067,(R Z5626 u90 90),Z1067,Z1067⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6773 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,(R Z7316 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z330,(R Z4440 u90 90),Z330,Z330⟩,⟨Z1165,(R (R Z5772 u96 96) u126 126),Z1165,Z1165⟩,⟨Z1964,(R (R Z6923 u16 16) u70 70),Z1964,Z1964⟩,⟨(R Z2835 u87 87),Z7427,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4974 u87 87) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1362,Z6006,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7007 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z3070 64),(R Z7559 u116 116),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z764,(R (R Z5304 u112 112) u124 124),Z764,Z764⟩,⟨Z1513,Z6434,Z1513,Z1513⟩,⟨(R u109 Z2317 109),(R Z7181 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3380,Z7683,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,Z3716,Z146,Z146⟩,⟨Z1100,(R (R Z5669 u96 96) u124 124),Z1100,Z1100⟩,⟨Z1781,Z6816,Z1781,Z1781⟩,⟨(R Z2653 u20 20),(R Z7337 u16 16),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z363,(R (R Z4722 u124 124) u126 126),Z363,Z363⟩,⟨(R Z1227 u20 20),(R Z5791 u112 112),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2020,(R Z6942 u70 70),Z2020,Z2020⟩,⟨(R u64 Z2858 64),Z7451,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z596,(R (R Z5016 u96 96) u112 112),Z596,Z596⟩,⟨Z1398,(R Z6086 u70 70),Z1398,Z1398⟩,⟨Z2203,(R Z7055 u16 16),Z2203,Z2203⟩,⟨Z3211,Z7590,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5468 u96 96) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1537,Z6542,Z1537,Z1537⟩,⟨(R u45 Z2335 45),Z7209,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3463,(R Z7725 u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,Z7773,(R u65 Z19 65)⟩,⟨(R u84 Z972 84),(R Z5541 u87 87),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1583,Z6690,Z1583,Z1583⟩,⟨(R u113 Z2507 113),Z7250,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3799,Z194,Z194⟩,⟨Z1128,(R (R Z5714 u96 96) u124 124),Z1128,Z1128⟩,⟨Z1867,Z6872,Z1867,Z1867⟩,⟨Z2757,(R Z7366 u16 16),Z2757,Z2757⟩⟩,⟨⟨Z406,(R (R Z4836 u90 90) u126 126),Z406,Z406⟩,⟨Z1299,(R (R Z5844 u112 112) u124 124),Z1299,Z1299⟩,⟨Z2058,(R Z6967 u70 70),Z2058,Z2058⟩,⟨Z2946,Z7492,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5233 u87 87) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1434 u20 20),(R Z6286 u16 16),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u107 Z2240 107),Z7098,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3276 64),Z7633,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3598,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1039 84) u116 116),(R (R (R Z5584 u87 87) u124 124) u126 126),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1626,(R Z6748 u16 16),Z1626,Z1626⟩,⟨(R u49 Z2528 49),(R Z7298 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3861,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1153,(R (R Z5756 u96 96) u112 112),Z1153,Z1153⟩,⟨(R u109 Z1925 109),(R Z6905 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2787,Z7411,Z2787,Z2787⟩⟩,⟨⟨(R Z484 u14 14),(R Z4887 u126 126),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1318,(R (R Z5867 u112 112) u124 124),Z1318,Z1318⟩,⟨Z2087,(R Z6992 u70 70),Z2087,Z2087⟩,⟨(R u43 Z3009 43),Z7529,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R (R Z5274 u96 96) u124 124),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1496,Z6366,Z1496,Z1496⟩,⟨(R u45 Z2299 45),Z7139,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3326,Z7656,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1078,(R Z5639 u90 90),Z1078,Z1078⟩,⟨Z1742,Z6782,Z1742,Z1742⟩,⟨(R u49 Z2579 49),(R Z7322 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4570 u96 96) u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1201,(R (R Z5777 u96 96) u126 126),Z1201,Z1201⟩,⟨Z1981,(R (R (R Z6927 u16 16) u70 70) u116 116),Z1981,Z1981⟩,⟨Z2841,Z7432,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z548 107),(R Z4983 u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1382,(R Z6042 u70 70),Z1382,Z1382⟩,⟨Z2155,(R Z7018 u70 70),Z2155,Z2155⟩,⟨(R u109 Z3143 109),Z7568,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z774,(R Z5419 u87 87),Z774,Z774⟩,⟨Z1517,Z6458,Z1517,Z1517⟩,⟨(R u109 Z2322 109),(R Z7186 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3395,(R Z7692 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3756,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1104,(R Z5675 u112 112),Z1104,Z1104⟩,⟨Z1807,Z6833,Z1807,Z1807⟩,⟨(R u49 Z2688 49),(R Z7341 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z372,Z4747,Z372,Z372⟩,⟨(R u84 Z1246 84),(R Z5797 u112 112),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2029,(R Z6948 u70 70),Z2029,Z2029⟩,⟨Z2870,(R Z7456 u116 116),Z2870,Z2870⟩⟩,⟨⟨Z604,Z5021,Z604,Z604⟩,⟨Z1404,Z6154,Z1404,Z1404⟩,⟨(R u43 Z2214 43),(R Z7059 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3255,Z7597,Z3255,Z3255⟩⟩,⟨⟨(R Z904 u20 20),Z5473,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1543 u14 14),Z6564,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7217,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3488,(R Z7736 u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3555,Z7783,(R u65 Z24 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z5546 u87 87) u96 96) u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1588,(R Z6719 u70 70),Z1588,Z1588⟩,⟨(R u113 Z2512 113),Z7258,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3813,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1136,Z5726,Z1136,Z1136⟩,⟨Z1881,(R Z6886 u70 70),Z1881,Z1881⟩,⟨Z2763,(R (R Z7378 u16 16) u116 116),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z440 65),(R Z4860 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1305 u90 90),(R (R Z5854 u112 112) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2064,(R Z6973 u70 70),Z2064,Z2064⟩,⟨Z2962,Z7501,Z2962,Z2962⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z5245 u90 90) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1466,Z6306,Z1466,Z1466⟩,⟨(R u43 Z2245 43),Z7109,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3280 64),Z7640,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,(R (R Z5595 u90 90) u124 124),Z1044,Z1044⟩,⟨(R u64 Z1632 64),Z6762,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2532 49),(R (R Z7302 u16 16) u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z306,Z3875,Z306,Z306⟩,⟨Z1157,(R Z5761 u96 96),Z1157,Z1157⟩,⟨Z1939,(R Z6913 u70 70),Z1939,Z1939⟩,⟨Z2810,Z7415,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z498 78),(R Z4894 u112 112),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1322,(R (R Z5872 u124 124) u126 126),Z1322,Z1322⟩,⟨(R Z2096 u112 112),(R Z6997 u70 70),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u107 Z3041 107),(R Z7534 u116 116),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z746 u16 16),(R Z5287 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,Z6402,Z1500,Z1500⟩,⟨(R u45 Z2308 45),Z7150,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3352,Z7665,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1091 u87 87),(R (R Z5647 u90 90) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1768,Z6791,Z1768,Z1768⟩,⟨(R u113 Z2616 113),(R (R Z7327 u16 16) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4581 u96 96) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1209,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1209,Z1209⟩,⟨(R Z1992 u70 70),(R Z6933 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2847,Z7438,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z557 107),Z4993,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1388,(R Z6054 u70 70),Z1388,Z1388⟩,⟨Z2178,(R (R Z7029 u70 70) u116 116),Z2178,Z2178⟩,⟨(R u109 Z3151 109),Z7574,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z805 78),(R Z5432 u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1521,Z6496,Z1521,Z1521⟩,⟨(R u109 Z2326 109),Z7191,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3413,Z7703,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3761,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1108,(R Z5688 u112 112),Z1108,Z1108⟩,⟨(R u107 Z1827 107),Z6844,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2713 113),(R Z7349 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z386,(R Z4779 u112 112),Z386,Z386⟩,⟨Z1257,(R Z5811 u124 124),Z1257,Z1257⟩,⟨Z2041,(R (R Z6954 u70 70) u116 116),Z2041,Z2041⟩,⟨(R (R Z2888 u116 116) u128 128),Z7461,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨Z609,(R Z5042 u112 112),Z609,Z609⟩,⟨Z1412,Z6186,Z1412,Z1412⟩,⟨(R u107 Z2226 107),(R (R Z7063 u16 16) u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3262 u128 128),Z7601,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z908,(R Z5485 u124 124),Z908,Z908⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z6586,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7228,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3495,Z7742,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7788 u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z1023 84),(R (R Z5550 u87 87) u96 96),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1610,(R Z6727 u70 70),Z1610,Z1610⟩,⟨(R u113 Z2518 113),Z7276,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1144 u70 70),(R (R Z5744 u112 112) u124 124),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1887 u116 116),(R Z6891 u70 70),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2776,(R (R Z7388 u16 16) u116 116),Z2776,Z2776⟩⟩,⟨⟨Z459,(R Z4864 u96 96),Z459,Z459⟩,⟨Z1310,(R Z5858 u126 126),Z1310,Z1310⟩,⟨Z2068,(R Z6978 u70 70),Z2068,Z2068⟩,⟨(R (R Z2993 u124 124) u126 126),Z7508,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z703 78),(R Z5258 u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1477,Z6314,Z1477,Z1477⟩,⟨(R u43 Z2249 43),Z7125,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3284 64),Z7645,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1057,(R (R Z5613 u90 90) u96 96),Z1057,Z1057⟩,⟨(R u64 Z1643 64),(R Z6768 u16 16),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2556 113),(R Z7307 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z320,Z4338,Z320,Z320⟩,⟨Z1161,(R (R Z5765 u96 96) u124 124),Z1161,Z1161⟩,⟨Z1956,(R (R Z6919 u16 16) u70 70),Z1956,Z1956⟩,⟨Z2819,Z7421,Z2819,Z2819⟩⟩,⟨⟨Z512,(R Z4899 u126 126),Z512,Z512⟩,⟨Z1326,Z5978,Z1326,Z1326⟩,⟨Z2102,(R Z7003 u70 70),Z2102,Z2102⟩,⟨(R u64 Z3053 64),(R Z7547 u116 116),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z750,(R Z5296 u126 126),Z750,Z750⟩,⟨Z1506,Z6418,Z1506,Z1506⟩,⟨(R u45 Z2312 45),(R Z7175 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3372,(R Z7673 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3694,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,(R Z5661 u126 126),Z1096,Z1096⟩,⟨Z1775,Z6808,Z1775,Z1775⟩,⟨Z2649,(R Z7333 u16 16),Z2649,Z2649⟩⟩,⟨⟨Z356,(R (R Z4698 u112 112) u124 124),Z356,Z356⟩,⟨(R Z1223 u20 20),(R Z5785 u96 96),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1996,(R Z6937 u70 70),Z1996,Z1996⟩,⟨Z2853,Z7444,Z2853,Z2853⟩⟩,⟨⟨(R Z587 u16 16),(R Z5000 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1392,(R Z6066 u70 70),Z1392,Z1392⟩,⟨Z2198,Z7041,Z2198,Z2198⟩,⟨(R u64 Z3173 64),(R Z7583 u116 116),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5440 u90 90) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1528,Z6518,Z1528,Z1528⟩,⟨(R u45 Z2330 45),Z7196,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3433,Z7719,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3767,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1112,(R (R Z5700 u112 112) u126 126),Z1112,Z1112⟩,⟨Z1837,(R Z6851 u116 116),Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R Z7355 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z396,(R (R Z4816 u87 87) u96 96),Z396,Z396⟩,⟨Z1270,(R Z5823 u112 112),Z1270,Z1270⟩,⟨Z2047,(R Z6959 u70 70),Z2047,Z2047⟩,⟨(R (R Z2892 u116 116) u128 128),Z7475,(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨Z614,(R (R Z5054 u124 124) u126 126),Z614,Z614⟩,⟨Z1417,Z6218,Z1417,Z1417⟩,⟨(R u107 Z2230 107),Z7073,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3268 64),Z7614,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5506 u124 124) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1575,Z6630,Z1575,Z1575⟩,⟨(R Z2457 u16 16),Z7236,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3501,(R Z7754 u116 116),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27835 ok27835)
