import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s32975 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 210267) (lf 8386822664648746) (lf 3589)) (node (lf 10633245832530958) (lf 34145369166) (lf 10633245832530958) (lf 10633245832530958)) (node (lf 15187876425) (lf 17488603052090) (lf 15187876425) (lf 15187876425)) (node (lf 34557255405) (lf 8388192490790920) (lf 34557255405) (lf 34557255405))) (node (node (lf 27022135943) (lf 83514) (lf 16798721298488) (lf 27022135943)) (node (lf 15986880039) (lf 17074682392688) (lf 15986880039) (lf 15986880039)) (node (lf 63003) (lf 14527763619852) (lf 63003) (lf 63003)) (node (lf 66973415) (lf 6909212438330380) (lf 66973415) (lf 66973415))) (node (node (lf 7471476828873860) (lf 12531146714164) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 17480567057566) (lf 17074683965552) (lf 17480567057566) (lf 17480567057566)) (node (lf 64346853) (lf 14525087119402) (lf 64346853) (lf 64346853)) (node (lf 13449173917031486) (lf 9019451219403796) (lf 13449173917031486) (lf 13449173917031486))) (node (node (lf 5299825134215644166) (lf 32256352296) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 20223499) (lf 17350626701358) (lf 20223499) (lf 20223499)) (node (lf 65918635) (lf 17623919951980) (lf 65918635) (lf 65918635)) (node (lf 217373) (lf 8601226628356132) (lf 217373) (lf 217373)))) (node (node (node (lf 83595) (lf 204137) (lf 8601227433662506) (lf 83595)) (node (lf 32662973107) (lf 50412696) (lf 32662973107) (lf 32662973107)) (node (lf 124627) (lf 8880507415730248) (lf 124627) (lf 124627)) (node (lf 30729779) (lf 6274107029604364) (lf 30729779) (lf 30729779))) (node (node (lf 44898955) (lf 66160252) (lf 8317006091683900) (lf 44898955)) (node (lf 16255315509) (lf 26885001262) (lf 16255315509) (lf 16255315509)) (node (lf 8811378329097370) (lf 15349713500174) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 34559349465) (lf 8390117173024780) (lf 34559349465) (lf 34559349465))) (node (node (lf 20574709896) (lf 33874083964) (lf 20574709896) (lf 20574709896)) (node (lf 5840188786643076100) (lf 16515252384808) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62770855) (lf 14525089216562) (lf 62770855) (lf 62770855)) (node (lf 17347443313) (lf 9023986704902164) (lf 17347443313) (lf 17347443313))) (node (node (lf 14107824679) (lf 24474840116) (lf 14107824679) (lf 14107824679)) (node (lf 11688643994617868) (lf 17068247281716) (lf 11688643994617868) (lf 11688643994617868)) (node (lf 34019330765) (lf 5991119685426184) (lf 34019330765) (lf 34019330765)) (node (lf 211245) (lf 13078997004326) (lf 211245) (lf 211245)))) (node (node (node (lf 37032581) (lf 203659) (lf 9020142440708146) (lf 37032581)) (node (lf 15717393957) (lf 33862776878) (lf 15717393957) (lf 15717393957)) (node (lf 42567) (lf 14522125405192) (lf 42567) (lf 42567)) (node (lf 34022484723) (lf 8174200575511564) (lf 34022484723) (lf 34022484723))) (node (node (lf 9505146761122822) (lf 22591388712) (lf 9023579756747836) (lf 9505146761122822)) (node (lf 5660817894048289818) (lf 13768364429366) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 6381115388755739682) (lf 16246155302932) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17488635880682) (lf 8386131711779854) (lf 17488635880682) (lf 17488635880682))) (node (node (lf 21381328527) (lf 98456) (lf 21381328527) (lf 21381328527)) (node (lf 60661447) (lf 13768073439278) (lf 60661447) (lf 60661447)) (node (lf 33483510503) (lf 14527776202812) (lf 33483510503) (lf 33483510503)) (node (lf 34560406257) (lf 6626916047021092) (lf 34560406257) (lf 34560406257))) (node (node (lf 15490603) (lf 33870641206) (lf 15490603) (lf 15490603)) (node (lf 8318658068976836) (lf 8953347377258548) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 6597218146260130862) (lf 6626362533106696) (lf 6597218146260130862) (lf 6597218146260130862)) (node (lf 210235) (lf 7331840713066534) (lf 210235) (lf 210235)))) (node (node (node (lf 43848327) (lf 211867) (lf 16243057784888) (lf 43848327)) (node (lf 24340417173) (lf 26883428410) (lf 24340417173) (lf 24340417173)) (node (lf 102039) (lf 15972884860936) (lf 102039) (lf 102039)) (node (lf 8883537143515348) (lf 6697281570497548) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 76309) (lf 33874066556) (lf 8600957656027216) (lf 76309)) (node (lf 66157236) (lf 27699264590) (lf 66157236) (lf 66157236)) (node (lf 8530729332999330) (lf 17620549042212) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 34021432029) (lf 7329639273875476) (lf 34021432029) (lf 34021432029))) (node (node (lf 84517) (lf 53558348) (lf 84517) (lf 84517)) (node (lf 31327621829) (lf 34124362798) (lf 31327621829) (lf 31327621829)) (node (lf 8742248285587624) (lf 16246167885892) (lf 8742248285587624) (lf 8742248285587624)) (node (lf 209815) (lf 6909078220601380) (lf 209815) (lf 209815))) (node (node (lf 28604965) (lf 66158716) (lf 28604965) (lf 28604965)) (node (lf 27836386959) (lf 8953897401511990) (lf 27836386959) (lf 27836386959)) (node (lf 15195757161) (lf 17610473238536) (lf 15195757161) (lf 15195757161)) (node (lf 214345) (lf 8597241703982122) (lf 214345) (lf 214345))))) (node (node (node (node (lf 9735) (lf 213345) (lf 7331428933073962) (lf 9735)) (node (lf 123048) (lf 34146942036) (lf 123048) (lf 123048)) (node (lf 28105874121) (lf 17070129475662) (lf 28105874121) (lf 28105874121)) (node (lf 67494639) (lf 9023435338471432) (lf 67494639) (lf 67494639))) (node (node (lf 27022144137) (lf 98371) (lf 17623895038008) (lf 27022144137)) (node (lf 5588619561984091158) (lf 17488072998008) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 113355) (lf 16246153205772) (lf 113355) (lf 113355)) (node (lf 127609) (lf 8386956077071372) (lf 127609) (lf 127609))) (node (node (lf 14429703) (lf 24470385718) (lf 14429703) (lf 14429703)) (node (lf 50691773) (lf 17488074570872) (lf 50691773) (lf 50691773)) (node (lf 64342693) (lf 14526160865322) (lf 64342693) (lf 64342693)) (node (lf 34560925375) (lf 16787446984724) (lf 34560925375) (lf 34560925375))) (node (node (lf 31052354215) (lf 47212590) (lf 31052354215) (lf 31052354215)) (node (lf 53843595) (lf 7190143030029364) (lf 53843595) (lf 53843595)) (node (lf 29678181) (lf 5216926054750216) (lf 29678181) (lf 29678181)) (node (lf 199973) (lf 11704605889574) (lf 199973) (lf 199973)))) (node (node (node (lf 6836920372497540) (lf 203117) (lf 14317562916914) (lf 6836920372497540)) (node (lf 8527149196461202) (lf 33327493240) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 11970669802988612) (lf 8953900354302028) (lf 11970669802988612) (lf 11970669802988612)) (node (lf 65922739) (lf 7329638200133644) (lf 65922739) (lf 65922739))) (node (node (lf 53288587) (lf 51199128) (lf 8177093236006972) (lf 53288587)) (node (lf 10985778093516840) (lf 33327476782) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 33880910028) (lf 16246153730062) (lf 33880910028) (lf 33880910028)) (node (lf 17144231350488) (lf 9023985631160332) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 29031214216) (lf 17483252431956) (lf 29031214216) (lf 29031214216)) (node (lf 30789702341) (lf 8739490753450024) (lf 30789702341) (lf 30789702341)) (node (lf 119401) (lf 28369254456) (lf 119401) (lf 119401)) (node (lf 33881713) (lf 6274522567693348) (lf 33881713) (lf 33881713))) (node (node (lf 14103628297) (lf 28501387316) (lf 14103628297) (lf 14103628297)) (node (lf 27567950477) (lf 8458017385254964) (lf 27567950477) (lf 27567950477)) (node (lf 17349582640332) (lf 8383657005292552) (lf 17349582640332) (lf 17349582640332)) (node (lf 219439) (lf 6697972254930982) (lf 219439) (lf 219439)))) (node (node (node (lf 39131781) (lf 215971) (lf 9020279879662642) (lf 39131781)) (node (lf 15719494197) (lf 25817067572) (lf 15719494197) (lf 15719494197)) (node (lf 111315) (lf 14523736024072) (lf 111315) (lf 111315)) (node (lf 34021435061) (lf 9018625511934988) (lf 34021435061) (lf 34021435061))) (node (node (lf 14177456166022) (lf 24470436918) (lf 8598481338927166) (lf 14177456166022)) (node (lf 16021045) (lf 17066899337270) (lf 16021045) (lf 16021045)) (node (lf 117443) (lf 15347303339044) (lf 117443) (lf 117443)) (node (lf 17346910781) (lf 6697969033705486) (lf 17346910781) (lf 17346910781))) (node (node (lf 15281266963606) (lf 55652436) (lf 15281266963606) (lf 15281266963606)) (node (lf 14112034373) (lf 17066620905518) (lf 14112034373) (lf 14112034373)) (node (lf 33481412265) (lf 16246165788732) (lf 33481412265) (lf 33481412265)) (node (lf 17695063011568) (lf 8315765919867940) (lf 17695063011568) (lf 17695063011568))) (node (node (lf 44909706) (lf 54041658) (lf 44909706) (lf 44909706)) (node (lf 8318657665534092) (lf 17066889344054) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 34288819943) (lf 8174474916549640) (lf 34288819943) (lf 34288819943)) (node (lf 219451) (lf 8599302751428646) (lf 219451) (lf 219451)))) (node (node (node (lf 52240007) (lf 219519) (lf 14319173532728) (lf 52240007)) (node (lf 32932981413) (lf 33862776890) (lf 32932981413) (lf 32932981413)) (node (lf 45653) (lf 15346491738124) (lf 45653) (lf 45653)) (node (lf 8883330578753716) (lf 13075507343372) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 22309397) (lf 26219669550) (lf 9023448223373416) (lf 22309397)) (node (lf 17062196791) (lf 34141715582) (lf 17062196791) (lf 17062196791)) (node (lf 27576901) (lf 28363485222) (lf 27576901) (lf 27576901)) (node (lf 9024618900871388) (lf 6626089265810452) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 30783394469) (lf 65092728) (lf 30783394469) (lf 30783394469)) (node (lf 31329723081) (lf 33336389678) (lf 31329723081) (lf 31329723081)) (node (lf 8742248285049000) (lf 16385220598864) (lf 8742248285049000) (lf 8742248285049000)) (node (lf 200969) (lf 8386821859342372) (lf 200969) (lf 200969))) (node (node (lf 8468059687) (lf 28506630216) (lf 8468059687) (lf 8468059687)) (node (lf 7825252091006094) (lf 33336389690) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195755089) (lf 8175711867140104) (lf 15195755089) (lf 15195755089)) (node (lf 218445) (lf 13491852308522) (lf 218445) (lf 218445))))) (node (node (node (node (lf 75397) (lf 220075) (lf 9020278805920810) (lf 75397)) (node (lf 91699) (lf 33887942776) (lf 91699) (lf 91699)) (node (lf 28105611464) (lf 17345812691028) (lf 28105611464) (lf 28105611464)) (node (lf 67494637) (lf 6694807669316620) (lf 67494637) (lf 67494637))) (node (node (lf 13766483841670) (lf 54101582) (lf 7331431348993084) (lf 13766483841670)) (node (lf 25683644055) (lf 25813924904) (lf 25683644055) (lf 25683644055)) (node (lf 128735) (lf 17611010123276) (lf 128735) (lf 128735)) (node (lf 17345860153) (lf 8316999649232908) (lf 17345860153) (lf 17345860153))) (node (node (lf 48050839) (lf 17068650459190) (lf 48050839) (lf 48050839)) (node (lf 34410429628) (lf 16515252378664) (lf 34410429628) (lf 34410429628)) (node (lf 27577895) (lf 15972893773866) (lf 27577895) (lf 27577895)) (node (lf 34290392767) (lf 8175713477752852) (lf 34290392767) (lf 34290392767))) (node (node (lf 15828072088710) (lf 52465710) (lf 15828072088710) (lf 15828072088710)) (node (lf 10891859525) (lf 25817019444) (lf 10891859525) (lf 10891859525)) (node (lf 32823885) (lf 9638995040264) (lf 32823885) (lf 32823885)) (node (lf 208165) (lf 7330054006658086) (lf 208165) (lf 208165)))) (node (node (node (lf 9703941) (lf 205711) (lf 16791473516594) (lf 9703941)) (node (lf 8202250803) (lf 14591117535272) (lf 8202250803) (lf 8202250803)) (node (lf 8600134121530564) (lf 8883536441438320) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 15733664309) (lf 8596275604768780) (lf 15733664309) (lf 15733664309))) (node (node (lf 72205) (lf 51216536) (lf 8319479992864828) (lf 72205)) (node (lf 21456597837864) (lf 13768095993908) (lf 21456597837864) (lf 21456597837864)) (node (lf 66129) (lf 14521860114452) (lf 66129) (lf 66129)) (node (lf 33356411) (lf 6626088460504078) (lf 33356411) (lf 33356411))) (node (node (lf 41760403) (lf 17488084270200) (lf 41760403) (lf 41760403)) (node (lf 8036632798268098) (lf 8740315387177000) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 16270021161) (lf 29985120312) (lf 16270021161) (lf 16270021161)) (node (lf 33878641) (lf 6907841270010916) (lf 33878641) (lf 33878641))) (node (node (lf 61166247) (lf 34138553396) (lf 61166247) (lf 61166247)) (node (lf 28105345677) (lf 8458292263163956) (lf 28105345677) (lf 28105345677)) (node (lf 15195756111) (lf 6625950216243208) (lf 15195756111) (lf 15195756111)) (node (lf 219445) (lf 8316453383075878) (lf 219445) (lf 219445)))) (node (node (node (lf 51718789) (lf 211325) (lf 9023166097707058) (lf 51718789)) (node (lf 8201194005) (lf 24467502134) (lf 8201194005) (lf 8201194005)) (node (lf 111255) (lf 15349711927304) (lf 111255) (lf 111255)) (node (lf 34022484661) (lf 6696731814679564) (lf 34022484661) (lf 34022484661))) (node (node (lf 75283) (lf 50415262) (lf 8601230118017086) (lf 75283)) (node (lf 32799291) (lf 26885001274) (lf 32799291) (lf 32799291)) (node (lf 118467) (lf 29973573668) (lf 118467) (lf 118467)) (node (lf 13378874296031292) (lf 8316450161850382) (lf 13378874296031292) (lf 13378874296031292))) (node (node (lf 18979) (lf 66662526) (lf 18979) (lf 18979)) (node (lf 14112033289) (lf 14592978742318) (lf 14112033289) (lf 14112033289)) (node (lf 33481411273) (lf 16797532219452) (lf 33481411273) (lf 33481411273)) (node (lf 17694793523392) (lf 12941289091108) (lf 17694793523392) (lf 17694793523392))) (node (node (lf 31451858058) (lf 66123834) (lf 31451858058) (lf 31451858058)) (node (lf 14919441935) (lf 17068247806006) (lf 14919441935) (lf 14919441935)) (node (lf 34288291535) (lf 9018899852973064) (lf 34288291535) (lf 34288291535)) (node (lf 209815) (lf 9023439365003302) (lf 209815) (lf 209815)))) (node (node (node (lf 70153) (lf 80963) (lf 17617720998968) (lf 70153)) (node (lf 16792832795812) (lf 32262664304) (lf 16792832795812) (lf 16792832795812)) (node (lf 56994505) (lf 14523737072652) (lf 56994505) (lf 56994505)) (node (lf 31780407) (lf 17611010109452) (lf 31780407) (lf 31780407))) (node (node (lf 28635900563) (lf 50365998) (lf 28635900563) (lf 28635900563)) (node (lf 11197297449266222) (lf 16520096309324) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 28625445) (lf 15971282112550) (lf 28625445) (lf 28625445)) (node (lf 8918858818762940) (lf 6907839122527252) (lf 8918858818762940) (lf 8918858818762940))) (node (node (lf 15690632610948) (lf 24203257896) (lf 15690632610948) (lf 15690632610948)) (node (lf 7614145052117128) (lf 17481623703598) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29152811) (lf 16386432490600) (lf 29152811) (lf 29152811)) (node (lf 197903) (lf 9020278000614436) (lf 197903) (lf 197903))) (node (node (lf 14914706987) (lf 34143796296) (lf 14914706987) (lf 14914706987)) (node (lf 107089) (lf 16519547359290) (lf 107089) (lf 107089)) (node (lf 17343765073) (lf 9020136803563528) (lf 17343765073) (lf 17343765073)) (node (lf 201041) (lf 16378081341482) (lf 201041) (lf 201041))))) (node (node (node (node (lf 75399) (lf 209251) (lf 8319477576945706) (lf 75399)) (node (lf 5514450355327091730) (lf 41496622) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 32267147464) (lf 17350644529272) (lf 32267147464) (lf 32267147464)) (node (lf 67494609) (lf 10189287729164) (lf 67494609) (lf 67494609))) (node (node (lf 11279883) (lf 63014512) (lf 8598068753628220) (lf 11279883)) (node (lf 16930540709014) (lf 24200636462) (lf 16930540709014) (lf 16930540709014)) (node (lf 108187) (lf 14522663851022) (lf 108187) (lf 108187)) (node (lf 6777925770114281528) (lf 8317824282959884) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 48049799) (lf 33337176122) (lf 48049799) (lf 48049799)) (node (lf 102083) (lf 8949222598010920) (lf 102083) (lf 102083)) (node (lf 61198023) (lf 16385210637354) (lf 61198023) (lf 61198023)) (node (lf 9024755801373886) (lf 9020138414176276) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 7661178405) (lf 62971950) (lf 7661178405) (lf 7661178405)) (node (lf 10891856397) (lf 16516862997556) (lf 10891856397) (lf 10891856397)) (node (lf 34019333837) (lf 7327988395808776) (lf 34019333837) (lf 34019333837)) (node (lf 207143) (lf 12254361707558) (lf 207143) (lf 207143)))) (node (node (node (lf 18094597) (lf 218023) (lf 8175717504284722) (lf 18094597)) (node (lf 8201201189) (lf 50409518) (lf 8201201189) (lf 8201201189)) (node (lf 8600133718083732) (lf 15343269451784) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 16807930421) (lf 6626088192068620) (lf 16807930421) (lf 16807930421))) (node (node (lf 53549706) (lf 33328803960) (lf 8390123615475772) (lf 53549706)) (node (lf 8471209515) (lf 17341508810804) (lf 8471209515) (lf 8471209515)) (node (lf 51779) (lf 28358766612) (lf 51779) (lf 51779)) (node (lf 66451187) (lf 8174475721856014) (lf 66451187) (lf 66451187))) (node (node (lf 31253) (lf 77870) (lf 31253) (lf 31253)) (node (lf 8036632797480068) (lf 8953895522463784) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 6489131342348980264) (lf 31733897272) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 34560932545) (lf 8385584908751908) (lf 34560932545) (lf 34560932545))) (node (node (lf 31317117577) (lf 27428165686) (lf 31317117577) (lf 31317117577)) (node (lf 31867640517) (lf 8458842018981940) (lf 31867640517) (lf 31867640517)) (node (lf 15195741743) (lf 6626087655197704) (lf 15195741743) (lf 15195741743)) (node (lf 201017) (lf 7331428396203046) (lf 201017) (lf 201017)))) (node (node (node (lf 3936775) (lf 217469) (lf 13081949796408) (lf 3936775)) (node (lf 5552520258781471764) (lf 14592996583478) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 114375) (lf 15350785673224) (lf 114375) (lf 114375)) (node (lf 34021427925) (lf 8315212942824460) (lf 34021427925) (lf 34021427925))) (node (node (lf 40709779) (lf 32255065200) (lf 9021519246172228) (lf 40709779)) (node (lf 34007775925) (lf 32253730874) (lf 34007775925) (lf 34007775925)) (node (lf 120483) (lf 15972892200996) (lf 120483) (lf 120483)) (node (lf 34023008957) (lf 5992633124538388) (lf 34023008957) (lf 34023008957))) (node (node (lf 84643) (lf 47791158) (lf 84643) (lf 84643)) (node (lf 31325523653) (lf 27669328942) (lf 31325523653) (lf 31325523653)) (node (lf 33483510441) (lf 16247776925758) (lf 33483510441) (lf 33483510441)) (node (lf 201607) (lf 16377276035108) (lf 201607) (lf 201607))) (node (node (lf 16012813) (lf 54100046) (lf 16012813) (lf 16012813)) (node (lf 11759150178274318) (lf 8880504999811126) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 17487022118094) (lf 12937530994696) (lf 17487022118094) (lf 17487022118094)) (node (lf 202053) (lf 6697285597029418) (lf 202053) (lf 202053)))) (node (node (node (lf 18151616025094) (lf 47269428) (lf 16795500060728) (lf 18151616025094)) (node (lf 8470687283) (lf 14045656684616) (lf 8470687283) (lf 8470687283)) (node (lf 56988313) (lf 15349712975884) (lf 56988313) (lf 56988313)) (node (lf 65400551) (lf 8175712404011020) (lf 65400551) (lf 65400551))) (node (node (lf 28635900549) (lf 33865660462) (lf 28635900549) (lf 28635900549)) (node (lf 34276212383) (lf 17482437426254) (lf 34276212383) (lf 34276212383)) (node (lf 62247653) (lf 16385209588774) (lf 62247653) (lf 62247653)) (node (lf 13449243308649582) (lf 6697282644239380) (lf 13449243308649582) (lf 13449243308649582))) (node (node (lf 7394316839) (lf 26887622696) (lf 7394316839) (lf 7394316839)) (node (lf 8177645701662856) (lf 17070915889198) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248619) (lf 16386969361516) (lf 62248619) (lf 62248619)) (node (lf 205077) (lf 8319476771639332) (lf 205077) (lf 205077))) (node (node (lf 14910508559) (lf 33339535436) (lf 14910508559) (lf 14910508559)) (node (lf 21274185) (lf 17349552955450) (lf 21274185) (lf 21274185)) (node (lf 12956660217206864) (lf 7331836686534664) (lf 12956660217206864) (lf 12956660217206864)) (node (lf 218453) (lf 6909079025907754) (lf 218453) (lf 218453)))))) (node (node (node (node (node (lf 5637) (lf 212315) (lf 8597928898754602) (lf 5637)) (node (lf 63275689) (lf 32267886676) (lf 63275689) (lf 63275689)) (node (lf 29663821) (lf 14595422988360) (lf 29663821) (lf 29663821)) (node (lf 32409246417) (lf 8599298724896776) (lf 32409246417) (lf 32409246417))) (node (node (lf 22722974341) (lf 99898) (lf 17623358165048) (lf 22722974341)) (node (lf 8470160935) (lf 17349560301680) (lf 8470160935) (lf 8470160935)) (node (lf 23793335047194) (lf 15352397340684) (lf 23793335047194) (lf 23793335047194)) (node (lf 66973367) (lf 7331424906542092) (lf 66973367) (lf 66973367))) (node (node (lf 14592727393412) (lf 13424772803636) (lf 14592727393412) (lf 14592727393412)) (node (lf 34141732510) (lf 17349561874544) (lf 34141732510) (lf 34141732510)) (node (lf 62245573) (lf 15349720840234) (lf 62245573) (lf 62245573)) (node (lf 34560931575) (lf 12939141607444) (lf 34560931575) (lf 34560931575))) (node (node (lf 5299825683971458054) (lf 33330098216) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5948486421909898250) (lf 17488066179118) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 61707947) (lf 17624188387438) (lf 61707947) (lf 61707947)) (node (lf 218397) (lf 9023439096567844) (lf 218397) (lf 218397)))) (node (node (node (lf 99979) (lf 207209) (lf 9023439901874218) (lf 99979)) (node (lf 32662972051) (lf 26885042248) (lf 32662972051) (lf 32662972051)) (node (lf 108179) (lf 8950876160432200) (lf 108179) (lf 108179)) (node (lf 65923827) (lf 11288799365132) (lf 65923827) (lf 65923827))) (node (node (lf 53287563) (lf 66668158) (lf 8387374836385852) (lf 53287563)) (node (lf 16255315497) (lf 27421874222) (lf 16255315497) (lf 16255315497)) (node (lf 58043085) (lf 15349981936654) (lf 58043085) (lf 58043085)) (node (lf 9024343486091480) (lf 8601223407130636) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 14863981684872) (lf 34142519422) (lf 14863981684872) (lf 14863981684872)) (node (lf 5840189336398889988) (lf 14182026091560) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64868007) (lf 14526162962482) (lf 64868007) (lf 64868007)) (node (lf 33881725) (lf 5992772710976548) (lf 33881725) (lf 33881725))) (node (node (lf 14103629321) (lf 47215668) (lf 14103629321) (lf 14103629321)) (node (lf 31864494795) (lf 17343125190708) (lf 31864494795) (lf 31864494795)) (node (lf 8882986311862476) (lf 6624438387743752) (lf 8882986311862476) (lf 8882986311862476)) (node (lf 216365) (lf 14315952304166) (lf 216365) (lf 216365)))) (node (node (node (lf 39129733) (lf 211321) (lf 7331430006815794) (lf 39129733)) (node (lf 15717393941) (lf 34131213358) (lf 15717393941) (lf 15717393941)) (node (lf 60999) (lf 15346759126024) (lf 60999) (lf 60999)) (node (lf 33484564181) (lf 8314938064915468) (lf 33484564181) (lf 33484564181))) (node (node (lf 27824823947) (lf 42810414) (lf 9023992073611324) (lf 27824823947)) (node (lf 5660817756472759322) (lf 14043242338358) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 118501) (lf 16795911120916) (lf 118501) (lf 118501)) (node (lf 129661) (lf 12938336301070) (lf 129661) (lf 129661))) (node (node (lf 25677346447) (lf 52506696) (lf 25677346447) (lf 25677346447)) (node (lf 54365831) (lf 14042952394798) (lf 54365831) (lf 54365831)) (node (lf 32407670473) (lf 15352409923644) (lf 32407670473) (lf 32407670473)) (node (lf 34560406209) (lf 6697284791723044) (lf 34560406209) (lf 34560406209))) (node (node (lf 15488523) (lf 34139077686) (lf 15488523) (lf 15488523)) (node (lf 7754883078391948) (lf 8953897133076532) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 6597710727469374510) (lf 6696731277808648) (lf 6597710727469374510) (lf 6597710727469374510)) (node (lf 212283) (lf 8317003138893862) (lf 212283) (lf 212283)))) (node (node (node (lf 52236935) (lf 213375) (lf 16380497262648) (lf 52236935)) (node (lf 32930883237) (lf 27420301370) (lf 32930883237) (lf 32930883237)) (node (lf 126615) (lf 16246152157192) (lf 126615) (lf 126615)) (node (lf 8883537143515316) (lf 8315762698642444) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 22293011) (lf 34142502014) (lf 9023170124238928) (lf 22293011)) (node (lf 33873296052) (lf 28504570964) (lf 33873296052) (lf 33873296052)) (node (lf 117349) (lf 17622159654948) (lf 117349) (lf 117349)) (node (lf 34021431997) (lf 8314801699702804) (lf 34021431997) (lf 34021431997))) (node (node (lf 13914661) (lf 54082638) (lf 13914661) (lf 13914661)) (node (lf 28104297097) (lf 26893914158) (lf 28104297097) (lf 28104297097)) (node (lf 8460291869348008) (lf 17620557430852) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 215971) (lf 7331290688813092) (lf 215971) (lf 215971))) (node (node (lf 28592653) (lf 66683006) (lf 28592653) (lf 28592653)) (node (lf 32132404879) (lf 27699223610) (lf 32132404879) (lf 32132404879)) (node (lf 17343766125) (lf 6697968228399112) (lf 17343766125) (lf 17343766125)) (node (lf 200011) (lf 9019454172193834) (lf 200011) (lf 200011))))) (node (node (node (node (lf 4650039322884967428) (lf 215393) (lf 8175853869497386) (lf 4650039322884967428)) (node (lf 123072) (lf 33348972656) (lf 123072) (lf 123072)) (node (lf 32401366733) (lf 17482446339150) (lf 32401366733) (lf 32401366733)) (node (lf 63299281) (lf 9023985094289416) (lf 63299281) (lf 63299281))) (node (node (lf 11565309168772) (lf 100032) (lf 17624163474488) (lf 11565309168772)) (node (lf 5588619561984085014) (lf 17488609868924) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 128733) (lf 16247763818508) (lf 128733) (lf 128733)) (node (lf 17345866345) (lf 8598062311177228) (lf 17345866345) (lf 17345866345))) (node (node (lf 40185491) (lf 25817597494) (lf 40185491) (lf 40185491)) (node (lf 34544647869) (lf 17488611441788) (lf 34544647869) (lf 34544647869)) (node (lf 60132005) (lf 14527771484202) (lf 60132005) (lf 60132005)) (node (lf 34291445487) (lf 17612083851284) (lf 34291445487) (lf 34291445487))) (node (node (lf 31052353159) (lf 47737902) (lf 31052353159) (lf 31052353159)) (node (lf 61710027) (lf 8738255413472308) (lf 61710027) (lf 61710027)) (node (lf 16806894157) (lf 5779876012365832) (lf 16806894157) (lf 16806894157)) (node (lf 202021) (lf 6626366559638566) (lf 202021) (lf 202021)))) (node (node (node (lf 68101) (lf 197999) (lf 15966836650034) (lf 68101)) (node (lf 16654319568018) (lf 33864364156) (lf 16654319568018) (lf 16654319568018)) (node (lf 11968745254193172) (lf 8742244632813646) (lf 11968745254193172) (lf 11968745254193172)) (node (lf 8813030826419378) (lf 8174063136557068) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 44906123) (lf 42807342) (lf 8317830725410876) (lf 44906123)) (node (lf 21456597838900) (lf 33864349742) (lf 21456597838900) (lf 21456597838900)) (node (lf 114383) (lf 16247764342798) (lf 114383) (lf 114383)) (node (lf 17625670865112) (lf 5992632319232014) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 29031213192) (lf 17349571573872) (lf 29031213192) (lf 29031213192)) (node (lf 30791799493) (lf 8739765631359016) (lf 30791799493) (lf 30791799493)) (node (lf 16267922985) (lf 29979867192) (lf 16267922985) (lf 16267922985)) (node (lf 17346916977) (lf 11704337454116) (lf 17346916977) (lf 17346916977))) (node (node (lf 14107824649) (lf 32259498036) (lf 14107824649) (lf 14107824649)) (node (lf 31863445133) (lf 8880229853466676) (lf 31863445133) (lf 31863445133)) (node (lf 17349179197644) (lf 6624850704607240) (lf 17349179197644) (lf 17349179197644)) (node (lf 220463) (lf 6909078489036838) (lf 220463) (lf 220463)))) (node (node (node (lf 43326085) (lf 219513) (lf 8317829383233586) (lf 43326085)) (node (lf 7664323093) (lf 13768094421044) (lf 7664323093) (lf 7664323093)) (node (lf 114393) (lf 28355620872) (lf 114393) (lf 114393)) (node (lf 32947153589) (lf 6274519346467852) (lf 32947153589) (lf 32947153589))) (node (node (lf 27686409350) (lf 26220248118) (lf 8317830993846334) (lf 27686409350)) (node (lf 16793237045) (lf 17341777246262) (lf 16793237045) (lf 16793237045)) (node (lf 117411) (lf 14523743364132) (lf 117411) (lf 117411)) (node (lf 16807942717) (lf 6909075267811342) (lf 16807942717) (lf 16807942717))) (node (node (lf 15281266963598) (lf 62992496) (lf 15281266963598) (lf 15281266963598)) (node (lf 14114132549) (lf 17478939338798) (lf 14114132549) (lf 14114132549)) (node (lf 31333388969) (lf 16247776401468) (lf 31333388969) (lf 31333388969)) (node (lf 17695063011520) (lf 8386134664569892) (lf 17695063011520) (lf 17695063011520))) (node (node (lf 61429410) (lf 55617594) (lf 61429410) (lf 61429410)) (node (lf 8318658068973708) (lf 14182029761590) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 32409243343) (lf 8315212405953544) (lf 32409243343) (lf 32409243343)) (node (lf 220475) (lf 8319477040074790) (lf 220475) (lf 220475)))) (node (node (node (lf 43855495) (lf 205185) (lf 16243326221368) (lf 43855495)) (node (lf 32932981397) (lf 34131213370) (lf 32932981397) (lf 32932981397)) (node (lf 31765077) (lf 14522126453772) (lf 31765077) (lf 31765077)) (node (lf 8883537139837108) (lf 15961736376332) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 9716666117399556) (lf 24470383662) (lf 9023585662327912) (lf 9716666117399556)) (node (lf 17062196783) (lf 14045658257480) (lf 17062196783) (lf 17062196783)) (node (lf 27576869) (lf 29974097958) (lf 27576869) (lf 27576869)) (node (lf 9024618900871356) (lf 6274520420209684) (lf 9024618900871356) (lf 9024618900871356))) (node (node (lf 30780246661) (lf 66141308) (lf 30780246661) (lf 30780246661)) (node (lf 29180138121) (lf 33873262638) (lf 29180138121) (lf 29180138121)) (node (lf 120427) (lf 17622171189328) (lf 120427) (lf 120427)) (node (lf 204041) (lf 8597928093448228) (lf 204041) (lf 204041))) (node (node (lf 6319525391) (lf 32264740936) (lf 6319525391) (lf 6319525391)) (node (lf 8389164252632206) (lf 33873262650) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17343766097) (lf 8316449356544008) (lf 17343766097) (lf 17343766097)) (node (lf 210255) (lf 14316489175082) (lf 210255) (lf 210255))))) (node (node (node (node (lf 83589) (lf 197987) (lf 8598478654572586) (lf 83589)) (node (lf 7933291059) (lf 34156379256) (lf 7933291059) (lf 7933291059)) (node (lf 16520780028104) (lf 17074692878448) (lf 16520780028104) (lf 16520780028104)) (node (lf 63298257) (lf 8313288797461516) (lf 63298257) (lf 63298257))) (node (node (lf 13766483841668) (lf 55658068) (lf 8175856285416508) (lf 13766483841668)) (node (lf 33201942183) (lf 14178802244648) (lf 33201942183) (lf 33201942183)) (node (lf 114331) (lf 17622153363468) (lf 114331) (lf 114331)) (node (lf 6777925770117435480) (lf 8387368393934860) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 41758355) (lf 27423184954) (lf 41758355) (lf 41758355)) (node (lf 35395) (lf 17065010289704) (lf 35395) (lf 35395)) (node (lf 29150759) (lf 16246161070122) (lf 29150759) (lf 29150759)) (node (lf 9024756340350174) (lf 8316450967156756) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 8104935117636742) (lf 53516334) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 10891859469) (lf 13768073442356) (lf 10891859469) (lf 10891859469)) (node (lf 6561611630829422668) (lf 6624300948789256) (lf 6561611630829422668) (lf 6561611630829422668)) (node (lf 197927) (lf 8174478943081510) (lf 197927) (lf 197927)))) (node (node (node (lf 18092549) (lf 209263) (lf 17616110383154) (lf 18092549)) (node (lf 7664330277) (lf 24199063598) (lf 7664330277) (lf 7664330277)) (node (lf 7755433910044820) (lf 8953905186140272) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16808995413) (lf 9018488072980492) (lf 16808995413) (lf 16808995413))) (node (node (lf 39437) (lf 28496965716) (lf 8389848737566780) (lf 39437)) (node (lf 8471737907) (lf 14592729720884) (lf 8471737907) (lf 8471737907)) (node (lf 47278239824) (lf 15346493835284) (lf 47278239824) (lf 47278239824)) (node (lf 32831035) (lf 8385307078052878) (lf 32831035) (lf 32831035))) (node (node (lf 41760395) (lf 17488621141116) (lf 41760395) (lf 41760395)) (node (lf 7473132551373956) (lf 8882977021943848) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 16267907625) (lf 31193878584) (lf 16267907625) (lf 16267907625)) (node (lf 13519680638611568) (lf 7330053738222628) (lf 13519680638611568) (lf 13519680638611568))) (node (node (lf 31317118601) (lf 47739958) (lf 31317118601) (lf 31317118601)) (node (lf 31867642573) (lf 8739767241971764) (lf 31867642573) (lf 31867642573)) (node (lf 15195756079) (lf 7329637663262728) (lf 15195756079) (lf 15195756079)) (node (lf 213303) (lf 8386822127777830) (lf 213303) (lf 213303)))) (node (node (node (lf 51726981) (lf 212349) (lf 8601228507404338) (lf 51726981)) (node (lf 15719492133) (lf 25817591862) (lf 15719492133) (lf 15719492133)) (node (lf 108231) (lf 14525346642952) (lf 108231) (lf 108231)) (node (lf 33484557013) (lf 6907838048785420) (lf 33484557013) (lf 33484557013))) (node (node (lf 13380115) (lf 51216542) (lf 9023442586228798) (lf 13380115)) (node (lf 31285) (lf 27421874234) (lf 31285) (lf 31285)) (node (lf 118435) (lf 14525085546532) (lf 118435) (lf 118435)) (node (lf 34560407285) (lf 8386818906552334) (lf 34560407285) (lf 34560407285))) (node (node (lf 20003) (lf 44121128) (lf 20003) (lf 20003)) (node (lf 14114132489) (lf 17066889341998) (lf 14114132489) (lf 14114132489)) (node (lf 33481411241) (lf 17620555333692) (lf 33481411241) (lf 33481411241)) (node (lf 197891) (lf 13078728568868) (lf 197891) (lf 197891))) (node (node (lf 16012837) (lf 66649146) (lf 16012837) (lf 16012837)) (node (lf 11759150178276422) (lf 17343125714998) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 8953355324476622) (lf 12250335175688) (lf 8953355324476622) (lf 8953355324476622)) (node (lf 222127) (lf 8601364335746086) (lf 222127) (lf 222127)))) (node (node (node (lf 18147312929796) (lf 99998) (lf 14319978842168) (lf 18147312929796)) (node (lf 16792832795796) (lf 33336406136) (lf 16792832795796) (lf 16792832795796)) (node (lf 65385173) (lf 28356669452) (lf 65385173) (lf 65385173)) (node (lf 33353271) (lf 6697968765270028) (lf 33353271) (lf 33353271))) (node (node (lf 24333593221) (lf 32255041582) (lf 24333593221) (lf 24333593221)) (node (lf 21869721578542) (lf 17344730036300) (lf 21869721578542) (lf 21869721578542)) (node (lf 30722629) (lf 15972892725286) (lf 30722629) (lf 30722629)) (node (lf 9024618093459644) (lf 8596688995374100) (lf 9024618093459644) (lf 9024618093459644))) (node (node (lf 8034428933981316) (lf 24471694376) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 8177095005538440) (lf 17069842143278) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62773995) (lf 16798746208360) (lf 62773995) (lf 62773995)) (node (lf 206095) (lf 8317827504185380) (lf 206095) (lf 206095))) (node (node (lf 14910510607) (lf 27702369356) (lf 14910510607) (lf 14910510607)) (node (lf 10892384841) (lf 17069305270330) (lf 10892384841) (lf 10892384841)) (node (lf 17343763025) (lf 7331424369671176) (lf 17343763025) (lf 17343763025)) (node (lf 211285) (lf 16790399774762) (lf 211285) (lf 211285))))) (node (node (node (node (lf 83591) (lf 199017) (lf 8600952555753514) (lf 83591)) (node (lf 5516420955310679586) (lf 24200687668) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 43603) (lf 17488083483768) (lf 43603) (lf 43603)) (node (lf 9023792654438608) (lf 8172963624921100) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 19682827) (lf 65095288) (lf 9020281221839932) (lf 19682827)) (node (lf 16929599868054) (lf 24469072942) (lf 16929599868054) (lf 16929599868054)) (node (lf 128715) (lf 15347297571854) (lf 128715) (lf 128715)) (node (lf 6777925769845846072) (lf 9021511729979404) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 6414433838244998) (lf 34134096954) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 104131) (lf 12529508576296) (lf 104131) (lf 104131)) (node (lf 61197991) (lf 16795916888106) (lf 61197991) (lf 61197991)) (node (lf 8989227831901374) (lf 8600949602963476) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 5513169417) (lf 65073198) (lf 5513169417) (lf 5513169417)) (node (lf 14651005453) (lf 17066620908596) (lf 14651005453) (lf 14651005453)) (node (lf 34020383461) (lf 8172413332232200) (lf 34020383461) (lf 34020383461)) (node (lf 208167) (lf 6626916315456550) (lf 208167) (lf 208167)))) (node (node (node (lf 9710085) (lf 199029) (lf 8316454993688626) (lf 9710085)) (node (lf 8201201173) (lf 27420301358) (lf 8201201173) (lf 8201201173)) (node (lf 45651) (lf 15343537888264) (lf 45651) (lf 45651)) (node (lf 6705727369736931380) (lf 6696456936770572) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 27417449604) (lf 33865674876) (lf 8601229849581628) (lf 27417449604)) (node (lf 5658706694147429402) (lf 17478947765300) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 58983) (lf 14525081352212) (lf 58983) (lf 58983)) (node (lf 66451179) (lf 8596688190067726) (lf 66451179) (lf 66451179))) (node (node (lf 31245) (lf 47263796) (lf 31245) (lf 31245)) (node (lf 54366919) (lf 8954170400372776) (lf 54366919) (lf 54366919)) (node (lf 6489412817325690920) (lf 32807643192) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 34560930545) (lf 8596691142857764) (lf 34560930545) (lf 34560930545))) (node (node (lf 61166217) (lf 28501911606) (lf 61166217) (lf 61166217)) (node (lf 29715958413) (lf 8951423231895604) (lf 29715958413) (lf 29715958413)) (node (lf 14925209135) (lf 7329775102217224) (lf 14925209135) (lf 14925209135)) (node (lf 205113) (lf 8316590822030374) (lf 205113) (lf 205113)))) (node (node (node (lf 10228231) (lf 219517) (lf 13494268229688) (lf 10228231)) (node (lf 25414690469) (lf 16517141946422) (lf 25414690469) (lf 25414690469)) (node (lf 126687) (lf 14311926571016) (lf 126687) (lf 126687)) (node (lf 34021427893) (lf 8385581687526412) (lf 34021427893) (lf 34021427893))) (node (node (lf 47001235) (lf 32263453808) (lf 8601230923323460) (lf 47001235)) (node (lf 50428596) (lf 33327476794) (lf 50428596) (lf 50428596)) (node (lf 124611) (lf 16246159497252) (lf 124611) (lf 124611)) (node (lf 34023004861) (lf 6274108103346196) (lf 34023004861) (lf 34023004861))) (node (node (lf 85667) (lf 80954) (lf 85667) (lf 85667)) (node (lf 31327621831) (lf 28476208174) (lf 31327621831) (lf 31327621831)) (node (lf 32407655081) (lf 16385215880254) (lf 32407655081) (lf 32407655081)) (node (lf 205711) (lf 16789594468388) (lf 205711) (lf 205711))) (node (node (lf 28604971) (lf 55672916) (lf 28604971) (lf 28604971)) (node (lf 28105873039) (lf 8458842287417398) (lf 28105873039) (lf 28105873039)) (node (lf 17487022116046) (lf 14311925772296) (lf 17487022116046) (lf 17487022116046)) (node (lf 204101) (lf 7330604299346986) (lf 204101) (lf 204101)))) (node (node (node (lf 18151616025092) (lf 51210292) (lf 17620136927288) (lf 18151616025092)) (node (lf 7664854567) (lf 17482167417932) (lf 7664854567) (lf 7664854567)) (node (lf 65385113) (lf 14525347691532) (lf 65385113) (lf 65385113)) (node (lf 65400503) (lf 8316449893414924) (lf 65400503) (lf 65400503))) (node (node (lf 12389946041476) (lf 33874049070) (lf 12389946041476) (lf 12389946041476)) (node (lf 34275683999) (lf 16521170051156) (lf 34275683999) (lf 34275683999)) (node (lf 64344805) (lf 14523744937002) (lf 64344805) (lf 64344805)) (node (lf 13449243308649534) (lf 7330601346556948) (lf 13449243308649534) (lf 13449243308649534))) (node (node (lf 7392742919) (lf 27424495656) (lf 7392742919) (lf 7392742919)) (node (lf 104011) (lf 17074673999918) (lf 104011) (lf 104011)) (node (lf 65920747) (lf 16799283079276) (lf 65920747) (lf 65920747)) (node (lf 206101) (lf 8389845516341284) (lf 206101) (lf 206101))) (node (node (lf 14914706959) (lf 33876408396) (lf 14914706959) (lf 14914706959)) (node (lf 15187877449) (lf 17486992433210) (lf 15187877449) (lf 15187877449)) (node (lf 12956660217204816) (lf 8387367857063944) (lf 12956660217204816) (lf 12956660217204816)) (node (lf 221525) (lf 7331291494119466) (lf 221525) (lf 221525)))))) (node (node (node (node (node (lf 9733) (lf 207763) (lf 9020141366966314) (lf 9733)) (node (lf 98472) (lf 33341632596) (lf 98472) (lf 98472)) (node (lf 29663817) (lf 17344202078280) (lf 29663817) (lf 29663817)) (node (lf 63299309) (lf 9021511193108488) (lf 63299309) (lf 63299309))) (node (node (lf 27017941637) (lf 98339) (lf 16386939738168) (lf 27017941637)) (node (lf 5586648824694721558) (lf 17486999256176) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 114397) (lf 15971275296780) (lf 114397) (lf 114397)) (node (lf 64868023) (lf 8175849842965516) (lf 64868023) (lf 64868023))) (node (node (lf 14592728181380) (lf 24201950260) (lf 14592728181380) (lf 14592728181380)) (node (lf 17480567057566) (lf 17487000829040) (lf 17480567057566) (lf 17480567057566)) (node (lf 62245541) (lf 14525355555882) (lf 62245541) (lf 62245541)) (node (lf 34560931567) (lf 14313536385044) (lf 34560931567) (lf 34560931567))) (node (node (lf 5299825684776764422) (lf 33866971176) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 54368971) (lf 17488603052078) (lf 54368971) (lf 54368971)) (node (lf 8812479994762410) (lf 17624990548084) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 220445) (lf 9023988852385828) (lf 220445) (lf 220445)))) (node (node (node (lf 83603) (lf 209257) (lf 12943168139314) (lf 83603)) (node (lf 12531150963858) (lf 27421913164) (lf 12531150963858) (lf 12531150963858)) (node (lf 109141) (lf 8953350061613128) (lf 109141) (lf 109141)) (node (lf 64349875) (lf 6625950753114124) (lf 64349875) (lf 64349875))) (node (node (lf 40705675) (lf 66684542) (lf 8598481070491708) (lf 40705675)) (node (lf 16255314473) (lf 27690310702) (lf 16255314473) (lf 16255314473)) (node (lf 66435797) (lf 15352397864974) (lf 66435797) (lf 66435797)) (node (lf 17625670871272) (lf 9023435875342348) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 29031214228) (lf 17069861826636) (lf 29031214228) (lf 29031214228)) (node (lf 5840189336935760900) (lf 17343122044968) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 60657319) (lf 15971285258290) (lf 60657319) (lf 60657319)) (node (lf 17347441265) (lf 11429459545124) (lf 17347441265) (lf 17347441265))) (node (node (lf 7661177353) (lf 50423860) (lf 7661177353) (lf 7661177353)) (node (lf 28105348749) (lf 7191379980619828) (lf 28105348749) (lf 28105348749)) (node (lf 17349582640356) (lf 6694807132445704) (lf 17349582640356) (lf 17349582640356)) (node (lf 219437) (lf 16240104992806) (lf 219437) (lf 219437)))) (node (node (node (lf 43324037) (lf 213369) (lf 8316592432643122) (lf 43324037)) (node (lf 8202250789) (lf 12531143830580) (lf 8202250789) (lf 8202250789)) (node (lf 60951) (lf 14522662278152) (lf 60951) (lf 60951)) (node (lf 33484564149) (lf 8385306809617420) (lf 33484564149) (lf 33484564149))) (node (node (lf 27824823943) (lf 24202001460) (lf 7331843934292030) (lf 27824823943)) (node (lf 96829) (lf 14180681292854) (lf 96829) (lf 96829)) (node (lf 120549) (lf 17620544847892) (lf 120549) (lf 120549)) (node (lf 17346914925) (lf 15962004811790) (lf 17346914925) (lf 17346914925))) (node (node (lf 25677344399) (lf 53555276) (lf 25677344399) (lf 25677344399)) (node (lf 8106588688450694) (lf 14592710305838) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 32407670441) (lf 15971287879740) (lf 32407670441) (lf 32407670441)) (node (lf 34560402113) (lf 7330603494040612) (lf 34560402113) (lf 34560402113))) (node (node (lf 28079659) (lf 98362) (lf 28079659) (lf 28079659)) (node (lf 8317833031813260) (lf 25817543734) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 34288819947) (lf 6907837511914504) (lf 34288819947) (lf 34288819947)) (node (lf 215355) (lf 8598478117701670) (lf 215355) (lf 215355)))) (node (node (node (lf 39657095) (lf 215423) (lf 16792815695928) (lf 39657095)) (node (lf 32930883221) (lf 32252158010) (lf 32930883221) (lf 32930883221)) (node (lf 8670640303869078) (lf 15343538936844) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 8883537143507124) (lf 9019450145661964) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 11422411283) (lf 22591337512) (lf 9023994757965904) (lf 11422411283)) (node (lf 97855) (lf 32262667376) (lf 97855) (lf 97855)) (node (lf 28627557) (lf 14522670142502) (lf 28627557) (lf 28627557)) (node (lf 34021423805) (lf 8596276678510612) (lf 34021423805) (lf 34021423805))) (node (node (lf 5263726380768838660) (lf 55655508) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 31329718981) (lf 27699223598) (lf 31329718981) (lf 31329718981)) (node (lf 8741766846058664) (lf 15972903735376) (lf 8741766846058664) (lf 8741766846058664)) (node (lf 211867) (lf 8175715625236516) (lf 211867) (lf 211867))) (node (node (lf 28604941) (lf 27432884296) (lf 28604941) (lf 28604941)) (node (lf 32132402831) (lf 28504533050) (lf 32132402831) (lf 32132402831)) (node (lf 15195757137) (lf 6909074462504968) (lf 15195757137) (lf 15195757137)) (node (lf 203083) (lf 12942094397482) (lf 203083) (lf 203083))))) (node (node (node (node (lf 69253) (lf 217441) (lf 8316591358901290) (lf 69253)) (node (lf 63013032) (lf 33885845616) (lf 63013032) (lf 63013032)) (node (lf 32401366729) (lf 16521178964052) (lf 32401366729) (lf 32401366729)) (node (lf 63298281) (lf 5780013988191244) (lf 63298281) (lf 63298281))) (node (node (lf 13764332424324) (lf 52528712) (lf 17624968783928) (lf 13764332424324)) (node (lf 25683650215) (lf 22590020648) (lf 25683650215) (lf 25683650215)) (node (lf 113307) (lf 16385202773004) (lf 113307) (lf 113307)) (node (lf 17345866297) (lf 9020274779388940) (lf 17345866297) (lf 17345866297))) (node (node (lf 41759383) (lf 26222881846) (lf 41759383) (lf 41759383)) (node (lf 67470015) (lf 25813867560) (lf 67470015) (lf 67470015)) (node (lf 118375) (lf 15352405205034) (lf 118375) (lf 118375)) (node (lf 34291445439) (lf 6697969839011860) (lf 34291445439) (lf 34291445439))) (node (node (lf 12529537205382) (lf 29742) (lf 12529537205382) (lf 12529537205382)) (node (lf 54367883) (lf 8878992902876212) (lf 54367883) (lf 54367883)) (node (lf 32825965) (lf 5850244757067784) (lf 32825965) (lf 32825965)) (node (lf 204069) (lf 6696735304340518) (lf 204069) (lf 204069)))) (node (node (node (lf 3412485) (lf 203119) (lf 16241715605554) (lf 3412485)) (node (lf 16654588003474) (lf 34132799614) (lf 16654588003474) (lf 16654588003474)) (node (lf 11970669802988564) (lf 8742245438120020) (lf 11970669802988564) (lf 11970669802988564)) (node (lf 125557) (lf 8314800625960972) (lf 125557) (lf 125557))) (node (node (lf 53302923) (lf 24201998388) (lf 8388199470112828) (lf 53302923)) (node (lf 10985778093516840) (lf 34132786222) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 130783) (lf 16385203297294) (lf 130783) (lf 130783)) (node (lf 17625670340824) (lf 6625951021549582) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 79387) (lf 17487010528368) (lf 79387) (lf 79387)) (node (lf 30791801541) (lf 8458428091505704) (lf 30791801541) (lf 30791801541)) (node (lf 16267921961) (lf 28369779768) (lf 16267921961) (lf 16267921961)) (node (lf 33880697) (lf 6626366291203108) (lf 33880697) (lf 33880697))) (node (node (lf 44388005) (lf 33333243956) (lf 44388005) (lf 44388005)) (node (lf 29717011141) (lf 8950598598168628) (lf 29717011141) (lf 29717011141)) (node (lf 17349582637260) (lf 7328538151626760) (lf 17349582637260) (lf 17349582637260)) (node (lf 197939) (lf 7331290957248550) (lf 197939) (lf 197939)))) (node (node (node (lf 51714693) (lf 199555) (lf 8319478650687538) (lf 51714693)) (node (lf 15718443557) (lf 17066629328948) (lf 15718443557) (lf 15718443557)) (node (lf 111303) (lf 29966233608) (lf 111303) (lf 111303)) (node (lf 34022484709) (lf 11701116228620) (lf 34022484709) (lf 34022484709))) (node (node (lf 27690344074) (lf 42810426) (lf 8599305972654142) (lf 27690344074)) (node (lf 31291) (lf 17479216200758) (lf 31291) (lf 31291)) (node (lf 120551) (lf 15348377084964) (lf 120551) (lf 120551)) (node (lf 13378874296035436) (lf 7331287736023054) (lf 13378874296035436) (lf 13378874296035436))) (node (node (lf 15281266961550) (lf 65089656) (lf 15281266961550) (lf 15281266961550)) (node (lf 10890807817) (lf 24442858542) (lf 10890807817) (lf 10890807817)) (node (lf 33483510501) (lf 16385215355964) (lf 33483510501) (lf 33483510501)) (node (lf 17695063007424) (lf 8597240898675748) (lf 17695063007424) (lf 17695063007424))) (node (node (lf 31451858058) (lf 62971962) (lf 31451858058) (lf 31451858058)) (node (lf 106063) (lf 14594346625078) (lf 106063) (lf 106063)) (node (lf 34288819919) (lf 8385581150655496) (lf 34288819919) (lf 34288819919)) (node (lf 201023) (lf 9023164487094310) (lf 201023) (lf 201023)))) (node (node (node (lf 52252295) (lf 99992) (lf 16380765699128) (lf 52252295)) (node (lf 32930876053) (lf 26893955144) (lf 32930876053) (lf 32930876053)) (node (lf 45641) (lf 14522663326732) (lf 45641) (lf 45641)) (node (lf 126583) (lf 16236615331852) (lf 126583) (lf 126583))) (node (node (lf 24333593235) (lf 42759214) (lf 9023998516062316) (lf 24333593235)) (node (lf 17062194735) (lf 14595414075464) (lf 17062194735) (lf 17062194735)) (node (lf 30726757) (lf 14525086070822) (lf 30726757) (lf 30726757)) (node (lf 9024618900863164) (lf 11702189970452) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 12392097727620) (lf 66665598) (lf 12392097727620) (lf 12392097727620)) (node (lf 31327621769) (lf 34141699118) (lf 31327621769) (lf 31327621769)) (node (lf 29153899) (lf 16248990390376) (lf 29153899) (lf 29153899)) (node (lf 206089) (lf 9020140561659940) (lf 206089) (lf 206089))) (node (node (lf 14910510631) (lf 33338486856) (lf 14910510631) (lf 14910510631)) (node (lf 8389164252630158) (lf 34141699130) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17343765097) (lf 8386818101245960) (lf 17343765097) (lf 17343765097)) (node (lf 215375) (lf 15965762908202) (lf 215375) (lf 215375))))) (node (node (node (node (lf 99973) (lf 200035) (lf 9020691122784298) (lf 99973)) (node (lf 15450533427) (lf 34157427836) (lf 15450533427) (lf 15450533427)) (node (lf 32267148492) (lf 17349570787440) (lf 32267148492) (lf 32267148492)) (node (lf 67494633) (lf 5780426305054732) (lf 67494633) (lf 67494633))) (node (node (lf 71179) (lf 55674452) (lf 8316593774820412) (lf 71179)) (node (lf 13081309170838) (lf 16515264471080) (lf 13081309170838) (lf 13081309170838)) (node (lf 108235) (lf 15346492262414) (lf 108235) (lf 108235)) (node (lf 6777925770117435448) (lf 8598474628040716) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 41758343) (lf 32255041594) (lf 41758343) (lf 41758343)) (node (lf 38467) (lf 17339889245224) (lf 38467) (lf 38467)) (node (lf 62771943) (lf 16247771682858) (lf 62771943) (lf 62771943)) (node (lf 9024756340341950) (lf 8386819711858708) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 15829951136902) (lf 54041646) (lf 15829951136902) (lf 15829951136902)) (node (lf 14649955853) (lf 14042952397876) (lf 14649955853) (lf 14649955853)) (node (lf 34020383467) (lf 6694669693491208) (lf 34020383467) (lf 34020383467)) (node (lf 200999) (lf 8315216432485414) (lf 200999) (lf 200999)))) (node (node (node (lf 5511685) (lf 211313) (lf 6697973865543730) (lf 5511685)) (node (lf 7664330261) (lf 24467500078) (lf 7664330261) (lf 7664330261)) (node (lf 8600134121530516) (lf 8954180064049264) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 16808995381) (lf 5992769489751052) (lf 16808995381) (lf 16808995381))) (node (node (lf 37033092) (lf 32255062128) (lf 8600954971672636) (lf 37033092)) (node (lf 8471737899) (lf 16516875083828) (lf 8471737899) (lf 8471737899)) (node (lf 52837) (lf 14522128550932) (lf 52837) (lf 52837)) (node (lf 33355323) (lf 11701384664078) (lf 33355323) (lf 33355323))) (node (node (lf 21247108234) (lf 81048) (lf 21247108234) (lf 21247108234)) (node (lf 8036082504795268) (lf 8953345766645800) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 6489413298765219912) (lf 31197024312) (lf 6489413298765219912) (lf 6489413298765219912)) (node (lf 34560932601) (lf 8174478674646052) (lf 34560932601) (lf 34560932601))) (node (node (lf 44386953) (lf 50424886) (lf 44386953) (lf 44386953)) (node (lf 29717011085) (lf 8880504731375668) (lf 29717011085) (lf 29717011085)) (node (lf 17075330639) (lf 8314800089090056) (lf 17075330639) (lf 17075330639)) (node (lf 214327) (lf 8597928361883686) (lf 214327) (lf 214327)))) (node (node (node (lf 6907426824589445) (lf 213919) (lf 9023440975616050) (lf 6907426824589445)) (node (lf 15719492117) (lf 13768362856502) (lf 15719492117) (lf 15719492117)) (node (lf 126675) (lf 15349980363784) (lf 126675) (lf 126675)) (node (lf 33484556981) (lf 7330050516997132) (lf 33484556981) (lf 33484556981))) (node (node (lf 40708755) (lf 27431615564) (lf 8601367556971582) (lf 40708755)) (node (lf 32799285) (lf 27690310714) (lf 32799285) (lf 32799285)) (node (lf 124651) (lf 15349719267364) (lf 124651) (lf 124651)) (node (lf 34560407277) (lf 9020137608869902) (lf 34560407277) (lf 34560407277))) (node (node (lf 22051) (lf 80942) (lf 22051) (lf 22051)) (node (lf 5911824443228325896) (lf 50361390) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31332864681) (lf 17622165946428) (lf 31332864681) (lf 31332864681)) (node (lf 199555) (lf 14315683868708) (lf 199555) (lf 199555))) (node (node (lf 11291149) (lf 52527176) (lf 11291149) (lf 11291149)) (node (lf 11757088458443790) (lf 7191380249055286) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 17487022118118) (lf 6626912288924680) (lf 17487022118118) (lf 17487022118118)) (node (lf 198981) (lf 12254898578474) (lf 198981) (lf 198981)))) (node (node (node (lf 9293627404848132) (lf 83502) (lf 16793889441848) (lf 9293627404848132)) (node (lf 16792832788628) (lf 33873277052) (lf 16792832788628) (lf 16792832788628)) (node (lf 56994457) (lf 29967282188) (lf 56994457) (lf 56994457)) (node (lf 65400563) (lf 6909074999375884) (lf 65400563) (lf 65400563))) (node (node (lf 28628560517) (lf 33328787502) (lf 28628560517) (lf 28628560517)) (node (lf 25954184863) (lf 17482168990796) (lf 25954184863) (lf 25954184863)) (node (lf 30722597) (lf 16246160021542) (lf 30722597) (lf 30722597)) (node (lf 130687) (lf 12251945788436) (lf 130687) (lf 130687))) (node (node (lf 15692243223684) (lf 44069928) (lf 15692243223684) (lf 15692243223684)) (node (lf 8177644761352328) (lf 17482160576558) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65919723) (lf 17623379935336) (lf 65919723) (lf 65919723)) (node (lf 198933) (lf 8388196248887332) (lf 198933) (lf 198933))) (node (node (lf 8468057615) (lf 28507678796) (lf 8468057615) (lf 8468057615)) (node (lf 21274189) (lf 16520352668730) (lf 21274189) (lf 21274189)) (node (lf 6633810031209926736) (lf 8316586795498504) (lf 6633810031209926736) (lf 6633810031209926736)) (node (lf 212309) (lf 17615036641322) (lf 212309) (lf 212309))))) (node (node (node (node (lf 99975) (lf 201065) (lf 9023165023965226) (lf 99975)) (node (lf 5516420680164066322) (lf 24469123126) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 109267) (lf 17488620354684) (lf 109267) (lf 109267)) (node (lf 124531) (lf 8595176093132812) (lf 124531) (lf 124531))) (node (node (lf 37558923) (lf 65111672) (lf 7331843665856572) (lf 37558923)) (node (lf 16930540702870) (lf 41448494) (lf 16930540702870) (lf 16930540702870)) (node (lf 104091) (lf 29967806478) (lf 104091) (lf 104091)) (node (lf 34559355625) (lf 8319473550413836) (lf 34559355625) (lf 34559355625))) (node (node (lf 20574972553) (lf 27699223619) (lf 20574972553) (lf 20574972553)) (node (lf 100933) (lf 8738253802859560) (lf 100933) (lf 100933)) (node (lf 64872167) (lf 17620550615082) (lf 64872167) (lf 64872167)) (node (lf 131713) (lf 8601224480872468) (lf 131713) (lf 131713))) (node (node (lf 14103629349) (lf 66123822) (lf 14103629349) (lf 14103629349)) (node (lf 14649952781) (lf 17341499864116) (lf 14649952781) (lf 14649952781)) (node (lf 32408718029) (lf 8594625800443912) (lf 32408718029) (lf 32408718029)) (node (lf 197931) (lf 8315766188303398) (lf 197931) (lf 197931)))) (node (node (node (lf 18098693) (lf 200053) (lf 8386823738390578) (lf 18098693)) (node (lf 15719492147) (lf 32252157998) (lf 15719492147) (lf 15719492147)) (node (lf 45639) (lf 14519709476872) (lf 45639) (lf 45639)) (node (lf 6705586425683814452) (lf 6907563170876428) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 53549700) (lf 33874063484) (lf 9023442317793340) (lf 53549700)) (node (lf 5660817894048293930) (lf 24469074998) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 58987) (lf 14526155098132) (lf 58987) (lf 58987)) (node (lf 66975475) (lf 12251140482062) (lf 66975475) (lf 66975475))) (node (node (lf 16001549) (lf 47788086) (lf 16001549) (lf 16001549)) (node (lf 60658375) (lf 12531118139438) (lf 60658375) (lf 60658375)) (node (lf 6489413298765205544) (lf 15349993995324) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 34560930497) (lf 9018903611069476) (lf 34560930497) (lf 34560930497))) (node (node (lf 15965644998792) (lf 32260022326) (lf 15965644998792) (lf 15965644998792)) (node (lf 31863442061) (lf 8742241143152692) (lf 31863442061) (lf 31863442061)) (node (lf 17074789935) (lf 8314937528044552) (lf 17074789935) (lf 17074789935)) (node (lf 207161) (lf 8386959566732326) (lf 207161) (lf 207161)))) (node (node (node (lf 10231303) (lf 221565) (lf 14318905096248) (lf 10231303)) (node (lf 25414690453) (lf 17066897764406) (lf 25414690453) (lf 25414690453)) (node (lf 114327) (lf 14527762571272) (lf 114327) (lf 114327)) (node (lf 34021419701) (lf 9018900389843980) (lf 34021419701) (lf 34021419701))) (node (node (lf 47003283) (lf 33337195640) (lf 9023443391535172) (lf 47003283)) (node (lf 33873296052) (lf 33864349754) (lf 33873296052) (lf 33873296052)) (node (lf 124579) (lf 16247770109988) (lf 124579) (lf 124579)) (node (lf 34560404205) (lf 11289873106964) (lf 34560404205) (lf 34560404205))) (node (node (lf 87715) (lf 98462) (lf 87715) (lf 87715)) (node (lf 28104298121) (lf 32241644590) (lf 28104298121) (lf 28104298121)) (node (lf 33481396905) (lf 17620555857982) (lf 33481396905) (lf 33481396905)) (node (lf 206083) (lf 17614231334948) (lf 206083) (lf 206083))) (node (node (lf 28595725) (lf 63012976) (lf 28595725) (lf 28595725)) (node (lf 28105870991) (lf 8953347645694006) (lf 28105870991) (lf 28105870991)) (node (lf 17486886587598) (lf 16236078460936) (lf 17486886587598) (lf 17486886587598)) (node (lf 206149) (lf 8175029235770410) (lf 206149) (lf 206149)))) (node (node (node (lf 22722974343) (lf 47793718) (lf 16248963387448) (lf 22722974343)) (node (lf 8470687271) (lf 17070924296276) (lf 8470687271) (lf 8470687271)) (node (lf 17071611154584) (lf 15349981412364) (lf 17071611154584) (lf 17071611154584)) (node (lf 66973427) (lf 8386818638116876) (lf 66973427) (lf 66973427))) (node (node (lf 14588969297028) (lf 34134096942) (lf 14588969297028) (lf 14588969297028)) (node (lf 25819966622) (lf 17070925869140) (lf 25819966622) (lf 25819966622)) (node (lf 61196997) (lf 28364533802) (lf 61196997) (lf 61196997)) (node (lf 13449243308645438) (lf 8315763772384276) (lf 13449243308645438) (lf 13449243308645438))) (node (node (lf 5298136284355380230) (lf 27692932136) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 20748875) (lf 17349552955438) (lf 20748875) (lf 20748875)) (node (lf 62772939) (lf 16799286225004) (lf 62772939) (lf 62772939)) (node (lf 211229) (lf 9023164218658852) (lf 211229) (lf 211229))) (node (node (lf 10629947297647630) (lf 34144844876) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 29663823) (lf 17350626701370) (lf 29663823) (lf 29663823)) (node (lf 12956660216680528) (lf 8177086256685064) (lf 12956660216680528) (lf 12956660216680528)) (node (lf 210263) (lf 8175716430542890) (lf 210263) (lf 210263)))))) (node (node (node (node (node (lf 5639) (lf 211297) (lf 6909216464862250) (lf 5639)) (node (lf 63013032) (lf 33878505556) (lf 63013032) (lf 63013032)) (node (lf 11829656495364168) (lf 17481641032776) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 63299305) (lf 8319473013542920) (lf 63299305) (lf 63299305))) (node (node (lf 27022135941) (lf 98467) (lf 16799258171448) (lf 27022135941)) (node (lf 5588619561984091174) (lf 17350634043512) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 113363) (lf 15972885909516) (lf 113363) (lf 113363)) (node (lf 8953906156129462) (lf 8316587332369420) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 77335) (lf 26219672628) (lf 77335) (lf 77335)) (node (lf 34141465758) (lf 17350635616376) (lf 34141465758) (lf 34141465758)) (node (lf 64342725) (lf 15349989276714) (lf 64342725) (lf 64342725)) (node (lf 34560931519) (lf 16237689073684) (lf 34560931519) (lf 34560931519))) (node (node (lf 24606232199) (lf 34135407656) (lf 24606232199) (lf 24606232199)) (node (lf 61709003) (lf 12531119189044) (lf 61709003) (lf 61709003)) (node (lf 121453) (lf 17624993693812) (lf 121453) (lf 121453)) (node (lf 198949) (lf 6274522836128806) (lf 198949) (lf 198949)))) (node (node (node (lf 99987) (lf 200045) (lf 13080607617074) (lf 99987)) (node (lf 16654588274338) (lf 32253751408) (lf 16654588274338) (lf 16654588274338)) (node (lf 15725791765) (lf 8953899817431112) (lf 15725791765) (lf 15725791765)) (node (lf 64874163) (lf 6696319497816076) (lf 64874163) (lf 64874163))) (node (node (lf 44899979) (lf 42810520) (lf 9020693538703420) (lf 44899979)) (node (lf 21448141334568) (lf 32253730862) (lf 21448141334568) (lf 21448141334568)) (node (lf 66435789) (lf 15972886433806) (lf 66435789) (lf 66435789)) (node (lf 17625670871256) (lf 9023573314296844) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 14863981684872) (lf 17482178690124) (lf 14863981684872) (lf 14863981684872)) (node (lf 28642218693) (lf 17480560999464) (lf 28642218693) (lf 28642218693)) (node (lf 8671741968485542) (lf 16246163167282) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 33881721) (lf 6626091413294116) (lf 33881721) (lf 33881721))) (node (node (lf 14107824677) (lf 26890768436) (lf 14107824677) (lf 14107824677)) (node (lf 31863445189) (lf 7472854959427636) (lf 31863445189) (lf 31863445189)) (node (lf 16524545476812) (lf 7328125834763272) (lf 16524545476812) (lf 16524545476812)) (node (lf 216367) (lf 17614499770406) (lf 216367) (lf 216367)))) (node (node (node (lf 51712645) (lf 214393) (lf 8386961177345074) (lf 51712645)) (node (lf 8202250773) (lf 24199066676) (lf 8202250773) (lf 8202250773)) (node (lf 12041175985327126) (lf 15347295998984) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 34021435093) (lf 8596413043723276) (lf 34021435093) (lf 34021435093))) (node (node (lf 21243958406) (lf 26219723828) (lf 8317006360119358) (lf 21243958406)) (node (lf 16021045) (lf 16517143519286) (lf 16021045) (lf 16021045)) (node (lf 124645) (lf 14522669618212) (lf 124645) (lf 124645)) (node (lf 17346914877) (lf 16374323245070) (lf 17346914877) (lf 17346914877))) (node (node (lf 15277104901262) (lf 54079566) (lf 15277104901262) (lf 15277104901262)) (node (lf 102985) (lf 16516862994478) (lf 102985) (lf 102985)) (node (lf 33481412297) (lf 15972898492476) (lf 33481412297) (lf 33481412297)) (node (lf 34559353537) (lf 8175028430464036) (lf 34559353537) (lf 34559353537))) (node (node (lf 5372024291182003210) (lf 52465722) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8318658068976780) (lf 16517131433014) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32409245391) (lf 7330049980126216) (lf 32409245391) (lf 32409245391)) (node (lf 217403) (lf 8317827772620838) (lf 217403) (lf 217403)))) (node (node (node (lf 43851399) (lf 217471) (lf 17617452562488) (lf 43851399)) (node (lf 25414683285) (lf 33325903930) (lf 25414683285) (lf 25414683285)) (node (lf 111193) (lf 14519710525452) (lf 111193) (lf 111193)) (node (lf 8742593090398388) (lf 12938067865612) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 22292997) (lf 24201947182) (lf 8601235755161704) (lf 22292997)) (node (lf 8471211567) (lf 33336409208) (lf 8471211567) (lf 8471211567)) (node (lf 30724709) (lf 15347303863334) (lf 30724709) (lf 30724709)) (node (lf 34019326653) (lf 9018489146722324) (lf 34019326653) (lf 34019326653))) (node (node (lf 24337795717) (lf 62995568) (lf 24337795717) (lf 24337795717)) (node (lf 31325522569) (lf 32262643758) (lf 31325522569) (lf 31325522569)) (node (lf 8742248285573288) (lf 16247781644368) (lf 8742248285573288) (lf 8742248285573288)) (node (lf 198921) (lf 8316453114640420) (lf 198921) (lf 198921))) (node (node (lf 20630354285580) (lf 27701320776) (lf 20630354285580) (lf 20630354285580)) (node (lf 8389164252632262) (lf 32262643770) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17343766121) (lf 7331286930716680) (lf 17343766121) (lf 17343766121)) (node (lf 216397) (lf 13079533875242) (lf 216397) (lf 216397))))) (node (node (node (node (lf 71301) (lf 218465) (lf 8598066337709098) (lf 71301)) (node (lf 63013032) (lf 34154282096) (lf 63013032) (lf 63013032)) (node (lf 32401365705) (lf 17070934782036) (lf 32401365705) (lf 32401365705)) (node (lf 34557254353) (lf 6624438924614668) (lf 34557254353) (lf 34557254353))) (node (node (lf 13766479907972) (lf 53577292) (lf 6909218880781372) (lf 13766479907972)) (node (lf 33199842983) (lf 22590026792) (lf 33199842983) (lf 33199842983)) (node (lf 114379) (lf 16795909023756) (lf 114379) (lf 114379)) (node (lf 16271069753) (lf 7331837223405580) (lf 16271069753) (lf 16271069753))) (node (node (lf 40185479) (lf 17066900647990) (lf 40185479) (lf 40185479)) (node (lf 67470013) (lf 14178781256744) (lf 67470013) (lf 67470013)) (node (lf 29151847) (lf 15971283161130) (lf 29151847) (lf 29151847)) (node (lf 34291441343) (lf 6909076073117716) (lf 34291441343) (lf 34291441343))) (node (node (lf 15829951401634) (lf 98350) (lf 15829951401634) (lf 15829951401634)) (node (lf 105037) (lf 8949361647578164) (lf 105037) (lf 105037)) (node (lf 29678157) (lf 5990982246471688) (lf 29678157) (lf 29678157)) (node (lf 207141) (lf 6907841538446374) (lf 207141) (lf 207141)))) (node (node (node (lf 5509637) (lf 204143) (lf 16379155083314) (lf 5509637)) (node (lf 92725) (lf 12392094263336) (lf 92725) (lf 92725)) (node (lf 32939281045) (lf 8882982927523924) (lf 32939281045) (lf 32939281045)) (node (lf 16271074901) (lf 8385169370662924) (lf 16271074901) (lf 16271074901))) (node (node (lf 7118946179815563) (lf 24470433846) (lf 9021518172430396) (lf 7118946179815563)) (node (lf 21456597838888) (lf 24200639540) (lf 21456597838888) (lf 21456597838888)) (node (lf 114335) (lf 17622153887758) (lf 114335) (lf 114335)) (node (lf 128635) (lf 8314800894396430) (lf 128635) (lf 128635))) (node (node (lf 30235) (lf 17350645315704) (lf 30235) (lf 30235)) (node (lf 28642216581) (lf 8951009304419368) (lf 28642216581) (lf 28642216581)) (node (lf 16270021193) (lf 28371355704) (lf 16270021193) (lf 16270021193)) (node (lf 33880689) (lf 6696735035905060) (lf 33880689) (lf 33880689))) (node (node (lf 44387977) (lf 33870116916) (lf 44387977) (lf 44387977)) (node (lf 31864494789) (lf 7473129837336628) (lf 31864494789) (lf 31864494789)) (node (lf 122479) (lf 5992631513925640) (lf 122479) (lf 122479)) (node (lf 199987) (lf 8175715893671974) (lf 199987) (lf 199987)))) (node (node (node (lf 43330181) (lf 201607) (lf 8600953629495346) (lf 43330181)) (node (lf 15718443541) (lf 17341507237940) (lf 15718443541) (lf 15718443541)) (node (lf 126681) (lf 14525078206472) (lf 126681) (lf 126681)) (node (lf 34022484693) (lf 6626363069977612) (lf 34022484693) (lf 34022484693))) (node (node (lf 27690344070) (lf 51199034) (lf 8319480261300286) (lf 27690344070)) (node (lf 32799291) (lf 50412602) (lf 32799291) (lf 32799291)) (node (lf 124647) (lf 28362960932) (lf 124647) (lf 124647)) (node (lf 13378874296035388) (lf 8175712672446478) (lf 13378874296035388) (lf 13378874296035388))) (node (node (lf 7824008685366414) (lf 66138236) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 14116229701) (lf 25817541678) (lf 14116229701) (lf 14116229701)) (node (lf 32407669449) (lf 16795921606716) (lf 32407669449) (lf 32407669449)) (node (lf 17695061958848) (lf 9019453366887460) (lf 17695061958848) (lf 17695061958848))) (node (node (lf 31451858058) (lf 65073210) (lf 31451858058) (lf 31451858058)) (node (lf 10892383759) (lf 16518491988022) (lf 10892383759) (lf 10892383759)) (node (lf 34288293583) (lf 8596687384761352) (lf 34288293583) (lf 34288293583)) (node (lf 205119) (lf 8601226896791590) (lf 205119) (lf 205119)))) (node (node (node (lf 6977933276680327) (lf 83614) (lf 16793084132408) (lf 6977933276680327)) (node (lf 12943601780884) (lf 27430826060) (lf 12943601780884) (lf 12943601780884)) (node (lf 62041) (lf 15347297047564) (lf 62041) (lf 62041)) (node (lf 33354359) (lf 16374054809612) (lf 33354359) (lf 33354359))) (node (node (lf 28628560531) (lf 50415150) (lf 9023998784497774) (lf 28628560531)) (node (lf 21861264550958) (lf 17481632119880) (lf 21861264550958) (lf 21861264550958)) (node (lf 28625477) (lf 15349719791654) (lf 28625477) (lf 28625477)) (node (lf 9024618898766012) (lf 6626364143719444) (lf 9024618898766012) (lf 9024618898766012))) (node (node (lf 15692244011682) (lf 44063784) (lf 15692244011682) (lf 15692244011682)) (node (lf 8177645701663940) (lf 17069305270318) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28628523) (lf 16248993536104) (lf 28628523) (lf 28628523)) (node (lf 208137) (lf 8316590553594916) (lf 208137) (lf 208137))) (node (node (lf 8468059663) (lf 33875359816) (lf 8468059663) (lf 8468059663)) (node (lf 8389164117101710) (lf 14183076237370) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 15195230801) (lf 8597924335351816) (lf 15195230801) (lf 15195230801)) (node (lf 216399) (lf 16240641863722) (lf 216399) (lf 216399))))) (node (node (node (node (lf 71303) (lf 207203) (lf 8317828309491754) (lf 71303)) (node (lf 15450531347) (lf 22590074920) (lf 15450531347) (lf 15450531347)) (node (lf 32267148488) (lf 17487009741936) (lf 32267148488) (lf 32267148488)) (node (lf 63296209) (lf 6273007517968396) (lf 63296209) (lf 63296209))) (node (node (lf 3938827) (lf 62998128) (lf 8386962519522364) (lf 3938827)) (node (lf 16930540709030) (lf 17477337152552) (lf 16930540709030) (lf 16930540709030)) (node (lf 128723) (lf 15346760698894) (lf 128723) (lf 128723)) (node (lf 6777925770117427256) (lf 9020687096252428) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 48053911) (lf 33328787514) (lf 48053911) (lf 48053911)) (node (lf 101059) (lf 17477328722984) (lf 101059) (lf 101059)) (node (lf 64869095) (lf 16383600024618) (lf 64869095) (lf 64869095)) (node (lf 9024756338244798) (lf 8597925945964564) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 86569) (lf 55617582) (lf 86569) (lf 86569)) (node (lf 14651005509) (lf 14592710308916) (lf 14651005509) (lf 14651005509)) (node (lf 32408721101) (lf 6905775927597064) (lf 32408721101) (lf 32408721101)) (node (lf 204071) (lf 9018903879504934) (lf 204071) (lf 204071)))) (node (node (node (lf 9705989) (lf 216433) (lf 7331292567861298) (lf 9705989)) (node (lf 15718443571) (lf 39875630) (lf 15718443571) (lf 15718443571)) (node (lf 8599858840176788) (lf 8954181137791096) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 16271059509) (lf 11426238319628) (lf 16271059509) (lf 16271059509))) (node (node (lf 27417449604) (lf 32263450736) (lf 9023167439884348) (lf 27417449604)) (node (lf 8202774059) (lf 17066630901812) (lf 8202774059) (lf 8202774059)) (node (lf 54885) (lf 14522665423892) (lf 54885) (lf 54885)) (node (lf 66976507) (lf 6626363338413070) (lf 66976507) (lf 66976507))) (node (node (lf 10765) (lf 44118056) (lf 10765) (lf 10765)) (node (lf 8036632260609156) (lf 8883526777761832) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 6489413298765219880) (lf 31730751544) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 34560932593) (lf 8315216164049956) (lf 34560932593) (lf 34560932593))) (node (node (lf 61166245) (lf 26891292726) (lf 61166245) (lf 61166245)) (node (lf 31864494733) (lf 8950873476077620) (lf 31864494733) (lf 31864494733)) (node (lf 17075330607) (lf 5992768952880136) (lf 17075330607) (lf 17075330607)) (node (lf 198969) (lf 9020140830095398) (lf 198969) (lf 198969)))) (node (node (node (lf 69127) (lf 215421) (lf 9023990731434034) (lf 69127)) (node (lf 15717386773) (lf 14043240765494) (lf 15717386773) (lf 15717386773)) (node (lf 108183) (lf 14526151952392) (lf 108183) (lf 108183)) (node (lf 33484548789) (lf 8174475453420556) (lf 33484548789) (lf 33484548789))) (node (node (lf 47000211) (lf 28505357396) (lf 9023992342046782) (lf 47000211)) (node (lf 64061) (lf 28495620154) (lf 64061) (lf 64061)) (node (lf 120515) (lf 14527769911332) (lf 120515) (lf 120515)) (node (lf 34023009005) (lf 8600948797657102) (lf 34023009005) (lf 34023009005))) (node (node (lf 26147) (lf 47266868) (lf 26147) (lf 26147)) (node (lf 5912387943877871624) (lf 26862449710) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 33483510473) (lf 15971288404030) (lf 33483510473) (lf 33483510473)) (node (lf 199939) (lf 16239836557348) (lf 199939) (lf 199939))) (node (node (lf 28595749) (lf 53575756) (lf 28595749) (lf 28595749)) (node (lf 11759150178276366) (lf 8880230121902134) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 16524813913294) (lf 7330599735944200) (lf 16524813913294) (lf 16524813913294)) (node (lf 200005) (lf 6626916852327466) (lf 200005) (lf 200005)))) (node (node (node (lf 9293627404848132) (lf 99886) (lf 15970863194168) (lf 9293627404848132)) (node (lf 93751) (lf 34141712510) (lf 93751) (lf 93751)) (node (lf 65385161) (lf 14525079255052) (lf 65385161) (lf 65385161)) (node (lf 66974455) (lf 7331287467587596) (lf 66974455) (lf 66974455))) (node (node (lf 28635902613) (lf 33337176110) (lf 28635902613) (lf 28635902613)) (node (lf 34276212407) (lf 16520364744782) (lf 34276212407) (lf 34276212407)) (node (lf 26511909) (lf 16247770634278) (lf 26511909) (lf 26511909)) (node (lf 17347436095) (lf 6626913899537428) (lf 17347436095) (lf 17347436095))) (node (node (lf 85543) (lf 50417704) (lf 85543) (lf 85543)) (node (lf 8177645701663880) (lf 17482429013038) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62248651) (lf 16386966215788) (lf 62248651) (lf 62248651)) (node (lf 199957) (lf 9021514951204900) (lf 199957) (lf 199957))) (node (node (lf 14914706983) (lf 32265789516) (lf 14914706983) (lf 14914706983)) (node (lf 15187877453) (lf 17074673999930) (lf 15187877453) (lf 15187877453)) (node (lf 12956660217206888) (lf 8386955540200456) (lf 12956660217206888) (lf 12956660217206888)) (node (lf 214357) (lf 6697972791801898) (lf 214357) (lf 214357))))) (node (node (node (node (lf 75403) (lf 202089) (lf 8390121199556650) (lf 75403)) (node (lf 24609384083) (lf 41496634) (lf 24609384083) (lf 24609384083)) (node (lf 108227) (lf 8739769926326344) (lf 108227) (lf 108227)) (node (lf 32303731) (lf 5992632050796556) (lf 32303731) (lf 32303731))) (node (node (lf 40704651) (lf 66143868) (lf 8176268602279996) (lf 40704651)) (node (lf 7664855593) (lf 50412590) (lf 7664855593) (lf 7664855593)) (node (lf 128667) (lf 14525079779342) (lf 128667) (lf 128667)) (node (lf 33484559065) (lf 9023160997433356) (lf 33484559065) (lf 33484559065))) (node (node (lf 29165431433) (lf 33337213048) (lf 29165431433) (lf 29165431433)) (node (lf 11428729413) (lf 13766462829608) (lf 11428729413) (lf 11428729413)) (node (lf 62770887) (lf 17622161227818) (lf 62770887) (lf 62770887)) (node (lf 17347443321) (lf 9023436949084180) (lf 17347443321) (lf 17347443321))) (node (node (lf 7661178377) (lf 66649134) (lf 7661178377) (lf 7661178377)) (node (lf 11688643994620940) (lf 14594346100788) (lf 11688643994620940) (lf 11688643994620940)) (node (lf 34020383437) (lf 9016838268655624) (lf 34020383437) (lf 34020383437)) (node (lf 199979) (lf 12941557526566) (lf 199979) (lf 199979)))) (node (node (node (lf 18106885) (lf 205173) (lf 8597929972496434) (lf 18106885)) (node (lf 7126927893) (lf 33325903918) (lf 7126927893) (lf 7126927893)) (node (lf 61017) (lf 15346490689544) (lf 61017) (lf 61017)) (node (lf 6705727369733253172) (lf 7329775639088140) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 73231) (lf 34142498942) (lf 8601367288536124) (lf 73231)) (node (lf 5660817894048293914) (lf 25817594934) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 58947) (lf 15971277393940) (lf 58947) (lf 58947)) (node (lf 66975467) (lf 6626913094231054) (lf 66975467) (lf 66975467))) (node (node (lf 19524391282700) (lf 77882) (lf 19524391282700) (lf 19524391282700)) (node (lf 52792967) (lf 24174422062) (lf 52792967) (lf 52792967)) (node (lf 6489413298764681256) (lf 14526165583932) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 34560926401) (lf 12254093272100) (lf 34560926401) (lf 34560926401))) (node (node (lf 87595) (lf 33333768246) (lf 87595) (lf 87595)) (node (lf 31867640461) (lf 8882978632556596) (lf 31867640461) (lf 31867640461)) (node (lf 6597710796861000750) (lf 11700579357704) (lf 6597710796861000750) (lf 6597710796861000750)) (node (lf 208185) (lf 9020278269049894) (lf 208185) (lf 208185)))) (node (node (node (lf 37556871) (lf 210303) (lf 15968178829368) (lf 37556871)) (node (lf 32932981427) (lf 17341775673398) (lf 32932981427) (lf 32932981427)) (node (lf 126663) (lf 15971274248200) (lf 126663) (lf 126663)) (node (lf 32943483573) (lf 6626912825795596) (lf 32943483573) (lf 32943483573))) (node (node (lf 7400970914441363) (lf 33865677948) (lf 9023993147353156) (lf 7400970914441363)) (node (lf 66158781) (lf 34132786234) (lf 66158781) (lf 66158781)) (node (lf 100003) (lf 16385209064484) (lf 100003) (lf 100003)) (node (lf 34560400093) (lf 6625951826855956) (lf 34560400093) (lf 34560400093))) (node (node (lf 91811) (lf 52509768) (lf 91811) (lf 91811)) (node (lf 31325523593) (lf 33317483566) (lf 31325523593) (lf 31325523593)) (node (lf 8742248285587656) (lf 17622166470718) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 207763) (lf 6697971986495524) (lf 207763) (lf 207763))) (node (node (lf 16009741) (lf 65110136) (lf 16009741) (lf 16009741)) (node (lf 32132931215) (lf 8883528656810038) (lf 32132931215) (lf 32132931215)) (node (lf 123505) (lf 16785836371976) (lf 123505) (lf 123505)) (node (lf 209221) (lf 8315766725174314) (lf 209221) (lf 209221)))) (node (node (node (lf 27017941639) (lf 51211318) (lf 16386402865208) (lf 27017941639)) (node (lf 7664848407) (lf 17345802205268) (lf 7664848407) (lf 7664848407)) (node (lf 63051) (lf 14526153000972) (lf 63051) (lf 63051)) (node (lf 64874167) (lf 9020137340434444) (lf 64874167) (lf 64874167))) (node (node (lf 14592728181394) (lf 34142485550) (lf 14592728181394) (lf 14592728181394)) (node (lf 34141732534) (lf 17345803778132) (lf 34141732534) (lf 34141732534)) (node (lf 61196965) (lf 29975146538) (lf 61196965) (lf 61196965)) (node (lf 13449243307596862) (lf 8597238751192084) (lf 13449243307596862) (lf 13449243307596862))) (node (node (lf 5299825684777029154) (lf 28498241576) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 28088907) (lf 17486992433198) (lf 28088907) (lf 28088907)) (node (lf 62772907) (lf 17623916806252) (lf 62772907) (lf 62772907)) (node (lf 212253) (lf 8390120394250276) (lf 212253) (lf 212253))) (node (node (lf 10633247847109670) (lf 32266313806) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 21273161) (lf 17488066179130) (lf 21273161) (lf 21273161)) (node (lf 32409246441) (lf 8317823746088968) (lf 32409246441) (lf 32409246441)) (node (lf 214359) (lf 8316453919946794) (lf 214359) (lf 214359)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6d69bb60ac83b26cc80960ba84c66eb81a613d856e10c8552140cf5a4268f6d13fcaf20e540136dd84366d69bb60ac89da6eb801213b84fa6f985026f384fe6fe836e27f8f160b89bf201580962139b3289d8c1a899861a10344ff2769bae13b9bb613e9be61409bce13f8d963639bfe702861a3af44ff6ed83422888d1e27389da6eb84ee14084366d6897a29d868e3bb8c7e41d8eaa3c984fd140c2b212d8b5913fdbb634789ce10d9b5a0d08a2225e8a761a38eee31f907e3ad8fb629b850213f84fa3168e121a786926fc469f18b80a628586691a4c4366d6868e3bb9bb60d089ce62d862618e807a1a78692192888e3fe8ffe3b28ec64038fda43287aa6ff8bda25947ab41590262ef8a2227382a62828b4e2b58ae62bc89827009b8e2b48c3e2f3819e37d8b861be87a9384c4366d6871e3849bf2189807a1924e136f39bb613e9be610d9b5a62e862e0298a1619b894621a88e63849bfe1de8e9f09e9b31384cbbe2f68bc27029c021868e123a74eef212884e6fc8c7718b80a6285866d25edbb634789ce2769bae10d9b5a0ac903a3ac904e41e8c7e31d884a213897a30e9bf218b80a628586720ba871e12d9bce3bb9bfe2c983ca0ed8bc26cc9b8e70081422ed4eef6f384ee1de9b320ec845a6e3803e0e84ebf3088415004db7610d9b5a6ed8ebe0cb836e6fe89ce3478a22004884a2139bf218b80a6285866e1a38a764108eb63dd8ef5004db763af836e6fe9bb6347832e0a984366d685523db8f723aa8eb23c98eee1bc800200481d53bdc55a6ed4ebf10d9b5a6ed8f166fc8626279807a213a2726fe8d1e288834289e8c7e3618ebe3c98eaa3ea90361928a6e1c78bbe2c58b526ff4ebf6ed83420a986f20049b5a6ed85523de81d63af8ef589ec34241e8eb23dc855189adb320aca26989cc9da6eb82b227f82e20b7809612d9bce89ca27783a9b3189cc9fe2769bae0ac82de12d82e20259b326f3801e89ac3a20ec9b8d3ced09a3ce62676f389e61899bb67028d8e3468c7e41f8eb63ed864a0f283b21c79bfe6e3a0ff2bc8b4d83ac3ca6ff49db0a984366d69bb60698c4213d843a3d68eaa3ea90762768f166fc8626279807a2138c7a1918d123478d1a1a39bfa7028c2a2b349db6ed84f60a98c4210d9b5a069843a3d68eaa3db832e0db9bfa347855910ddbb60ac809e2769bfe28282e20ba832e0d6836e11784ce13084da6dd9bfa6f39bae70182a628884f62738c428998d863639c0a3088b4a2b98af27009b8e0f6856e0bf84365d9cf2a4278f5d276c09e6ed82b25d99b3283f845e13384c21369bce6eb9c0636582ae31089da89982e2261898a27f9bfa3478c7641d8eaa3c98f5a89a9b7689b843615ba0ea6e3626f13b831d89ac2ae0d084f689a626731082ae89b9bb583fd7666cc809e6ed82b20ba82da26389c627f8a120d69bfa7019b7683f9b8e899846e6eb81ae878820607d822223a8251899dc06347832e05a8a2200f813a6d3819e3c98eaa40d907629b82062c6884a31f60ff0aca1e65d99b3283ac1420e657672c3809e0ac816289c82ea0b6a0fe26389fe2858a120d69bf21e2873a83a9c066ed9bfa34797666dd9bae13da2665c4627313383ca6f3626f0cb835a0db9b766fe84f63478c7641d8eaa3c98f5a89ac6f20048439899ccf614d88a2354626300b83991e5c8a214e478b1e589121e24fb34208fb1897c0966cc801e0ac898a2829bfe0e683ba6e34f170ac80a628582e12c1c09605a439f4208f15056cb06056839d896cc4a11560ff83f9b5a6eda1d711a849e6eb9c0686fca12845cc4a11580220ba60ff02782ea2638a126ed9c0611b9bae83ac1ae1155bc36d39c020538bb52d6c44a113802226382e92d4cb522628b5936dcdb62d2419f0aa80ba0f58301066c19a00b819d200e0ea6f088021f993fd83adbc24f587ee4f35bf74d6940a31c94216e6db9a1a8a0ea348a1bd6fbdbee3478d168455bef8758d1a83f5bc34f993ee1fd93c96efc0b628883016e6db9a6f08d166ef5b9b3488d1e7055b8b225889205281522505b5305383a32bc83a16d2db4a6e29b520f79b996e2c3f60f89b416d2db866d283e66fb4ad32b483da70086966fd4ad36e386966e24acf2b489862b3625730c8419887c95688762530a982a20aa9e451b2c14205a46b31b286b223258f763d98fa232624f2c08399892e23a2e96247881829e890c26601446f328883051b9c6f222686e588fc62e2178a0e19c623b2be8af6250623723c824d88cc8f20944a7f4048a7b42a8fe925aca7e25a8a7988bc266057622b42a9011889c2b20ad8379888c95619d870a20487d1887c6761f6621b1c28781885cc521154bb72bf83a12eccbb62668bb1884cd06181620f23d8251095c25e164857d090c25622882413f8cfae4278fe1882ca1e2b88b81881c226098829d880c9f62af61ff2cca1fb2d089c187dc42614461f322f889e04486e987bcbd22f2a16187ac13e0518941879c9b2262809e0ba61e306b8451) (ReplayFast.packedGroup 6 0x3228caa27062c739d8cee2568c823268d6e8b162cf27d8cd18b2ce7a17c86218b1ce268b0cb8a2e489c18afc8f609262bb2db8df98adc95e17aa2b308b82918abc8f689d62ab23b8aae3554feb8a18fe98a9d00e8a8d0c242f629f2538b3e377629b42a90a58a5d0ae8a388593fbcfee367909242b629323da2818a3d0923fb628b429a28742a90c58a0c21a092627f28a8e2588ae22a429627b33b895a2a089c235f8b8a3896277088824989cc83a329a23a270626f3208c9a2704eff42a8efd425d01e408909589ac2223418531899cd62367626333ba25f32ba23f2398d4d875c2660a461bf251864e2194f2703a8f264268ecd845ca4a29188c983acafe2ea5c0b3418e29115c9aa26c81ba1155c0726c899a0308321700c09287a81696ffc9f22b05bfb27d8ac16fcc9f22d35be737b8bce2df5bc337185bd62eca3662e5baf3488bce29b5b8f2908ba96ddc1562504f3f0af8f3d05eca02376417305c801e05e5b5b23b88c96d3c8f60935b332908afe898832962ec0ce0ca58b730689f228d83622b044cb0af84c95d9ca0e33150833038ac1116c2be116507f28d83622d6507b3128ef541dc18e03288c9413ca2a2ea44cb06b84ca896503f23b8aba354503305383993eed00a3ee4fff25e8f0d3fec1763f6c7561df89413d7c1420e8467f19f80513d6c2be26689aa0ca80321164f3f00b803e0ca899e1164ef706b8eef0af84553bac8e22324ecb27d8ac53b1c0a22178205356c0a288f4d4b352889e3564ec3420903d3afcae62d24eb72538dd93acc9aa2ea4ea73a980153abceae0054eab0a2818d19cc62e1de86713a7c626279884e19247730ac809e13382e91d3c7721d38941379d09a3d64dd737589163794e1318b867131fc0da2324c7b28a8ac530fca2a2b04b870ac80960b64b5b03383212b4c2b286f497f0ac8b5925ed09a3c9488f2608ec240c47ab18c80d21f28a3e1a246932ba8aee25045c72b98ba90c5c9c201483162708052342843708c853910cc2b22848c4a0ba802211440130ac9bb610d9b5a004845e875406b4278f3d004c4366d69bb60ac80120d68f166fc87aa2b489da6e3806a6f984320b8801a0c8831a28d84ee1469bfa6eb89d206985c615b9bce1349c062138d1e310897e10e45c700489da6e3835a01a9be60ac84320b8801a0c6851a0259b3213b8ad21ea8f166fc843617184d20ec9bcd01ac0122b4835a1ea888e01a443310d9b5a2849c06004835a3c589fe1b98eee6ed9bfa34789c626189da6e38ad21ea9bf201e86260ac831e0c880ae0339b4e04c84321a49be61469bae0698c420058c7a25e8ea510cc4ee10d9b5a2849c06004835a3c589fe1b98eee6ed9bfa34789c62b487aa01a9be61468431276c35a0ac89d92b4c35a0ac82aa6e389db27682e22628395276c01a00783222668399223c35a1ea82b21a49b8e0e58392262801e0b8469315a85721a447ab0ac82de89782d901ac0120d682b201a801e00b82e226183211a4dbae12d9bcd01ac4366d680120d68f166fc806a701884e2799bb60ac869202582e227f8a0a6fe9bfe34787aa2239bce12d84336eb8c4210c897f31e8f5a25ed09a41d488f6d6884e2799bb63658c7e41e8eb23dc85551eac986004835a0aca26d1a4c0120d69bb60ac869213b84f26eb84b66f3a27628282e200683191a4c436004835a3c59bf201a85c612d9bce89aa275171db5a701884e01e9bae06984323d68eaa3ba81d501ac0120d682b228482e20b7801e02584d26cc9bce0f283b26ff83a26e3401310d9b5a6ed82b26dd82a60049c06284806a6f984fa1719bce13482de0ba832e0db801e0089bfa28886921ea82fe3ca8eb23d784328969bad10cc1a610c47ab0f4897a6e346938969bae15c8691171c06a6f980127018a120ac85c61599bae131a115171c7aa6e3888e6cc85c625f46f33088b49171db766ed806a6f984fa0049c0628482a610d9b5a0ac801e05382e20ba9b4e0cb836e13180ba6fe9bae1bc81a6171497f0ac839a2bca0e925ec3ee0fa9bc1223db766ed806a6f984fa0049c0628482a610d9b5a0ac809605082e20ba832e0db84c66fe9bae28881a610c8f5e3ac8f2a0bf83ee0e68afe70047ab6ed806a6f99b7613e80127018a120a984366d682b20f4856a0ec9b3202582e20ba832e0db84c66fe9bae28881a60bf85c75d9843101ac01270185c66ff87aa6f3806a0ed9b8d01ac01270185c61ea9bce2849b760a984366d69bb60ac888e0b882ea0cb836e1319bfa6eb81a613d839204a814e0509b4e6cc80ba01a86f23ca8eb23ab8f5e005897e10e488f6ff80960f29b311eadbfe28482b213482ea00780966cc83ba1a4c3926e345c70049c061a49bce1348dc618485c51a4c0127018a120ac87aa13f9b8e0ec9b3202582e20cb801270182b228483b26cc80966ed82e20db9bfa1a48d22702861a10547ab6dd84366d69bb60ac8c1a3089bfa702834234886926e38af20e681423a746930049c062849b760a98436)) (q (ReplayFast.packedGroup 6 0x10d4beb2c58be990ac0a628582e9905cb9a8eacd6e389631790f8e258c4c6fa1e962ff1c287d189ecb6e1768dfd89cc74625062472ae86e56f9ccf63545bbf19d86dd6ccc0860238865435c0c623250c3196a2dd42aca022818d4622f86dd427cc8689c509b23da415424ce4a8ea508f08ba31141cc22e8c55067257a245418ce7689e50572879be5412c4aa90a5023206a2fd13fc2b613f4fa70ae84fd36dc2ba6cc443b2ba8db50e5c3466ef438f0ad83950bec2a60be42af0ab84390c0c2a60c0430b0a983090bfc2a60bf42ab0aa838d190c62619046471898645192c626192485b20d8859214c83621442cb0a882c93e5cfa63e54f074088f05400d09e400470742787053abd09e3ab4faf4278fad3c4d09e3c44fcf41c8fcd3d1d0723d1502f424908d3f1d0aa3f1490743089053e0d0c23e04fa33e89065402cfa24124fbf3e88fbd3b9d00a3b94edb4028ed940ad0624354f9f4188f9d3ddd0623dd4ef34188ef1260d09a2604ea74268ea5409d09a4154ee34268ee1260d026260500740b8981400d02a260490740089053f1d00624147073f187053f2cfca1c1646f28883070a9830591adb6626a839200f8eed8b9c8e2251a2e5919c21a0a44657252865589fc95a89f63df23da3dd875c95e87541270af81253a7c07a3a758bb0ad98b940cc2ba40c4b5b0ad8b596d4c2ba6d4625b0afa2592b4c4c62b444331318431893c2ba89362170afa2152edc2ba2ed42eb0ac82e90b9c2b20b9466318b866119bc62e19b4c572108c5506fc84606f42df0ac82dd0b8c2b20b842db0ac82d90c9c2b60c9432b0ad83290e4c2ba0e443230ad83210c7c2b60c7431b0ad831921cc83a21c486720e886521bc83a21b466718b866519ac62e19a47d325587d11a2c6321a25b670ae83950e6c2ba0e647d725587d51f3c9561f347db25587d91f7c9561f74e372568e35389c95a3894e2f2568e2d004c0126d944530af8451112c2be112444f0af844d878c2be8786463088a20d0a6c95e0a6428f257828d0a4c95e0a44e2b2568e2938cc95a38c639b35ba3998d9c5ee8d962f333ea2f13d7c2ba3d7507f0ad907d056c2ba0566207257a205917c08e1e163233538d4a2188cea8c8645b23b8aae354645735f8d7a2e4a27a8b48d490a7c95e0a7645319e88c9913c032080644b2ab8d450a5c95e0a564470208115910cdba1e2465720e8cb2195627f340a27d90fccb2323a2c190ecb2a8d2643728b8ac990cc8c6092642f255867623246af0388d5229486ad90ac49e12b9ea1909c22e14c629731ca295908c21a88c4fd34088fd18a5c83616aa295907cff242d629736781d28a5641b0bc9f6d905ccee3538d56322a279904c14a09a640f23086ed900c8de396a401902c5463388d2d901ccde38f8d6216a8c6a900d0a6367508b4228d258ffc1ee8d8631b0aca3198fecd7635c89c18fdc91a24f8de13f0d0923f063f32cda3f18e4cca28e44f0b3e98f098fccb2a27050873248cb68b04d3334c908642fd0c242f8df58fbcb3e37563eb33da3e73288d4d8f8c4ca354628735a85d23398df53e1e2863e163df33d8d558f6cd6a174a3398f5cca235263d3098a2418f3c5463388d318cdc8ea8cd5c0b25785f6702485720d88558c3c8e68c362db8b68dd58f2c2b213863c73558a3223263c339aa3bb33b8d4d8e4ce828e44ebb138a3ba1394017005900a3ae633732ea33521ac83a25288698efc83607088598eec09e0b862ff19da2fd8edc8c20914ff34088ff13f5d0c23f563b33288dd98ebc08205a63ab337a3a90e8c2ba0e863ab2db8bf637f906b8a890698c3c83a8c363a720d88d60748c6e21662e720ea2e586fc83a86f506f41c906d8e8c8a22318d4d8e7c94e2cf8dd1218ccf22a08d45195c656218639b2568e6a33b8e298e4cdd68e48d4d8c3cc9e8c363977d8873671c633720e894a8cd63932cd8b2a8c0638f3a0a29d8e2c94e3774f573e98f558e1c81a8874f4f41c8f4d8e0c83a8cd50a734b852f14b90a58dfe35234b41e307c81e2014637b1c2894114bd0aa422452b14a88c614b63773c1902242d63733598c6a8dbc596367636b39f86218d9cd068d16363088a35f23a82498d1c95a39ca3458d6c83631988598d5c7be06662b3246890a8ac635329e9089144c51215f8f668d3d0aa3e1634b33e8d02270486b23a88693f7d0723f7634735b8e298d0ccba2528dd987dcce2150a1f58cfc8d620d8c663678272216633b10982558cdc1ee21a6333236880a259632f28d8ac58cacd72376632733d8d4d8c8ca9a270a31f2ca8d76374631b27f82dd8c5c95e17aa31202f82998c4c95e17aa2b68758262014630f25288698c2c93e37663071299e9d3dad0923da630333c8cea27062ff2e687cd8bec95a17c8e2a24f82918bdcd7e35e89c18bcc84235e8c558bbc83a25188698bac83a21a62e719388618b8c9f22d262df20e8861407d02240762db253a2d72b98bfe6fc412706b8449048c122006812589eca9a89e62d3) (ReplayFast.packedGroup 6 0x2528dd232c82de8d9a6b27c3a6d29b8e05a9b7c3ae79f66d316ca3664805f0f4809fa952de346227a36616c8e729ac88c635b8e2e52d9f0d9a6e1ea9a681697c3c406813a0667ea9d7a398933175ec3d20f79f3294a9d7952dc4069b49fb27f18d227ee83760d882527c384fa39894b59b4e6d24c585424c466d39b485420e093659b4c3824d1657f480a05781585420e094a1815c382523520351a854251951d38d985b239ca6b28e68dc64749fc67f092023469fa9480e6b27f09faa480849a1279e5277597372828771480d7165cda6465a451d339c8d6e38b8c0a1048e7235b8e2e3738dc68d1889e8d985b29ac88c68e691d2094824a0dd8112041920e815920295f8206089939e87ec38255452032b98d0233e889e2d0a1fa480862e8b78205815d22e0e091e9474cd6e38b8ae69aca39a48181fe815a6d247482ea827e09e9b79e9a1279db59b7c49a1259dfd827e06277a84ae79f605727c929a483d20e819a0ae347a0a1483d20e8278d1a815520f3488d168185207227a6aa8b78a06480c04a013a349474d1d28d29202482a64647351d3481920e99191d19b6ca0a0b766d702482059b4c02600aa3499b3c16609f652b290a5299b2c94a2cd8cb237466c738b8e32340a2f591dccde91d66c320189659afc18a06180519aec09e02988658c5cdde8c58dd99adca0233166ab8b7a6aa8ba66b31138c523138e299abe2ea8b781ae9aac0a207d66a784583299a8c6861f4669f1c6805186fc8e286f669b024809a219631735ba43a8c5422b089829a0a5822a89066978d28e319a4c096986668f3598d9d9a2c13a065668735a82099a0c8a223086e999fce8a8a76623025a621089c262089829199ec42656d41bf09881bd87ecae687e44b38e981d2164842612c667752f8426534667329ca66f03aa66b3b69045999e3da3e1a285921c22a921666322788a28be64ef246891617ca4ee997c5f238a665b3598b16368665726a8b4d429ce5a42966531738f630e0a02112ccf6212c664f109a645992cb22368664717383827ec50a731a90a5600ce5a3939801990cabe2678ccd913c01a913663f027a63b28482e998de62e98cd536175957998be62a1749539424ca5e42457c398b97925f085d65a9662f554a62b17385da56f62a75a383825cc4dff37fa2a625946b71b486b6232662728c8a2e23266239868dde3758d722848ccd5e1e6165e18e525de65db27da5d997ece62582630797ea6228c1a081988c47a1209ed997edf0a97ea185987cb5e1f887cd082c20a259661b28282e9985ce623939781984c95e256860d983ccde33893856c3db023659b0d982e41e899660731b935d980d01e25965ff393942997ec47282b4f633fc8f6197dcc6e31a94fd97cc8a20a4571b5c58c665c650a7429a37197bc112088a23197accb637565e72cfa21942fccf6969420b42f900d07fc20a00881fd34bcc6634b645733b8e2a9158e31978e29a36765df0538051976c9f237565d72948bf9974c7be20b65cf358a295972cd6a1758df5971ce8a16ca5c3328a5bb96e8dd596fc1420e66447030a44596ecc1a35265b70238e1196cc63625065af2848cc196ac63a1e165a73a3a2a9968cb9a1f3659f31ca36d966c63e84e659733d8e7a96285ee3558e2a38c8caa964ca2a8bd62bb175a2b9963e2f63894aab02582e92a5ca962aa89c1962ce7a8ee636f359a36d961caba355658317ba2f638a4b9f2e88b9e270657f8baa2de37481ea281866995ec266061828d95dc68a23265730749e318d4e352349656f2678cc595aca0e198656715fa5633e590b9957cc46331655b087811d955cb3e2cd8669954c13a05a654f1508d2d880ca32880654b19d87cd951c22209448ff87fa3fa374473f23f873d950c112090653f2e68e2590ecb3690e653b1be890594dc8f62ac8d55923c8d21ff863e92365332ac8d4994bc66e281878d8c8ce828c8652b0338329886c816886652739d8cee355652339a8d6e947ccee38963b7226a3b5946cce691f65172a989c1944c70a1f7650f2858e11942c8c609465073f79019940c21a09464ff2b98b4d930c8e22528b3e207a1be193a4c193ec5f60a464f72cf881e1e08936378637f8df885993ce41e36664ef231829193ac81a92664e724d8791938cd0617d8e35937c0be04664cf337a4cd936e3fa25064d71db816d8efcc5a8ef64d393286e9933cb6a37c64cb22f8d55931c08e0208789930c7821e2871292fc09205a64bb33f844231564b723f8df192ce1ea05b4b8f27087171c58b8e1f364af431a29a10d64ab3588cde37c64a70218119928e34a389649f35a8cde3938df5926c6761f44863218a3fa37664970238665924ca022d264438b9864e9104a7f29f885191ecc6e91e648f2158a7a922d01225964870898051920ccde91fcd6237d4cd71c287cd332ccd62638cc991ec96629f885906fc22606f50072908329005c016401647735a8df591ccd0638a643f27e866910dcd661688d9d0c3c30e))) (q (q (ReplayFast.packedGroup 6 0x256895e18166f7255895e55266f325795199bbc9562568c0a2ec582b39198292e9ca2a255895a2b98bfe2e966eb28983019b9c95a25795599b8c35e14e6637256895e98d66df25795399b4c6964ea66cb0538bb5815ccae815667b29ca57f4028f35941ca422d6488b23d8d55143c48e1259ed5142c50e22285098f9c4e221784dd814c0da03387d17edca0a7ed8e8a2d54c072b98a4230187be2eb5eab3ef8edd7a2ce868f95e0b3378e4a37c45232318e2638a8a42148832977dcc4a1145dc37709e0a7aa847e8145dc37709df61259e89770c46611a9dc17a4e506125846a7a465077ab847e81664db2b98b4588bc8e62528c9e8b74b972e586821f34187061a22d920ce3e9206347253a4d98aec6ce27e808e19b605723d81ee8bba05621b61fb27c8a0235160df23687f225960d306a814a014609b23689653f7cd6a8ae487b08b85ea0a647a71fe8b6a21e8df221f8886259a5061e9487b43390d23f7901e1e9887a2596097236880a082605733d8222813cd52093866b02389fa1b386697edcaf22828b4d05dc09605d5f430bc85da7d05f7341b9019794c94a2538e1172fca062838dd52bfcafe96f5c971f48bad710dc4272f9fae0ef9c9572fc3a60ea9cbd710de527a083b27105f477d19ec60ea9ced7d1c3b20e99c517c6dff672a83be7995f0f13a9cb306b8459480dcb24809c9e0eb9c49480c3ba4805cb373d9ece0ea9ffd716dc5a0ec83be79b5c5b72c83a67165cc77319f0e80683b27435f0f0ed83ca7285cc784a9fee0ee9ce56feca0a0b857b77338d2273f564359085721599ff9590e12615ba01558dca120b754bb9768ac132cce7232c862151fc1664dc52030f19e59474c02605a50837929f4a9a49c6d32cc5b252ea3664d0963659094ba51f90828d185b239c8d6e38ba36647b92e60b1854a6fe91d2731857279592020b78a1232c97b67f95cc77a982de7a992022848cb25eda0dd6fed47e8d98e7235b8e2e8d18d0252e96424b9854a0b191ee303831e6fe93660e093156fec5b27959f127f682da02283466df57b731b8e625ed563759094ba51f90828d185b239c8d6e38ba36647b93427319bfa58d9d7b0b1854a7ae5cc716c8e728d992020b682de32c809e2849cc631b94b1731e11a11a9e416fed78e15c9bf9590d4ba16ca3664d0964252e90828d1889e2318e7235b8e2e8d99cc60da825249e5cc747b978e6fe85724d95bfb83884667b8578f7fa846679e4cb3252889e0aca6ba0ba898a2648cb1590e36651f94ba1018e624de54bb51f90828d1889e16c88c639c8d6e38ba3665909cc610191ee52e9bfa5e3850613c9f1294a829a4ab578f47b978e7f35bfb398a2a55e3d1ee13d8d226fe835e0d8825295fa01552ed1ee5e3a0e280884f695f94ba7df578f13c9fea15c978d731d0828d18e72340a36675e831e7a39f7e13d9cc57a3c50613c9f4d75ed64251f90828d185b23408e7235b8e2e8d9831e47b9d7a14184f27c48e628a98c162589f4575ece7235b8e2e47ba3668d18d020c7964251f908216c9bfa13d9fce51f85b239c8d6e38b8e628a98c16258a0d16fed1ee7c68e62258a2a63059f71590d47e42085b28d18e7235b8e2e8d99bfa1508d025908c160c79cc62589f46141a0d1590c542109831e7318e6259094ca5ae82c648082f27925cc783885067d35bfb42084268d1889e231978f4ad927e4409106089a1d6094920704180fa0144cb32528d6e8d28cb24818dd152ec35e094547f8d9a39a16c90824e7937e109935948cc36a0b6522355ba67a564508339c8d6e38b908247bcafe6d951d3398978d420d222474a36616c8e729ac908200f80220b6816a48b508316ca36639c91d2488908247ba34548bd23248b83ae0ea9cc548bde920ee9c4147be6b28e691ee8e6a6b222f88c62278d6e38b841251f8b8a3038c16094824a0218206252a6ca374a34a21780361b7811d488d082474a346227a36616c8e729ac88c635b8e2e8e6840651f82520928112041836a47b94ba081922248b921e99191e952ec03e089816a4e7a1fa48cdfbe79483c6725522333e88aa2278d6e256894a9a68dd232c885e8d28b9e2be882e1e488028259fb60eb9e8947bd232488a64647b547f51f94ba99194cd52dc03e0815203231889e0b6808a0278245420d20252d91d28d1889e8d985b239ca6b234088c635b8e2e8e68252092908202182da9b89bfa3039e8e0eba0aa348a0996fedd7a82a8d22346a09a6fea0a575ec0860b69d7a0eb9e8f7a78d227a35d7b02182da2b38ac2195820600f816a0ee83ae710520352d91d28d985b239ca6b28d18d0233e8d6e38ba39a7c39082480a05a75ea04e48389fe9b7604f0eb8a1279f5d7b333a04e303920d480e36639c8d6e38b85b29ac9d7a480604f3338ac248350837f19faa3488d1a7ee9fc227d90817c3ce7216c94b68e6a366474a6b28d18d0235b8e2e2528dd232c9f0e75e9fc67ea8d224209fb975ee05675ea04d7c3c5b252d8d6e4748e72) (ReplayFast.packedGroup 6 0xb889862828322378802e0309a6224798fa05a8d920d591f161cc096022891e36491f20d59a560ec98e947cd8720ec98a1364d90e0ec9a8d247d88e688835667f48971828956257891e225819a64d4897247860a6379906632a6fe6578896646a6fe6508d9230983b66554d939bf8956104882a0da876e9ed9929225e6fe657895624888b222e890a2258252258994a649995a364841220b882a1db876237786ea47c836264b4d93657993a650892222d890a2258c2630b8dde655994e3558d92348950d649c9562568c162ec591b2589949632c95625798ca0ec819a65058df9bf9945247c17e18288b222d88962479926671991a0f9992e67f9a3e6819a0e9be99ee68a99f266483be6379a863559e8a87e8c1a0d88a362d28b522b19c061de876e1b85a8711798b66888a1e2f38d220d389d629b904269ccf7615859f368f99fe22d88ba2258a0a0d69ab20b88d56688809e348824a4a659ef05f860a646992e0f99a0668f892222d890a2258b0e0f08d9237799926ac8d5697f59c72479926182895624888b6256890a2258bb29bb8c0e9ed8dde6c08d566719a0668a8d9297f59c70f599ee0ed99de67199a967be6ee67b99ba671c35a69e591b68c9a9a0f583b20e983b667c991a66f9af20d69bf9649c60a6419a0e69c89562568c122ec491f1829aca6ad891e9bd87a29b98b6a4cc8c2230c9ace68683b66a1491f1829aca6ad895622e88962479abe6aa9a3e6c0a6fa0ec83a664999c60258a0a0b884060daa6e64cc82522da928d247c922256890a24791f23768ca247de75e3938e525bd51f347c895a9d3970947cc95a3918e5e5bf491f1829aca248891e22d88966b88d4e3558a8227d8ca23228c1a2c2a6e639191f247d89c16c1d6da39396d16b8e6e6393895e5545acb255892222d895a24288962eca6ee3048c0e3779b02355a73e9d85ab718288b622e88966ad9a326a6a6fa18683b20e983b66c1991a66f9af20258a0a0b884060da836e9b993320948d5639292996acca360d689fe0b8801a0c85a7b255895a29083222ee801a9eb5a730f99ab5182cfa61825a6b0db82e1698c95e55558fb69c9a55182e7aa69a860a6a898fa6989a796a8c95a257a74298aa6365665a6b182a75627698d1604cb7a6045a630f29ab1645c3926d9801e9eb58f30538391182c60a0078391182cfa6182a7aa63482e22629b65634da6a63c98d20f09915673e73259d5907256895e1868605182e612182a71a22588b618688ba0da82520d6892224285363e984c63779aa1182c95a2579a62182a7aa6988406242861a24888ba2258fa637799060dd82526739a6a63c9916364a771673d92609d9aa9641c90a2488dde6b888b6225837a3559aca044a79a6419a6a649590767399059e6c956247890a1b1879220a59cf9ef99cd6b8e79a69559cf255895a2ec9ae22f599cd9efc95a2f98d229dad8626b5ce466195acb255891e242882e1e38802641da6a6415a630d783629da8406186a7aa698851a9845a6322e8896094892213784e26988a022bc839a2d2801e00fa34207e5a63242889622d8d5622e82522488dde69880a2283885e07e8cc200f89aa0e65a6322588b635588ba094895624788b224287921ba882a2009ad66b29a629eecd224a6676b22e88960d782529da67b79ed9a060eb9a959edc3a60f09a290e5c2a60e55aa36a8a7719ecc0c204558b31a9869662c5b036aa9a3e0ed9b016fec0966fe67af26282e19eac1420e467a727fa77f02582e163dc8b222d88ba225a77e63d67a39e898de0eb99159e8c3aa0f19a299e7d8d266483ba66e679b63a83be668671b256895e276860b9c686099e5ca360c767932ac8e990dcc9fe0dca78302282e169ae7820f183be6a5587f61f9a6a668678f3c7a78b3b680e569ad89a0d49a699e1c99a2d3678366a83ca66e677f0f19ab19decc1a10767771e893fd9dcc95e515676f22e8896092676b25794410c9ca360c9674f39496f997fc95a97f94219c6c8b622ea6fa14e6713256895e9d3a7129c66767290831d9d8c95a5c28e4e5c0675f5c1a75b39896fd673c95a54299ce2de8e4e5bd59cf2558e4e61558770cb993a64a834e0d2994e6c3987564bd92e0fc83da64d592f64b83e6673675722d88ba14e675303383199d3c95e567674b39196fd9d1cb6a5526743256895e98d9559882c7a2882673f2568e46396970566cce465b6587f61f83560d299b161fd8c20d3987d69dc0860475a7369d8d9669c672328da7219cec0c20c8673703083196c3c0c26beca360c85aa36be9aa26aa8d8a6a55afb6c38d923639af99ccce46393966d587cb6e2da961d588d6222de96599cbc0b203966f39bc895a257951f54b85d6547672b9ca99360fd9a319cac3e20f799599c9ce4659c4fff3ffa701601c8da60167230c8803a270671f174959d9c6c95e54f671702da6e99c4c5d6574670f0d780c22908321632e6fe632670b02d83059c1ca1e29c670302e83f29ba66ff255895e06666fb)) (q (ReplayFast.packedGroup 6 0x92e4d2f2358d2d9f7c0620b253f750393de18f93f594be52e1e167db04181e609067d723082519f4c0ce063487f299887d957e44e929465b3328936245a55e1968a021e047f74a187f64a3576721997668ba649792582457d1c54a7d14f533fc8f51914cd0a914466328186619f3c11288d67cb32d8c9227067c789f8abd7d1ca6221f585f84e873a73b577f6179f465df467f18c867d9f0c63a1d067bf28189f21b767af27c8abd9e6c39602d8f2566fc4ea28099bd9dccc66367647b359a4799a0e6823b363131be8fd624188828c4656f261a56d9d8e0ca1289eb59d5e5668db674f26489b6331585f7d18c6e6174d0f26889b63439ae164dc9b626b863664d674726589a62af674326489a22af673f9898abd649c9a218c89ae18d99259ccc60e188637f235a37d9c6c13a9c6672b23c811d9c8c36a980671b02f818d9c4c53a14a8cfe3bb650f029a50d9bfdcbe19854bb89f94b99bec09e0b966f71b68acd9bcc09e9865f0f7c384e19bbc13a06366e726589b22d366df0c6831e035a115995c98e995669f39ca53d90fc6c290f635b235a3599a0c97a0be664b1ed894198fcaea38d54b3518854652c663722788a214c4c473118d8198cc98a26a8cc5366cd62366647317ba47198bc98a26a8cc15eecce25ee6603284a77d97fc46677e65a33418e31366cd9a920659b312a041953c7ea259653f35b8ddd3bac95619d8ee9945c8de31b8a7d93ec38280264f739fa53d91ee446167838291e64f31758209911cd669114797227879591ee5621606447167a6495eeccde5ee6433338a54d89ec35e817c0c20474a7f1ff863e29f8965810ca123315fbf1f587de19d88317edc8e290b5f473198c6a5dc5f1b0ac84dd7a5c7fe4f55b330e085816c0db320915af3006801e0635823810a1760e99f015cfd82231a8c665cf58235d18c6e6084567159a01a822856e84a45676bc9ffe1599fbd6bcc57215aa0756b8c63220f88c96b3c95a20e894a35ba1e96b2c89222b82456adc98a2668ac96a6c89222b82496a3c89e90c5a8708780dd656c2be0ad853534dc8aa2108eee14d4d2b088995a09440f71bb86e227e8e1103cd0c68d3857d000c0f200080f521fcd2a21f8d35240c8d62405a7b13a84de312845941ad06a2fc47a739487a5698c94e93d5a57237a47942ac9f242a509b39d909968fcce689e5a332bc9fb5143c49e14354fb23794f93f2e63237aa62d18ac62a3f2470718a870566ec95a66e599316c999115eca0e15e5a2b0d7a445148c0d614841871c6818505dc14205d52330229231683c22e93e50232569021681cc4e26a899e2eb8c5238d59f3136a63d195c8e21954df73378df567bc7da1f586869a74bfb8cc880a406906e2fe59c73408cfa8bda2c238b4eeb20e8ee966fc4ea1378c4a33059bb20f863223d8cee23259933a1995f3288dd5655d95665784921299ead657e0c285d849a7b3595b2278535655e10e7c0848a85d594f98090b53fbc8d23198e5a3fb8859366d0c68a68d99651d0c68a6a265650ccee39e888964ec62e26d899223a88668b781ee33159373608941240cc66240592f23da58908ec23a232592b8279e121199dc9649cbaa1f7591b0da82e1643c93e37759072dc8b6a47f58fb18b863223c86e963ae68288c58777d19f19491c02a0118169471c2c248083c27164f0b3c2827d46ec95a20f8632463cd06463517f18b86362538b3e1e447e71f9a599458c63618ca5a1454ce3a2708e623978e52454917e46e923e491987245851bb27091ba49891c60138ca235285b218885ea116925f138836e3ae52430dba7a546ed87632c85f246e517f497917e490515339489c2398915263a51af23d883e18c8cf6463c22223251533948e5e38e9152497917f4998cee470917a086a2f9454c02a18d883e013804645f895a8d98cb235b845217c826a250894a081894a32c85f28d98e3a46e919e46391ae465915233b859210981d223d9dee3728d4d45fce5218b802a013926288b8206471a29245f58eb48f9246458895a20f8cee18c88f6232821a46958df08b8539632c5ee89a587f23ba58561dc5b2328862e88b802a013a36661c845a07e84e561ccca223da3c15acd6b261c9eb211ca0c561cc4661189ed15acde96817848a81e51f339da51d2d1e4da2d18aea3894d932348965240e4f2216457b217866d15dc57a2408575248ca92945491f00b8169225c01a00b816d19cc09a2818671182c956256860a225a7129bf891e1018bb29ca8922255895a2ec895e4cca6de9b9856a9d19a99248c9562568bb29ca895e68c93329d1a6e5247c89618285ca6a8a7569bf82b622d88ba14c84429bc891e61d892267f99920d2a7b60d3988e6889c0627ca721248e6f20f79aca24880c20c88a36364856a9b74d936959a8e0d399a9248d87e24883a6628834a6954923255895a66a99be0ed856a66e96c25ac8c1a2da96b9247c896248860a172a6f26a8a7569bf88b622e85322429a7a6ac84c69ca9872) (ReplayFast.packedGroup 6 0x2678eed5e0c24a95682415ddd776125847e8195777785846678057736f886a2853576f010802605b576b00c803e06557631a993d55d7ce4e60b4f0b3c28ff55d6c1aa09a57575848e46583575340ba3cd5d3ce5e5fb574b3989605379c0c20ca497725e8de69c289760ab573327486a20009eaa190572f43c972e227972a08685f20a4891a0898cb258c9a8e00a993a081509758c8291349c8de297a3324258d255cbc5f232c935e43c972e17c821a0a4a2fa39f972a4d6845643d93524d58c6610d90b640796328cc88f24d3572f08685f20a4893e38d8932246a1d6089895e23a9b0223287aa43c867d5cac21a39e8cee8be57278be968f2279631115ce3a115568b23d9633094824a02f80868344bf327f82e5115c4563938e5a4d78cb24d844572fc845617ca616184840663c968a4208e4e5c796960bc96315a2ce4e5c7854658c50837cf9f120ed83a60ec90812fcc4562fc84069d45687211883a08156836ba9a663469ae52fcc0ce115a52a086832a0c698ba261899a2678a468bea6165a085ca5a186120d7835a094a42240c88ea333968a5a38a5e2f48bc22fc974d5a3e16e7be83a680e568b6fba1dd5a1c21a033832a291a2fa98582ee05f97325e08d6a37d90ce3d3968e8a983f95a0c21a03384560ca8a468bea6160c68a4a268899e261a52a0ad8292089a1d6188891a24e893e014835e6c0a42206585c23339681115c21a8ad85ea246893a24f8266098829a9c482b6033a8e2a39a7f2014a8ea0218252942889a14c8eee896845626796861889c0a0c8840606585c29858baa5a0cdd25a087cd5a1ce3a8ad821a17a8266098829a9c480ce0ada8e2a398052a3a8086942825223380a202481c29fc893e24e891a5d58e723a2968a5a187861e496831f88b0e4d58bf2a0b974d2fccd92406906ea0b8bf25d68b6e5a056875d2972a5db97623378d6a82585d65a1568b5c9972e5d397765dc8cde35aa09617596895c9e48e5c9975a5d48cde35a880608285d65a05757307975e5da974e5c9a8ee5d5576b38ea48e4d4575f5d7976a5caa8ef35985a23fb4c1f1e187923018c1e38d8e91a3ae2b6099826208685ea0a6a71203382b6a38a8e60149a8e09085320418eee2678b59a39c9b600a8eee0819a8e14c68e308685ea0a6a2b6098a71203382b62469b0243d908d6c0c8ea07a9b01312cc4a11368df35b8e6e70266fb136a6f9a36c0b2a35c05a03a68d32728a221a98bde29c68cf2748396a32c6423eb8f298fbc01e065638323aa381832ccba16ca3ed818e0ca7a6a07e122a061832e8ca7b5846683268cb11884727ad68870aca8860ba4fd714f82f21099f311ebcfd68a887ada31c5ea188686b33c8cea270a26ea1a68c32e68d6e47c68bf1f387d61a1818da2ec8f63535dbb76e84867ad6577845a5752c0cb026d95bbf2049bbd92dc1aa07d488720e884233447b33418e351ebc7b21eb888692d68b70868299a2cc05a272873a784c6a21905e077819e121299db9a2be3de8c984ca0dd9b0e14d68ab33b8e7694d50a723790a596be5ae13967f3088a2320429071366c8de3378e56920820a36690ca2f7a7f15e7d79e39797a5485d216656c22233d9959a29e2c6a004a8f2a88a8e8bd68a33a0a2a9602d80a391980da27c036010818da26ce5e9fa50c332988e643050ab23b90a93d6c8d22164f3f2348851146c51a3cf8f5a0e6669b20ea699825ce52825645739da455960cd0696057eb5fa8785a25c70e2c2688f239a88da24cc4a334688f3a18c9e8c964cb226a4c9a22c36210655075419515a21c02a27068832a38d55a1fcd62368687b2118842114583b60d8e52609582b60a983a397982d60ace5260a68775058e5e5085ad71a087d1541ce523919505540d512394950161bd86e3979ad561bd862394986da1ccb1a36862ef239a2eda1bc03a011863206387d1a1aca9a3524a872a78a8627065b320fa5b196be5ae13768671e4878a1c2882da18de7a7c183ba719685f1fc93b1a16cb3e20787817c6c2be7c668574f0a3364ed68531c287d588ae22a36867eb3598b1a9fa684f1c288161e3637b255a379a12c65e21968471db87561f368438888abda0fca72190a83b3eb9039a0dc70a204a549a0ccd0617b8e31a0bca5e2fe6823a0890c58d4e352216682b169a6cd8bce2f28b063cf298a3cda09cd6e39ba29d421cd6e39ba8024218e25238c02601281f51a7e2ea21c88e21a759c76718e29a08e34e160681f9d1a225384ca06384681b008898e3bb681701889e20b2681306b809e081457b0288579942c89e942680f3e88f3534cccde34c680b02782d992ee4ba87f8de1a01cf120b241cf7dc8bf5005c1ce005680339b8d6e8e76407152a4059ffc16209f67fb2818a028b7643331aa4319fdc09207e57eb2818b495f8c99a2d257df5f7880a1fc97e95f7d7de1fe97e19fcd02e34965ab4078ff225988521f8a5a921fc54a21f67ef26c8b499fac59e36867e719387859f8d0b6407a331325cc96)))) (q (q (q (ReplayFast.packedGroup 6 0x284a6f9a4cd302394930da4bc8ca1af8251a4ac2be0ad8529a49c3ee37b962d784c9d2784692322c889a23088a698983761af8ac5a47dffa7d783d6767691b0c0a57e29b6917251864e1e06913860a00a0f69f6d0abc46e0ab690f31ba37d9e4e23e9e48d51a42ce46509690739193c5a24ccf623da3de35389f6a2469033148941a3fc11288c68fb08581da8af65d73a199923528b0e97555ff00d8042065556757f9565a3dc8423bb68eb0dd8241a1cc0c269d6763086828d563d56a56c8426563662f57f956d559d56655c6607054819557fd5fe5838c7257e55ff31a8c6e57f55673199565463c95a46350d708790d56fdc9865f8586398ba49157cdbf657c81cd607d73e60c981e31c9741616c9ea9f7577f5df98625de8c72616569b15c83d2141969957ccc6698155ef57b95f22dc960957bcb7a2db95ed992cc3210565eb0a1a6496d6cb0247b8e252b0cac62b08cf66d66423908a1ee8548bc28556423856a1662f7a171907c8e62528a2d8d6cc6610da41e8d663eb8339eda0cc9f6d8e4cc0ea3b6217044a421878c2660a353b713693b5877c02211660d317a8459781de063488d1a85a5e078618d1e85b57270d2833e79354bb28a8ae645454137d683327b1540f35b94b9412de06412a761129c4a679f447b11ea061502d40a11b849a7a0540b7a8848281254070dba3194fac5ee341a26a8858e294f4c95a17b8d06232892e38a53b709084069e04b372cda5e94e5c88a27d992d1f2c7ca066450323da5850abc55a14082ad4ddcf76410464701789ce1a8884e191a83a29d53533948cde349532f33d85314b2c5aea1c52933a1a3d544accea87851278a2a65941cc172166a1dd110c5d61678f8697241cf4a492ca11094124ed935241c8e7a5028e3a4cb940644a9126919821a24f829a58c889e23c8e364f48b5e202a33229781cd4d4c44250493b617c92c941cd3b6110941244a912641c92914cbd29211094124ed8e7e44a912641cd2ca2fbc5f2086a4665c98299110d0724ed912a44984423918e52393940e501940a16ca3924a444434cb939611093768a190c68d385d235a9b324e544434a48bee50192ca08893b641c939644a912617aa7f2919829a875a2b24f4893a58c889a227853a14c80ce110908e9f681e6090808e4d485b2503a2fa4faa0d206562fb23687fe653a4454d4c22217a829a9199632227853a033893a8758622065832230c8b952fbd352503932e4e585d62fb92914d4d32e4e58fde4bfd0c68a6a89941cd3964ed93528be92fe5019292a3a9412394932e17590715a2d68a0a652ff4bfa2fa4ed92ca17a92923a38cf6088a8ba222a53614e85322a0832200ca2598bed40a4b292928fa940e4e593524bfa8f68be94124cb85d62fb63eb4e593524bfa8f68be9412164825e4a4a3ea175932d8bec8de4ed822e44a91267808d06503a37242d92928be901e9fc8e7e25993d22029405a3dd3b63968e4e5039e0250452ff4d493964dd92ca09785924bf940a15093b6429940e780941235a85d239380f14bfd3524e585924a492ca08693b64dd8426a3a88f68af825250481260218d6a1748ce68f682068d382264318e024cb8b6e50186124eda04a10192fd03cc42603ca28541ccbee503939616892ca09793b644a9126086a3ea502a8ea23da2be504825202190724dda51a3e1a3d98facd664eda37231a90a29d5a5668a893761088df617aa26a5044bef4e593b62fb940a4b29e025048d6a37d9f7f431a34e6ccc25e1669b3162ee43a302a3a92fbd2ca62e90ce41b90c68d393b6a3a941223d8e864e5912a449821a092825202190724dd9f7e5018b6e8f69352664a3d62c38a522fb5f7f449912a08688f64ed8252092808641c9376a3a94124e59f7e8f693514bfc53e4bf5f7f16ca3916aedaba9b79f7d62ed3b6a3a941223d8e864e5912a449a2863f7a5ca4dd940633682228faa5364b285ea62e8299167cd661679b3115fcd66168825e15f68b7184861e838639323da391702dc0a24f9a0d425d096a2d68f30368321a3bd06235e91f1429cce24296567359a56636767573598426165a755a3ad72a4b247af1eb900d28bcdda3528d4e28ba3f9a39ce86a38e0827b68466833661708780fe88c655b85ea2a77b6a21b0eba009877c16673f60d3205a21a1c58b962cecb3a2705ed732a9e9b27c8d4977fc7ea259a53a4035db733b8e3160ec72e1a686411adcc2e1ad8acd5d7d83a398975d3ffd6d639696d1209cffe0b244af1f7882512ac16a04f828d128c02e007811d11dc47612884ae129847277f447776d84767b584867a0447711d84aa7a65db776d9dbe11e9dc912bc4a277b848278b44a312b84a211fa07d716ce4e3969429045c02e0078115480d20271683ca0ed9c3d787e0d201d807e78760d376f807a7b042af31082ad7bec9d60b2497713d8975785c3320b2467f23c867e01480fe1b85e0317c8cb16fbe2a23f75aeb02fa68962ec5ea08ba46609896329c4889e2d68532) (ReplayFast.packedGroup 6 0x3488d1a7ee9d7280d96422d68dc60d782523969515134d7063488d1a7eea0361349641178cdee38e83e25c18d225b0856a15ca07248384d3371a3c90e7ccf637b8d0647591ce0f8a75e33d98b6309839e258a0ed0e7ccf63418dee47591ce0f897062b898b638e851e33f84ee2919056416905e0e78f9e178856a15ca04a4838a023718cc611784d61349dea79f807627582ca0cb83529ce9ba5475ccf662d8dee38e8d0633f8a4622f889e0ad9b522bc839a00b80460c889c20d78a0628086ea5a992fe1019836475980d5a9dd8a5a8c3f64cf52ff38e8bce619984a475cd166e651cf33d98b637b8d0633f8a460ad9fda2f391ce47598664968d162708a027f951d733d98b62d78d0629188be3099fd64758b5a75a87da4bf51cf33d98b67f68dee3418a4622f91ce30987167f591d62d69d6a4bfc3f61e896ed475dfd67f68d0622f889e0d784066df86ee1a9980d473cbce37b8d0650750d31a4a2e1433c09e13382d942ac49a61640031a98001406e23223ca40d392c09e0b840f317c933e8e3933203c8e4617a931a4c58a2f4bfa28503cca2e03c933a8e385ea17c85ca49ca3364c6aa364c5aa3a4cf40f328b8e4a4ce933625285ea17c8e86327a30e88b862e03c8dda72f8d7272ca41e0ac91fa394a3068f991cd03ce22e18b8c9e3a1894a17285b288f8d4aa73a50a33a8cf227e866a23f91fa47591da4738e5203c4e4b8e3933128be38e4cc85f24cf8e4a4ce8e5217aa47628b90ce5a8901a5a94a2f16c87e2201880a43b90ea4cd93264c88e866648ca225388ee42a8a2d433ce52433a2865ad96be406cd92328901a41ba5d5433d0ce434906e4078d925bc8ca297564774c485ea39485ca4c680f24c54e4b237931a1728e4a91d90ca40b8d6a33785ea4c59272825a3ce0869322a3f92dd8fbc206006a3ed8e3d31a49ca38ea5d648338fa482319a4ada5dc21a17a85f2a5da35ea9185ca4cd933e35a8e4ea9085b2101aa3e166a0cda91c5ca38e8e8a4cfa35e35aaa434cd8df64318a7a8a6933a8cf81cda8fd31615192dd8d7c1ee8d76977172a9764cf6a3b03c9311a5dd3164cd931239380f18e3e38e3a3861210185ea17c927208688f6094a2929cd933e4c692de39185a28fa99f2a5d638f184933a8e39271218c86218ba22d8e3ea3a3a3840608688f6094a2922a0808696e8c9a327820600c804a0138262047a3fa0a3a38e5da881a96d6a3b3a3a5c1218c8e62186a37393a7598f2e3ca3938e5a5c263cb5c18e465c04ebb8f28eb9223c2a6289888d841d6e21fc96ed828de927835a0768184517b5ce86328999216c8d4a7b5925d7e6e0a284184f67e640f30978d6a16480f19f2ce8aa8147af1fe8b6a1eb4ba32e8a7c992cc9421d2a4b1a8cc01e0ba692fa4b8d5121bc1ee21b62ef07ba2eda8bc1128836a2b17da5a176bcd223469dada89e6ba98e6a2322f8cea2e3657731fa57596dcaae23d888a22f8d4a1b786ee3278c9a96d6a1f184a089a86cce635aa3da3e1cf863806a1733aa8b96c3c3666c365e7253a5e5a84c6120a65f430889f33132853511cc2f214f9f427929f3218484727cf6a0f088a73a094421f08782512a0ccf22a08d55a82c4d258d61f3231a1f20448d5a88d69cf252883a88b8c9e8c38d4a88f862e27e80a223888b633c8cea92d89c28fea9cd69adcb211684ea0089a693adcd723ada655342c99e3428eee14c6a0716ca8c58c8c94a2398c9e8c844b331b854212c6a031848cb1784c06678469ff00e804e08d9ae1a7ec5ee14e69f79988d55a7cccee23b8a8e35569ef5c99b71a7ac4ee0bc853e109a9ea7cc659333b9db69648e29a3bcceea3b8889a7ac95a9d9a6de24ba51d199c0a219965579558dd1218e22e327894a72f8861a79c31e9d98d028ea69e30a68296231893e99769df0c7a7520c689a2006822996cc046013826a96c69db206a549a75e6da58d8dd58c5c94a35ba315a74cc868b069cf1a48dd11f9c68e19887e5a72c9f22ff8b49a71c0b21a880eaa70e66a25a69bf2b98c0a92469bb2b98c0a2d369b70a1814aa2fe8be066643f1d8a43da6cc76205c691b288834202e83d6a4669af01780ed95fca2295f69ab2878a7240d897a0f68395a69ca220d1a57f29ca57e06769a323aa2dda67cc323a8667b0d1a679a66c082954667b28886a201989dea3383962c7a67925dc1a625d699702d8a220d183058cbc3628cb69933efa98f3b780eda62c0ee3b48ede3eb900a1908b1e29c5bf33069bf1a61ca22a46591b0229919a60c1664fb697f1cc93c9a5ec1664a2666f99b8a754fcc1664fc69770dc8d49a5ce83a25a696f134a639a5ae7da014696731688e68ba64d323ba4d1961c8ee33da585a58d07e352695f683893e938695b92188c93b2ccf623da3de3b28d4da55cd0614e47af1eb8d91a54c5d66cc694f2398cae96262ef32ba2eda4ecabaa4e694b25289418dde37609f694732ba3817dfc5d67df694323b8d55a4fc61a802693b23b86eda4dc7be2ec66fb)) (q (ReplayFast.packedGroup 6 0x358c7d547ccf228d8889544c5b24d854f78749f060d49c114bfc5fe03c860d499c4be06ea259496c3da0fb9fcd495c946a1252531419e7d493c95e25088ae0a4524725385c1483c7ea4ff50db63c90d9480cce682551ff70c9c3a11b9c2d448d4ae531a66653d511f33d8e91436c85e0a55067872a1c6347a0f5415d30e39193092eec22e9c449bf23da501242c8d28a547a79d381f621c46fb1be8d621e948772da8ce637c4193441819244e90da448911624289be41988de1fe8966403a2a244790128a6819247f9056499887610d8bba480505747f9122445890a26f88de41987fa25990128a68a7a06490562ee89be483505747f9122445890a26f88de41987fa25990128a68a7a064905617ca466246993a483d1420738d668cf51ff445924e445912224289be41988de1fe8966403a2a2447914929fc95a29f511f35aa4cd419c90a44c49bf26b89b626f89a2264915247f8e4e4969e0246d490b24290d929fde0229f4d0f33788de35a8e4e93c490b2429116064911e4398d0e452906645fd24645f50672ee9142073a48217590ed343c04600e8e7e494490b24288f2445819244890e6097895e34388de41991422468d66396993a77f8836073506741991cf17ca465242d122445871e208890a473920d494c5f2065a9e1493de02439520f18b90e644687ea18fa1b23968e4e4509e0245251cf235883638e8e8a39f8bf20979dfd242d11606481ce23a91ce3a28e7e64e890a246906643951cf0739116064920e23a90e6343d116064895e0869e0234385ea473520f073993a23a90e6246890a93b90678ad906547fc9ae26d89be268899247f52034948c6649951ff396915249551c73198865422c8f246350670868d0d380df0675283aa8114bbb25199392a1c83e18c88ea4634a7f35ba5b1219cd9e8a690891fcc8d229f479f39e802a013879e89881f51e7ccee39e895a18b88e6219891638aa65e17ba9fd178ca86827846e1209db9064d0da448862e26b89b60138046268803a23d819213b845a44590e6257972a0869ae2336914a0978d6a1749066380aa1a43190f621b81ce20d88d23f1832a0658bba1fc879e0828e461789141419d72a45291222de80f247347f37609d8e13d9d65129d1c6480439f7de84f6836439b818839a12994090e6e0621249409064d11623d912226b883e18c8046268803a41990fe46391ae33d839e47581920e68bba483882e47f87f21fe93d5483c1122ae98f947fdad26529a1a64183e64cc51d73a3a535473c04600e821a065829946ace7a76d506743f89b601389a200e822246b8cf68ab832214d8eee12e8609416ce8e23d8cf68abaa0e7d0a325415d1aa4708cc7168a65921dc7fa49392662fc825e168a53a99688766534bf335a8d664994acb08699b921bccae23a886d2a7c1d23fb4a87827992a11a847e7ad471b17b8621178c04e26d845a26f9ed50e7ccf60e74527391a6650e7c95e08b9ae10a7dc4672683ae73640f73418a4617880f62d68dee0a78e62507429f10193c503dc52633d8d0603d85e2231871a5d78c2e37b96da0e795d20a7885f09983911c6ca4634180f61788dee1c68c2e101832200b83920e7933d1c6c52634185e237b88c60a6a5f9147c91a643439f0fd83e221740f72d7852623180f6033839e066a1d6065439f14988be23187ce24e871a0a4a7d103dc5e20e78dee38e8b5e34180f630da75a149839e1788b5e38e80f630d83f60f8885e0ad851e0e3485f75c8d2275a451f26b8b5e22f87da34188c60e4802e007906657b40f72d788be178839e37b8e3a3418cfe33d852629188c622782b60d8905603d83f60f883229ce801a00b803a147885e2a78a861b8a3fa7948dde8c7aa0a0e49b4a2c29d6a755893a0d2829e547485f2b29ab627d839a75a8d1a75d451f3419c5903dcd0633da3ca34191fe0d888be1f68e3a33d905a90d851e5b682b6291a3fa33f8cf622f889e0c8a73a00686e203d9e5223fa67e16c8ccd147ccf60d8a43638e8cfe291889e0ad894a4738cba147a6ba2fc451f1478d0629188be2278cc6193885e5bb96965ba87ea77051cf252a31e8b7862e270505b0d88e3a2278a9e27f89fa27da5da416905f252a2dd416cd065b6851e3418a46231889e16c83229cea10609496969139dc1415c36233d8a4622f88b622a88c62278ac22b389fa331e73a1b845e337b8d0633d9425134c1664fe439f33d8dee34184d25ff82b62918cf633f8d0662d839e37b85e22bc839a01196a233145e30e78d1a3488cf6341851e62d85e2134905680d8e3a34198021498dc6188505737b97d9331db522bc9dae28089c1134c52633d8d0614798b60e785e237b84fe13498363488d1a7eea0366f09641134c4fe1498cf633f8d0614798b60e785e22c38dee29188c622782b613483f63319262584825e415a1fe614859a05983ce3d28f0609f81c20929511415cd0633d852629188c60a68b5a101986d331c4fe33d98b61478d061498a46231889e) (ReplayFast.packedGroup 6 0x4c349837638056672832e0d783626229a1e01889d62879efa3c8900a2609bae68e498301599ca0d89a1e0cb9d8e0d7988a0189efa3c8900a3c38a1e275815e2d782a224c892e24a88aa22b890e224942e09481a61868e3610ad24e51641a72878b5e24b884221188aa0698e3627a96ca478953e2d8898217d969e116842a5aa49eb2d788aa24b8e3621088462d98b7248e95c226085f65e5845a5f1842b10a99f5069ca1e5b698162dc982e29c8c321a99a15057c15e2d78056672892a22988ae22481a668e89ea1f38c32895835e09494722db94e127ac15e0699a3a01599ca27a9a1e0d38a1e34d96ca2da94960d79619525c34e50bc9d60029a02763883a50b4d3727a9a1e287834e275800a6809d8e01599ca20e8b7a2db8d360d7942f62280627be8f224028a6e29c8d1e1a386a61a89a366859a1295a875e75d4d370d3800a680897259649eb01599ca28d836230aa73a622834a5879621069c05667281a627a8a360d8a73a622834a5868b7a59149eb38e88aa2249a1e3558d2260496d1069ce3a2d78056672892a22988aa22487de41f9a1e3558d224ef415f2d79d8e01599ca24a88a622a88920579a0a1869a3a06987de41f9a1e35589d60d38d222878bce29b930640e835e3c4a7de62241a70579a0a1869a3a01599ca24c88aa22b8892069828e8ad80f2033907e0c68b7a2db9a1e35584063489855069c15e682861a68e8dea0029a0206995ee2589a163099d75069c8921869a3a22a89623938e5268595525538c2e355415f2d7800a680893222b85ca37b9a3a0a4815e17581a65528b6a55389733089d75069c00a6808056672892a22987de9f4813a0ef98d9057cb5e24a88a654e8b7a2db95aa56c8c321f3400b069883a211815e02481fa9548d361359a3612e893224b88aa22b800a18786120a39a3aa2e9a0a38a853234697c1002c15e069809205a802e34d84d668d89ea12e99f67638056672840a105832e0d783622ef988a68790aa347800a3c884ee402832a2868a6d069c0566728d360579a9a65b9a2a622834a069807676388aa224840a0d89a1e7be8f1e3b68002685a64a68e8d5634894e5069c93224b88aa22b889216c861e1849a3a38a829250b9c5a0d88d564a6415f34d815e069949a68788aa22b88921359a363548d1e0949299069c15e622834a636806e34d9d8e01599ca41f993202c812e64382a23b38ed23c482ca616897268d8ea612f84d667d81a665b415f01599ca030835e52580566728d360d780c20ad893224a883e211949a13580860149dca41f815d772da3622a88926878d5276ecd1e4c1549b76e98d9517c6a25944d377729a9a01599ca34d988a0309d8e0d7945e525c34e6be9a1d34dddca763805667288ae22480e20d2824e5178d360d89a3622a88926878d52347949934ddd8e2249dca22b80e2093996e0d2807601599ca34d9a26a058f1e3b69dea63694969cb9931525c0e20ad883e21188a622480ce04e80520269a1241f9a1e1ba86a25255deb34d83c66895dcb20e81fe22b889221182060218251763c8421178496119996e3bd99f570cc0925a14d373719c31015c2ee015845e34d9d8d015c842211805613b84f611699f576bc37610240570158f1a3dd9dad76ec26e65b5d8b02d80e5015dd8a24c883a22b9dba785805601f806e68498da19c9d76680a552184828e4ae5dbb0bb883a22a88ae27189ee27889ea2759a126899a36687867263683be6808c1a3718b52221980e618875e12f9a2e34e9a1614d99f668e84f62f5937976bc3321535d8f1178466a1e99f5762da0a13e88aa22b82ee14e893224b892a243924e4ac5d8375d99b60ed998d75dc3c20e99a253f8c33601884969e39e15203c6423f8880d2e0ca269c0a80e2e05d6725d8ecd3b9c7a29c08f323b981812adc69a1cc92f62ad93c9755cc3220c5cb31f3a9b61f05c33280888570bc9862628ba96f0c03a011818d6e9e0f28728d228705b9b20193c96d6c8be38887cd502c69aa5f47c325588a61f08941412c14e063450f4129b5a1439dbe1269e2d0e6c39a502a06111ec03200f818d0e6c47a0e65b5b412850e12284927725b4b0f6a7156b8e21217e4bb788e8e1e2ea47d71048bb605698f21f54bb79b28bb6056a4ea1285ad373e9ed20f1a171686c1ae07e594b2e7a52164dc1c292358bb39b98b964ac066a3357330199731366cd623664d273988d25649ce8296e508745f9085643c05a9cb48633a08861641c5f2a7858fb088a95562dcd066d6585345fa8a560ec9de60e539733b9395429c542429584b3a2a0c934dc84634d569727b969542ac34a42a580f2b9a9c9600ce3e92a575f39ba415156c63615657076498191430c946430516345881915bbc94e92e56eb234a5a90c5e92a0c556c3235a3515adce62a0b47f71fd92955a9c83e64d4d3722b8d355a8c94ea16455ba1b81910abce46899400b34789ce0ab855a002a8063dc569701f86492fdcbf67dc8d91590d72a54c4c7f984832a))) (q (q (ReplayFast.packedGroup 6 0x52392ba1688d7e24f892e256821a683a4660a38e0e3878e1a55290324ef8e5a429a9125a74a9f4d28d6e16e820e52385a235e893e357981e3328a9e683a4661138e0e81fa186396949d2a7d5ce2a795c5527d74210997a1395ce568dc548f4e2952e24f948e56c91ce5324f672398f65523c20e523959e527964616a893e3578c6a39694a236791ce23a909e58b55af18c81926f08b9a1f7559f523820e56b9646527d59e35e919e466949e50f55af24f8d5e39694a224291ce56b564724f94ce47395b5523c93e596948d54bd52e5919722557972a5234f673d98ca6351564708385aa0838e5e54b8d5e4e29646467919a50f992e6508c5a2a38d9e9f895a1591d52e567d72a49f552f083893e357952e5f4972231a8e5616a8d9e42b902e56788de90c9a0e5e2552f24f952e591965b473955d591d48e54bc20e397952e53394a316a893e3578c6a2378d9e42b943e40b9a0e90c94a154bce5e35e8d6e24f8916473964642d962e3fc85ee89a8ef654b95b68e995ad591ce5e16a8d5e3678c6a56d562f42b902e56d88de90c9579588cc6a3978a5e8cca10278d9012123a5e153fc3662b3549f4189941526c5ee4fad3eaa0c545f88a8965427cd7a17b9499385ccee35e8d6e256844ea24909e48e45131098e5e820450b24f89160a48226228a6a9095c24a9ca8241083c93e0838e16473820e385821a24f945e5278d6e5f5859216e820e385821a1448d7a35f8d5e24b895aa8a844e5e9842681e94fe1728e1a09596d650b8f8a7cd8f6a552850a23d854260c54ff385951a0834f6727e89f68b74e1735b92d5083c5125278d6e24f94d253a945617c91aa543962e52f8e163d98292083964687d4e1735b94d2357a34e591a339144cd6e588945635e893e1449a0e11345135888e16387949e35ba42652fa67635b962253f950e534825e5278592387893e35785423388292083964614454ff5888d6e45d917a3858e0a25694fe427c93e24588e688f8d5628a909d53fd62235b949e58ba67652f8d7a11394d238781fe53f81d277c9647173948158bcd6e24f9a0e515562335b8e1e24fa4664b553eb63e93ea89a81ae57be70e090549f35b893e57b9572919949d587c02204755ef35b974617c9571570c4f67db554b8458c7d54eca128bd51e34789f5d54bc8ea5d95527097a37610d551b24fa465538cd7a23d949b088a26a3bd8249525c4667b654730f583e67d954635fa8b51517ce0e0a4542f0fc83da75f90327eb523b35e8d7e24b895a08888f68f7a9f2a3b89229898ec9478c3527934d37211a8f52ddc1fe95c4b6b210883a36e8cc12d8cb626b64b676609af62139ac12d8daf63479a6d27acd966b949cf24a883a243a50e31d86c21e349833dd8f2d25cce3a348968120fcae62808dba2d24647a0e8a7110ac8ae2248251093c83a22988921ba86ee1d8a50d017c252080400b002998e09399f265b805ea82a602680827a636405f10a988a002998e09399f265b805e0cb835a0db99ca67e9a1e02d8a221919a121a880ee3b3897a0c184ee13d843267d464702d800a66399f265b805e20e8c7690a868e11784c603b9d6667d424f10a800a663883a229889268d824e191832e0d6836e67299fa68789ce347883e9438c7628586ee1dc875e1d89a0268983ca636483f6878a2262280b668480661a8a66d191c00a663809e68d988a22988aa2248f160b89a1267e89fe6878d521ba8d1e0d5945d093d9fa10a988a65b805e002998e20e88ae224824e20f832e0d6836e6729a1e02d8a222738d1e1919a1231d868e99b483f10a988a002998e20e8f16684884e518833e0d599ca6ac9a1d10ad9fa002998e0da892e22a890e224842a9be9a36646837243389862829a1e3549a023789a263478d9659b83429ce99c910ad96e67e800a663808a0da883a22a889264683723c58a126879a1268d8d522138d1e59883426729a9a9ec400b00299f9057c6a264a40571288169002dd8e01599ca0ad884220f815e68b8a429c3988a018834a0028ae627089c627c8a020b29a1e68d8f1a3479a71002c00a75d9a01069cc0a2b98bad057cb5e01599ca24b892a22988aa224815e06987de41f9a1e0d3842a68e8e263558d222f39672619840660d442b229892a2d781a61f3815e24b88aa10a8e36186a64910ac05667288a624a87de1f3907e687834e25c835e992893224b892a22b890e224861a094842925cc93224b88aa9d4a256186a2b638d952d069c15e26089ea25c988a0d281a6597962e2dd8b7259a942e30a9a1d069c972622834a057898227a8b5e01599ca24b88aa38d861a0699a1e30aa796938951a5498b7254a41a725c988a0d28062057898227a9d8e0a889d6287942e7be8f0e3c8900a0694973057898227a8b5e0028056672892e22aa73a9cd8a36687834e25c8e36938861a5484973680965e58b8b7225c966927acb5e01599ca24b88aa2249a3a38989ea9ce8a366878d560d38d2259c49eb2d7892e22a8e26622834a) (ReplayFast.packedGroup 6 0x3278d4a0dd86ce69d43fb0869e0259f85b25a095120fe80f20a684565a443fb0fe96d217a94fe3948e4e10197790fec5d6086969e0e08d6a16284ee18482260a4829a7f3844a096817e7ec858213d8f8e3d383f9544de0254456d35c78e4e5c5568318496815b2c25e33796895aac25e5a2569f0e498f2055828d5a2cd6a0e085d6a08a5c95a0d68216c93115a0c21a16c967e780a1d60e48382187a022175936159fc5b24d1567b022837298e8d4959dc94a90aaa264175673252887159bd66e7769fe61219fa959bd66e779846a7f0566f127846e77556631dc898e3bd565f6d98392262aa31413ccf68e8853906ec1ba09a4bff2b98bfe413565b596967e1749679596c5d6176970d591cb3e05c4ffb00881ba3fe562f97fa0a13d9d7763d99dcd588c03e008816952dc01e52d526734d926557eca122aa55f702282d9576c8f68c9526749989412b3ca369ce8acd573c5ee63e55cb33ba941571c24a0859a792b3c222918a2322b3559f3b6990d552cd0608b853aa57a5060a6553f02f819a06582669198115541ce5e5414e4339094b154bc5d69204eb32678eb137dcd626518df554ae0b27af952a126849684c84ca786552b82c9ebe119a069546c25e95954ff089822e0a68bba3428b5953eccee0138e29538ce5e59d54b38a191271689125529c21a5a2a465528c21a17c829a473893e39fa66238b8b9a06495fe58c4ff707488593e5cf963fd549f8d3857d313c44e3128c4ea2e549b5daa3ed1fccc661fc4beb2018be9524e2c646d52074818241523c0f2919548b7329e9e0ea9fc550bc46611b9f0948ec1fe68684e1486d21a48e9e5e0ee9c4d48ec3c60eb9ca1486dd0e7b783aa80652170a783ba0f19e5546dc8ee33b8e7691251b322aa23a8c051a72488d49465c9de01c8641461c14e065518338d8c1238a5167282991a1d7916545cc45e081516731d8f160db86ed457c3aa0ec99a5456c9869e151570d183da2af4eab25689562ec4e1f3208c552e9c94e1e34abf016a79906cc1b208d46b3251a379198c8e6232428b28a8ae62ea8e223878ba627e86620a280ca6bc814a250874e794a4d9198c9fa1ac88ca2af88e619b86626bc82861d340cb0328ea9418c36e1044e0f253878532fe20e88c8abd2a3ccbe8ba47a723494f9144ce5e383420f6f19b8215c9ba9013c512013820e17ba929083ca8e013915a2a3804e2389062083948e0978d5e24587a645a9156457916639785ce429a756a5991711e9cc72074890a3d68e5e3f9947a4de8f821e9509f15c978d2a7e8b67b88466824404f0138a9d382cd1e2f09779142c50e3bd839911dc50e49d41f70e69275013ca8e144820e52385a235e8d7e35b893e17c909e3828e0639e861e0a4822668382962308eee40c804e95b850a07f81f649d84760db835a29341f7a7781f6460a06a81e9f368129fae77b83e213e849e5c694b25bc51834618572786a0b24609f51461ddde7c59fca460c48613d948907de07e7daa1325a6a005013c51217c909e1878d7a0898d7e24f829640c82922288e7a2a38d6e24591820139766142a2f607da0422808092129518324f851242785f2523820e1878d7a0898eee35f829640c8e7a4188a8e35b8cca07f929649d8476a218a0a2c68565427c51217c909e1884e1b84d8e1a820509f35b85c1418c51235b8e7e2a785f217086211e9c5ce8ce462f954801a9a2404f013802a18b87a5386c5728024a9f49a8a8f3868a9e2a3893e14491ce083948e35e844e42790a64b48e7e24f91ce35e893633b994223da53656b9062460a9ea461509f24f91ce4ac4e1b1448a8e39f9499385c6128fa4a8f2a7893e14491ce523820e35e8d7e2a391b246d909e5808e7a65088f63868922385937a54aa9ea553509f24f91ce35790a62378e5a4dea29642788ea57d4a8f083948e1448a9e24f91ce35e8d6e3578e5e2428a8e4658d0617b8222427a9fa14c88f223a8ef633295da57e824253f9621465d2b242992d12a3c20e397948e1448a9e24f91ce357992e65088f6316909e10d90a242d8f82407a3322a3a33a17392a92a3d1924658a8e5604f677ae846a7a74e0f201994e9964a9f144893e47392ad144c20e5238d7a35b85ba4a0934a1448a9e13b844e38385a2109a06a173893e919953d2a7ca9e1448e0e4a094e224fa46655f45134d28a9e4a0820e1449216386957e4858e1a48688f633b8d7a35f8d6e357892e245895a08691a65e7890a5e68f668f189c1469ccee4858e1a4868d7a48e45134d28a9e4a088f633b8d6e16e820e52385a235e8d7e24b895a13b842611391a62b2821a144951a387a07a5529f3650b96ce477a8ed469c20e52385a213b8d6e16e934a10992822a78d7a113a08233b91a24698e5e572923b4188889386c95a46b8e19478d1e26dc4e1b385923a387a2692a7ca9e524949e2a78d7a24f844e13b8e19527ca9e35b85ba083948e168893e386842681285425394e1b5109a0e5294a9f2a78d6e23a934a16e820e)) (q (ReplayFast.packedGroup 6 0x943a34290a61c773f83c685e61c30d5a0cd86cdcfe840a1794fbcc2e1b68831483d20e4fb611b2f0a705845e8da99a8a7183dca0a6465e9783d88067a561070cfa0cd840c3c67b660f74fb880a4f260f313ea46d836c36a0dba0d983bc3f286060db5dca16d832d2be4b48a5e4b360af0ea9cfd5f4cfa680249ab26389aa2d251c73378d624714f4b8a185d23d257cb5f297d231997d5812e17a37583c681260a37339ea20ea9fc9827dcce824dea20f1a0c181fc3fa17055f757d82da02782413b2d51e3b2607b23aa42aa89a9a131ccc7297d950d1d0c7423c060737b3846681d606706ba6d5818c1664eb604f7b49cfa0eaa001812d9f27b660439c48d0a0c85fe7186a0cd682c22e17a8cf68ac822668285313bad38299993a12e3c81a2e38ee97f0e6664da4feb337a5ca3faa3a57eecd668a54fd317aa92a2578fd164ec8ea64e96317dfc5da37d4b772dd81cd7dec54279f5f733168c668e081cd10fdffa84983d27d741bf076843e06f43030c0a80e2df51d301091d17d0c172251a699460cd06460559f251a3812a3d59e3c74a8735f89162a188ea07b8a8d1c4c01e1c45f3335892c97b5d4aa18f94ad7adc88e3cd47131c4a52d2cbcb2e1e05e7f074a90d1d0cfce1d05e3797b92a5559d56698b59ef5b699ed32dce8632d554b17d9549598c4c2598497711a8975772cbd277251970d1a8d1387c73a4654c0333a8e1d2daca022da483f300883d78bc4c6966583b01998394e5ce7a4e55a3723a9a35788c09a90f4b8b2e48b8a2e681922705abf9488b8a2e4a8c2064a26d69ada6a11353b728493b51f9c71e1f95abb6af9ab9786ce8296d5df30d1a9a977accf2a885dcf255a5e952ec9f252e49770cf89753adceb63755dcb0f9a209763ce829705567344956575fdf3675f83f281e5d77788826e73c4c6b3168c6a8e092ad33fe1be135a2e52e3c8be33f8b8d2e0c7a20fc8b81759c21a8d75ccb99994251eae95e1ea82996ebe5767cc4a8f2a389c162ecb3e207a91619fc71286f864e20781de19f516362e8c264585ae739ba3155d9c63218d97656b8e0c67f283e67615a3f327a22e3a0a555329ce7633b8ca632b8c868b091f168ed37a4d5941e9999399687e56215f51b733b8e7647c91b6329a9d121bc8f632b81ee8bb886e0909a8e6874ca72398ca62a68d45689ccae6895a3707a9255689e3a26895a2f3e0a3d95dad76a8815a2b76183f28315a2732b81ee21ba2ee6d3866a3525a172398cae07b9a1621b5a1f19a8d51685e2ee8135a1333d88e69e45a0f1f48191682e25a9ab5a032398c9e8f059fb33da25d67de2e62b159cb1a48b49671c8a20a358df63784e164ac21a257a57a53f992a014598f47e90ee014596f8549ec60ce9f591d2c74a05c595b070a2bd651c02e0ca5933636853523fc94e23f4acf0f19ee10d9c53635483662b3592b60790d563ee1e201458df8ef84dd636c8ca845a8f1622e60a216518317d9181616e9e67db518702f9185615cd0617d98dd56bc63656b58378bda51d60bcb9e06645078129f3e141a0b1607c9320a358177d78bda7d854ff95e818a01447ef1fb8cc62dca312428549f17aa7ca10194fd3f4d1ae5294f4b52790c53d0e28a3f7473f059859a2c783820f38f423d28f823f4873e5e655ef23785114fac22234185eea7ea26a96893ea57b86212d1ccee87e8b45604dfbe20a57eb244893637657db013a4715f1c0f252957c3954a52d2e9c6f62e957a79ea9cfd167c25e16757a32c0a51d517df7e3f745973598596517579f08888f69188cf68ab8e86a2b505b3a390595e2c5f634197895decce65a255ef12e95ed46ec8f665691ba5de57473e09745421e3fa8a7505b8f78ab223d8a82416459f9faa5621674cb72538d6e16ca3b1217e8023248cb635b895a45f8b3e2539086671a2c222aa34a6b8870ea25885e250579b1739b315e5c5d692751f301391f15e3c21a875a9695e2e46624f91815dec5ee23d8e7a96594f92cece5268f4b2f2cb8b395ddc9fe2848d515d9c7de064575b08b85ea33d853a4cba2b6098829a3a1aa06896a9615d1c38215d57435d097467b283ca71557470f083c673c574374e9ef20efa1611f0c0d222989421f0a6055c8c02600d88f623b81195c7d72216897455c6dcfe85e83ba802564f7f283d67615217391964d0a7d2167f7829e0ea9ead50bd7da39397d1120c4828199e9e126a0ad120d42e7ae84828465717986a63a375570f02d8a2299c56f3019a9c55b6c63218d87ce06456d30508f5e8938ddd5a4cfa62c08ddd5a0c9ee2094c8f2528d723238dd959fc9362e5a3f9315c83aa52444726e8cfe01484463155677009804a081564323d8a8289ba86aa2e43fb0fe85b24ab423b08f968608e54675909465544c03200682053e3c8f68c982228ab84ca4cb4f0b0748f0a8e94f4f23a96751b3e71214e81ae6a344ab52d97590fec5b20fe9275115c082a6684a90fec5b20fe86128a489be0218e8608682260a6820602fa22e) (ReplayFast.packedGroup 6 0x9808dd6954840a8fb9c5a72f8c1651ca4f364192a972fc0564908096954a602375840a8fb9c5a64192a6478c962421df5a82e83428544057015a559191c1721c7a99a95491e296e809a19140570158c169844b2f421a29e253898e72f89362cb405795681729848c2e205805618b94712b0c9628ec405705c8bbe30d881e1d8a43293c808201540d70358ac19c1c6da12854e339494e19bacd7e35e91519a2d1ee9a266bb291994765183919aad51e9a6cd5623b81219a5e70ea0ca7359a2d8f29135c97725981561bce6261b667f2bea67d66ae7b666a667f8588bc68594c9b326970651c91e68ba649b5c194724798921725e91e2f69ffe0f59da12becbce2f6a1712bdcafa290a5069d9832217b8d060368e2a24d8af6725605f020a05d777c3328305413504a0b92beca2a2ec8baa70b8afa9268c7976fddde76f83ae78966777f2a0c20eb9ea1982e60a6f36673398a8755c0ce62397970199bce624cd63b37d69ff60f6a15941de3b241d64df222a4de0de665b7c3844d5c9d726a7b9f3d5c9e65a0cd97267a8665b6d883326ec663b98ea1562f6a15198ecbe22f9a16198be62e8568bc6855662f2f58be285c60531c2a051989d93e1018c361d8a4321a8a61b96892f1984c96296a64db932a93989ad93e90ca5c21a89e123ee904629c896a287a269933db829369bd954ec2b254e464764fa55690ca5c228886a219164af92ba4ce82f83327b2660b7b183367d666077b483ae80065ff8519f560fc9d9597dc9860c865eb348a919978c0ce9a264f364fa556978a4f21a89bd5978e67a96de5b66d8643390ca141764e7ba5935bcb8589ffa0ee9cf1610cf161b99842611e5d66f258430ac983e6108d4a3918a1258d98463228b896f2e13e1a99bc975bdd6e76465d71a5869a6f4564f5939f3d0cedc4a0ce9cf1970c9ca2759ecd64fe53a858564b002993e0f599d9485d2165925d6f9709d620f49d6d970c3ea0f79f1596edb626f5a5b70eb9b817d4c46a76f5def119849677b5d937649f520f59fed793de5a79383d675664cf933a4ad96ae42685565a39689eca6d883567a865a3968834a0d39bd1968e0be0d49bb1767e1667fe83e6767659b7fb9ebe0eba129933c3420ce9ea190fe43e71c64772d69af226182e10c7c31e0c6898600682e1903de064a6562b92e962a9039f61617d85e855a47673d63138509cea0ee9ff158ae4ba8c48346858873a73c56275898e5a58a553b33ba51e352a4ca2939539478e4ce478659785983f27675c1f7689c1e0f19d5995ddebe84a83c6739644f90fa44e0f1a1720fc9da195ccb023894e2f2c08e2d95be44a7d865579079f6194edeca0eb9ff9933e4ce0ce83466d864f385ca1627b39ffe6f59f622759df193bdda293add5a0eb9d6d938db826f683e66d164db0f69b71933deca6f483367d7466320e866192ee13e6f283467d564ab92ea4aa7d983d280064bb7fba12e0f69f5138ce2f6256a5a238c889e9b764af7d79e4e0d39f3d92ac3ee0f89f1591dc732850644f7b483f2756644b71c83c6793643f73e83f270764378559da77b183c673b585f61787361cb9ce951cd4727d99f160f99d6151ce43651c83da769643780083f275b64337b083ae7fc64277fd83ae7b1641f79383ae7c564172888a6d60fd83e3969841903c73a71c4c87321a23d8fbe7a60b682e232a8d498f9c5d256c51b30ac8d4a46c8d5530fc9fe30f63c74cf8e464ce63c34a8a3bf391929d46cca1246c63b3257a95962de9064f04db762d8db50c0ca260c0638f253a69d8ddd41e39194198bdc8aa24b8e2517ecd7e8bda6960c485f98d4d33639693398a2ce4e58556fb9d296f9599e28a5996343226889e8cfca4e963631f05380c98c5d306393930d8c4db266f5873a6f25c5b716a90a50862eb89ba302355889a29356f75bd8e5a5be62cf047812223d90d58b1cada2e062c35058e4e507586b9da8e5a39398698a5d41a396941565dda9e69f884e65d59b34f08e5a4ef56d766c96d58a2ce4659a626b348a0c5886ca1e2899f5d836e0f66f8871e1de92426fea14e85b835a83680667849f6e3ef80b6a6361f736ba3052f2c3c673f40af02ba1c26f8a70e2f240af8869eda2bfa00a27280ae6f8a70e0da9f6e3c5a14e1048bbe305a15e1a5a57e87d40af8869eda025871e02b9f6e89aa15e897a0cd89acafe802871e1d8a14e05783d69549da9897c0b628891961a9903640e904625e8fae3b6a70a784a9ae13da14e78ca082130a42902bc0e2290835a0c88f1602ba14e5dca22b7848066a64621b2bfa219884ca1e6f8871e1db877a857a14e5dc8bd227486471919e11882c2e200783a1318c9ee01f833602d869aa32a6e92f2e2067db49e302e89e22b6871e9ba8f2a318a14e88287622f2a15d318cfae28982a2189807e5a59002209884a3188c3a117a2ce861620b1d8a20a8578b8276a620b026a5515e9e17a7b683ae80283c65e962070d0a0cd87ed8f276a61f7a669da9878c0be04761cb))))) (q (q (q (ReplayFast.packedGroup 6 0x3058129060e1622888bbe30da172a6c8ae22dfa14237a89d2060488f015840601a888e3058a322c18bb704f931e4aea91e593828e34888a2231821a35594e52cbdbd26e09b464c29bb128cc962909488f015840651c931d0c0e0be99ea0b5060e9863449b0501ac05601a836e95ba7aa955406b015836e01a84a60c09cf66a49a9663c818110bce524cf41830db84a60ae8182101815a9a290ee4cc816699b93263978a922a9933a147a345060c4160db8c0e913931d01ac0560dd83026f5836e7b38062830832e01aa55205c809a024871e8509e2627b84967858f0e3c7897a3ee86421a6a15663c96d27ff9b4a85c412b258a15501ac30276880560dd9bd602d836e7b38062830832e05c96221c78a322ef8b2e7ff83d601a8a2a258a156788a43227b812a060406b7ff83d604c9ece0a9a62e85c9e229c08ae290c8f2a3cd862627b806a3ab888e20982aa10b845e655a25a81d4b2f2bf81421b2a17292f809a9c09e268508f2a12589ee3c49e152c4cbbe1054a330c09da20158a32101a7aa7ff8a8b0f5933128cc0564ee8c2e3038a891d2dd9a0f59ff50c0c0560db874a12983022f191ee6b443030db84a651d91ee0c0479b7a883c673343030db83762cb80b6129832e6b4830295d879a40c898a266a31e32f92951e6c36e91393311d2c0560db94c62f88bc61d298f296a96d2981474b015836e0dd94c62f1962a2c48b1e51d832e1e682ba2bf814298b97667b4a0c6788874a018817292fa1461da9e2a125a8163c78fba1908e9e1a3a17e20b89f61f78a32880a3b6893983637795051e6c0560db83765318bc658a8b122c78be251d832e99da5aa788a4329818a2a04a9d6e060e59a3989cbd04ac06658891d266aa4ee02d832e0398ece3b48ee23eb86421a3882e1e6812a007802a0249dbe4818fe2793927104ac1721da816a04a813e060964a2eda4b158ae5ba2bf9bd9531c05651d91d258894c6954813a02496295b4c7be18b562b00a92064a554c753181721da805651d83760db962a2bf8a2a66a84164a582424cca4be592813e4b391ce892821a95e54c701583760db832e53180b65b4a552026809263c96f796aa43276f869a60e9eaaa6b56d3015836e58a8afe984562b01594769ea94724cc54c76f3a5ba2bf9bda2b68b8263c9b4551dc36e1018c2e3038a8a2589da52cbdb620f19b252a2d6da2ac8a8a47481722cb99b1504c15e853530b272a5e92add9ce396a7250c0cada37b83ee0c0433b5b48171015cab651d80560ce93092add41251d833a0159cfe85e83c67b690862ad541351d833a01594124c2d4c673fa17a3c581664c092f62c694428e29309589c0b6a3554c70ce805686c54130cea17a0159cfe51d83c67b693062ad83728339e069be94112adcbbe73f9f6e85e9be20168ab685b89ca3c597725c34ab773f8c2e531a15e029a14e1e28ab5531c9fe0b854770ce9f6e8419be251d833a8fa54770dca20685b541309b9e3149bd7025bd51e35419295421d91a0dca3ed2e2c7de20b433b0ce8411134d1ee913433b0ce8622102433b2e28c2e305840a1348f160ce805642185f256b991654ea3126f292a64aa94720669af2206a1e258aa4ce1a8881660f50871028b8a30b84d20ce9c5a35296364eda3c12e2c40a188805610284d23c5985e1e28b8a17c92f64218c0e47850876458c3627f82e26bc94724aa4b8b0ce80561348f16617878a4bd9c5a2e28c0e3529086610918728499192e2cc3627f83720b8809e2c2c2428f044d31028056129a56e1348c1630b9ad2461a57638b8b0a37b933d2c2c3ee0fa9ad29b29c1d134c40a0ce84d219a92a68b29055134c05695b84a60ce84d27168e2e9a28c0e92b9625134c40a0ce9c5a17c866a4a9433b015833a8a794422c08f16129433b375840a01584d2328a9d6129a56e0ae9abe2c28c1630b9ad2461833a95d4b0b0158dd61348ca2a7584a647b8dd63278c362aba56a61792f619ac96250444d3134991610284d22c2947630b8dd6284991aa758f160158dd64ed866a58a926d2c2cdd628482e200aa9d632482b29a78d6e2e299162448b0a928466b37593b619a5477015840a1348f166178dd6284991aa7593b6645866b8c5986e51d838253144d31028056129a56e19a8c1630b9ad2461a57638b833b37ba9261348339461e56e92b98f24a9a44e03c466b1028056129a56e19a9e029a292a919ac056129918647b805619aa315461c05612991ee0158c36129815a95b9ab6a76a3165c99326461a44d6addab66d95c4b23988ee31d5443245a4e51cdc28e510466b30d985e19aa60a8e5a6020cd9ece1cd9c49980dbd61cd9b258fbca12352586f7c59fca0cf9b815c2e39254e56fb4ef8e4e4f156d325396d1599d6fa3978e525c251fb39491f9538d4e25994057015841161ad86e61a5cbf02d84fa0be8f2e128cf7615740579ea8056025a55272f9f6e8029daa0f58f16853924285ba17a05c8b061c780ae0578c366f8881e1285cbf0158096) (ReplayFast.packedGroup 6 0x6f581721c78182a6ca14278484a23ed4183858a63a85586a6060a5864f5412b05c871e0ce9ffe011a17204a832e0d8835a0d7a16299fa6766f58a1e9708d2289a8a6ea6c809a40da15695490267729da104ac41202bc05601180ae29083220d6840604a40af0ce80ae05c80461b484062a2877528cc35a10247771018c36207a05e9899bd504ac33a02b804604a8bbe05c871e30da9b2102832e0d7a26a6f5433b0118afe011833a9c38b5e02b877628c8172104962a94e871e0cb8bda99d8d22134a432a6ca53a2f6a4261a9818293693d50cec0460ce8aff0d68a890cec04602b877628c833a96e8af70d784110cec1721c7a67e104832e89aa9b2026a5520ce4a3310181722a28a3229080560c84a8b2c1a77e00ba5f528cc40630d881e817a62696d477710587763058046102835a28c491f8f7951e0ca477702b86d299f93b91b4c0ae99f804630d840a0cb835a0d78172a6ca5ba1c7a26908cd2420d8907e28d82b63038eaa9d99afa08c801a00e80da2bd88961dd8d0696085ee38a93d227d892e01386d298d86b613a99fa3b29a191dddc2e2eca22231e443f4cc93fe2de941d02bc0ae011433b981a4ea909a8529dd40af0d89afa015c01a247404710f80467dba17a015833a85b80ae8028a8a2f087752a2c40663c9daa4cc83f21ddd1ee86040af7db87762f0a18202b89e30ee9cfd1ddc9ca0cb83ae0ee9eda73f836a0258776954a57e76a433b01580467dba17a0cb836e7b683ae8028bca85e8afe05c833a86098f276a83f2278443f011a17a0158a8a73f843e0daa10110fc0462a29cfe7db843e85ba17a0158b2e2eda17a8338b1a09b9e3267ca04a3529e0660c4bb78339be20cb83ba8028166897a15e4eea1fa305a0ee4c74b2f011a1b22a2c04610fa17a0158a8a0da80821b2a2a52a2e16e2729f6e0cb837a025a55276a87762a28bc286080af02b81712a2ca2295f8a7280290362bf897a9c0a1811dddbe25dc86a6a6ca15d10fc04685e80560db9eda2f28b120119f6e01583766f880b610f9daa4ee813a0dd9be20dba17a0cb8c2e954a4be63c809a5bd443f01180567db832e85e93ba30b8c0e857a2c6860430303c92a9072d336393933d060e2968e3a2c101ac1422c14047015806a0609f626059f5e0728406011a44a0da9f3e348941635299f24a59b4e2318889011c056072840601a81827d798167d8832e0c08172907836a0258b066dc9f3e954804604f8d2210f44d31a8a972784443f7589f5e677933250596f251c9f56712877646c41cb0609f6201a9f5e2729816015832e072a44a71c836a0ee9b727cf9f16348843e758a6ca7d9a21a29b903a4108fae3dda8b22a29f5510fd6f27d5a42a117990e69c8ed5072e7aa01a81827d8a41e0258b069548bb5060c06a072818247ba67d060c1ca63c8182072843e7688dde4cc443f015806a06081ca0c0832e134836a10f91ee2728a223a7933268aa43e3488a6e40e90423eb8f76a2ca5fe2a2e42a191c45e158443f4cc91ee965430305086ca2c180820de41cb060806a0728a8a0c0a63a99fa3561ef882e2ec95ca1059e0217c970210f9cc62f683d27ff430301581ca129836a060806a6f286468308d220c046471919bc92a2c06a32f8a8a725a4f210b4a8b0608a8a072806a0159bca129836a06086472df83034a594160a9e50a22241cb01a81ca04e8b0618b864698e87be99f41cb060806a015832e0c0a1627ff9da228883d60678f2a3eb81721c781ca0da9bd6784a142a6ca63a4cc41cb05c871e5889ffe8588a22768819e3ca8fae3c483d602e81320a99ece2a2a63aa6ca142189815e01f96966f59efa3ab884a020845e072820676f4a8b7ff8a8a7684303060806a015832e05c96221c78ee20da8b2e02d8f0e2f68a222728302348a98629b903a4108fae3dd9e1225892961d2a50a0908562a6c876a22299f2117a07a988977e85243032729d865939fca0c0a9a6a6c86a682e4f0f01a818232f8172a47933298e8b1a1da842e9a793393b8c32e64fa4ea2f689ca99d80ba2888d22a618a6ea469e4e40d904225e8f7691b84ee13d9fae158845e1269df68014b2f6f48bda2cb4cbf10581830158cbe06098f21019da24c78ddf0fc91ee85c418332f98f232f91ee015806a0608cbe377836a1018bbe0cb8e9e4c7a59628889ca68a8d2229b903625ea70a13b84f675f8432375a53266c4e9f6f49b466ec9bda27280ba34883f2a614ddf2ef84d30cb97421e69c1e02ea5c234884d2a614cbf06080561018bbe01a832e1299bca0da8cbe7ff9bd673da0c202d8d22377a172305a1561a9a9c2a354ddf0f6931d32fc182015806a6f284a60da832e2df8be22238cbe30589627fd83ba73b4cbf2ef8a222728a6e4108f7640e8fae1298562117a42a8c4a8b21a89cfa77c9c9d223c88e7334be36c983ba6e04b7f34897b6223c3ba7f241839ea8bbe01a818219180969544183015840601a832e223a1627ff9da228880ba0f5819e3cd8fa2060812b)) (q (ReplayFast.packedGroup 6 0x2b0cc1a01147f704ea4d51eecab22ab811d1c6c0ca02b80461dd87191e6e3d69a44777282895a8bda522947891624f99ca3068c265b695391c6c0461c6982a3098ac25b5471b03280ae1c6836e352804628282b2328971600aa2ea2ca84151c6c0ae011a0f603282c2107a77a3c5a6da30986e6763980a485a4ba97580121a8a151032c0ae1c687760db8416011879a146a2f62568a0a0ac862217c819a11e9bc28d087f61c28afe1ee8766032a4121a44aff1f39b5a1a0a58d1fde0f62828b522d38d6e8ea8aee87288be6d686ea20c479b1c6947210b4777104871b0118c261c6804602b8c265b68a0a0ac82e2006801e1dd840a063879a17ca6c51e6c0461dd840a30980ae0118a0a0b8801a007818ea3186222b092fd1ddc04602b82b251ca35245881c91c6c4062b087191b6c04a09a442f99b9331032e34a8cf40af01186da03280ae10b813399ca29502bc77604c80ae1e6a04e032a8321b68046780a5228ea9bc2a27847a2318cfa340845a87f9c421fd8afe2f5987620ca8fe2cbce624a64aff4de82a620ca8fe50f83827c584f67f247f7258987620ca8fe4a68e6251e477702b8132032a2f625686da011976651c87f649ba51e1dd891624f90d11fdd766011a5228ea8cfa340896261d817a87f91ea39891e51e6c6da105413303286da0118132948842f947840e2ba8b4904cc6da0118416032813204e81721d5876ea2f85f2780a4aa49b4133011842e1db877a02b832e04c442f1b6804603280ae0cb8b5205e816e04cc96204c40cb1b680ae01180ca813851a10b879a1fd8b6e4518afe2c1ce5e50a4aff1038a322cc86d226891511fdc6da8dd804602b86da146842e1038a322cc913244b86d11e6c40e43b966628c8b321b491fa47946d346989228ba442f02b86da032a04e146842e0a988322ae987e352a1f24a5442f2f38bd661d88322ae838d032c0ae1b6804610b86d205c879a1db804610586d22a481721df875604e8afe1038b4a2ba8aba0dd86220329cb2883819a03c87f68ec4aff5b68a8b28c888d1b4c41a1b4442f1b6804651c91f6103842e1db89e110bc0ae1b694720cb804605c877a04c966651c91f60118a322cc842e29a8c9a352442f51c91f610ba49904ce2527d69ec67fda15a766a13a82e8a262b8a70202e8132189807e27b8f2a20990023ab845e1198c3a0688eee81b4a6b2f98bd68594a37002915e63b417b60489e2244893605e4a333208eb5278cb4e2bb9811223d1d287f817105bc6721de809a6b3816d1b6c0461b68c260a9471b6c18ffe47791611b6c71a1b6804630680ae05c879b0dea4caa119ae91c6c0ae011840659199b11b6c04630996da30680ae10194721b6871a1ddccee0de840e35597228d0471b51c804659196d51b6db063ff8b3e5db916119ae43a8ea440f2809e9902bc0ae104438f7b29cf20ea9ff9048debe7fb83aa73940af02b80463098ac24b740af92b97261c6840e0e38046188866a02b86da9c180be0489a76032a2bd1c6e4ae10380466ff899a8b8840e50397269bd86d32b091f5155d5023988e4e542451b8b08e523989425106c76e05c440f0118c1a92b438f10680463098c1a258a3b265b96190a9c96261d40af27ca9224fb86da1d18b89011c0460a989da02b97a50a9c0460e3804602b840e0a940d7035a795103e17a8028a8a278438f0d682a795680af01180ae0e382a62908db683a42a7011840e0d8a67e0d7832e02b89da155a7aa6b497429708a1e0a99ece8309bd60188d2229b903a3c49efa119a07614686210a9c04602b89da10385560d8838e9ea974299f879a34882a65e88e2e17c96010a9c04610383620e3835e4a582a68b04557011840e0d8a67e4ee838f02b91ee1038bbe011835e0d8832e02b89da0e39ece858a0c26f5a172018a5c22878d2229b903a3c49efa1179956119849681d907a789438f01180ae103838e0d8840627685565d0879a34893be8f79281155e7aa02b44a39aea5710e3c0ae011838e65140d728d9afa03680d5103c04602b840e0e3c0460e380ad103c40e0c8438f266838d103c02e0e442330fd932902bc0ae01184a60d6841208c804602b84a66aca1620d68f16103a70e3059bd685586a6128440f01180ae129835a0c782327ff9ab230da1723c5a3128589cf6102833aa0c9bd61a8840e76880ce2d6a47626185ea0b89cc600783e237b819620696e1103c3e60599322207932508cc04602b84a60d682322908322006a7669c38f166ac82e26f28be28c486a2128840e1c69c2d128cc16128423301180ae129835a08c8411128c6e6617878a4f2423302b804612982320ce8be26f2a67e0d684a20c7a832155832200682e20b68a122cd8d4a22383562ad455713b84a63c5a3121a889ca2618a1a0b7845e2238b7e155937629a44a302b804628c84a50cec35a64689869ce423302b84a66ac8045060c34e830412b341a9e502bc33a011812a02b841608ca162104835a0158a420caa676348832e13ba70e) (ReplayFast.packedGroup 1 0x2b09db617c95ae5c24ac32b0804602b871a032840628282b230982e29b696da006801e7638d4a9328afe0659dea1c58a4e8b44aff51ca3c5))) (ReplayFast.packedGroup 0 0xaff2b0836e02b4ac3104871b1c680ca02b82b2)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18156055973897),(2,55399466),(4,14311925762056),(5,141381939357543657493976585222),(17,34421700668),(19,66975412),(21,72327),(23,1996073755959576039556),(26,44911245),(43,2365477294646666265148),(50,2365659199087853503036),(53,4331669298864541863),(60,25954172462),(61,8703138018418239),(69,22588495497),(72,3429362083113761852),(73,24474904213),(74,9024756743229607),(76,33888002177),(86,104107),(87,3699591022661129),(91,17557485881997),(92,104589),(93,27425327757),(94,1211263664585790886869134),(96,4258020146002547237),(97,14247790450827),(100,105667),(102,54082703),(103,10351220562611727),(105,32140283086),(108,6414434241162886),(110,24066471562),(111,12599999410835),(114,34156380718),(115,108628),(120,3843905110712587398),(125,8597930257238168),(127,28501422229),(130,2310319824105939006),(131,1755833668441002243592),(135,29031207047),(137,49888915),(138,6838846670838916),(140,14171130854927),(142,2272955696431133692548),(144,40183944),(147,8177301155289736),(149,5921508762389636),(162,581415229148358062456012431),(163,21381065870),(164,25543128214),(165,25543128206),(166,25543126158),(167,16240656586808),(169,7331291516180609),(170,10492234943714826),(171,26130479638588),(178,10280715587439108),(182,24203315844),(183,30648914085),(184,30645766788),(185,15692244011652),(186,30648912516),(190,10347922430381574),(191,10351222040580135),(192,50691630),(193,10351222039006726),(194,10351222040579590),(195,16930540704391),(197,1144975072032787807147140),(198,24471752326),(199,24471752357),(200,30914203270),(201,16036109831814),(202,30917873286),(206,43862665),(217,603209015156716320533589129),(220,61164169),(227,4185966820512026684),(228,87690),(229,20217631100425),(230,16792832002101),(231,4294123298166959667),(232,62215818),(254,34007775796),(259,34425133797),(262,62235277),(266,55390856),(267,33348977198),(268,32931145381),(269,26130613856315),(270,17280863160509),(271,17487013404783),(272,2310320030256750106),(273,2310247085608601717892),(274,24474904210),(275,32528492723),(276,16654588274322),(277,21380012681),(278,32528492178),(284,913061487585526042353193),(285,8597930253562004),(286,41494159),(288,9023990740877365),(296,9024754712925863),(297,16243074091148),(298,14592729757333),(299,2217904083270107237518),(300,8326480686645),(306,64317077),(308,2165675696575500297),(319,62215847),(320,9024343474786969),(321,3429362633117036599),(322,8601642183247925),(323,16792828323893),(324,4405823643351099),(326,34156437633),(327,17626205091995),(328,17626477186711),(329,8744166256181),(330,25549431974),(331,195449),(341,17488096080001),(342,54625950),(345,4258096022131628091),(349,11052161512006698),(350,32935873173),(351,21594709194290),(357,2310248489260447285),(359,4512204744848943),(369,17487022119654),(376,16791486146613),(382,317530389738324678150874547358),(386,58554549),(394,13940306100655626),(395,54075021),(400,11406618723912196),(401,21464801636904),(402,11406619798702596),(405,34017225417),(406,4548476777151961780),(408,8777843493670038),(409,14595962014357),(410,2365785831294278927522),(411,15696547383940),(412,31865277069),(415,1140058600723395237196420),(418,15833181032070),(420,8354875116201114),(423,8600133716494996),(427,794233480274074833625584196),(428,8810758510844570),(429,2291836020415978098838),(434,44898948),(435,3429186850468213398),(436,317525544627388295879539903650),(438,21918987914),(441,15970888681608),(444,17694790636772),(446,8744180424269),(449,13834752984389130),(452,3970641080187164811),(453,16592989691590),(454,2365533098298287129148),(461,13214848986254),(463,3981341954436655),(464,10034978506442764),(466,1921854081697749949991),(467,4511953607518947994),(476,30651271829),(477,4620675176465779877),(482,16245767637132),(485,29175148198),(486,4620604807586073229),(487,8989154671952536),(489,33341648985),(490,4600722195060965014),(491,4512342189841934),(492,17557083487415),(494,8777501352725636),(496,8811378326189199),(498,32130284687),(499,16383207118022),(500,14321487285390),(501,14321479143561),(502,16383207115918),(503,16383071587470),(505,1121159964927322832015932),(507,605618033049812826086938),(508,4512205824629321),(509,16314605050500),(512,16520376848465),(515,1034821963283160926724),(521,1025597568283200200196),(527,34558303981),(532,23380214458948),(533,23376455567380),(534,23380214458900),(535,2365785831289837939362),(536,8918789690587298),(537,605618033333973108699196),(538,17418832654996),(539,33476143769),(540,16797136160916),(541,6886012574027259447),(542,25952075406),(543,6777925769837701673),(545,17350251357876),(546,17625670865049),(547,8918308121838733),(549,53549703),(568,24201998485),(575,1211263736783643927217314),(576,2310249455769659924),(577,28397539988506),(578,8812902263349),(583,9024341586817670),(584,4494115958587740834),(602,12674635349135400),(604,8600958062096953),(605,13690644608068105),(606,199463),(607,24474904229),(608,160551),(618,33886691565),(623,33461973640),(627,8319551822711436),(630,44912293),(632,4331845840005339278),(634,4403690527253647421),(651,4512343807784503),(652,9024618766393532),(653,7436844632447036),(666,4295602556186698300),(670,213845),(671,17557481424577),(672,17625669553880),(673,1206522887104516811211929),(674,1211263826785749032335501),(675,20140179331593),(677,4367733621030212258),(679,1210709359815559384955957),(682,30648912525),(685,8954181148803624),(687,1894048284760873481),(688,2365477294646935224892),(690,17556937981593),(691,4618382336326925325),(692,64317093),(701,63000201),(702,4295743293675065916),(703,2365478879180898239036),(704,128683),(705,17488603839601),(706,17488608825473),(708,98417),(715,33325908593),(717,9024617688955061),(718,26267915415087),(721,2365785796659931099340),(724,33885903564),(726,30914203279),(728,8601235780072044),(729,4403831274281687125),(730,17694255864531),(733,2365008920970725980213),(736,2021525393510518287),(737,24203315853),(739,583790496118499569739580566),(741,16592452820682),(743,4602202692574348450),(744,1206541388209891731663522),(745,8917891906082891),(748,34154340046),(750,6697630563909266),(762,6633810856246825037),(763,4620671390835097241),(764,17488621139515),(765,4511379719498320),(766,8811287990345),(767,34154076905),(768,17419647444658),(769,16455819415183),(775,83561302351645188558490950268952204),(783,8742249091649701),(785,17488635882218),(786,32931145907),(787,9024334879352473),(789,8918855859934362),(792,1025256141130255059465),(794,3970672821586424437),(796,4548368737628367413),(797,28506688165),(799,4439649310555860135),(801,17625670870741),(803,17626206939836),(805,17212540022453),(809,4602449397242234018),(812,34291942078),(813,8989434384319157),(817,13378874293656123),(818,17350658468020),(821,16383207119558),(831,14664815966901),(834,8140671262207122),(835,8743634892335),(841,8330924843593),(842,12599598592648),(843,6777926045398510136),(844,1182883750150548782136),(845,55404723),(850,34425137384),(854,32936921749),(868,47278238288),(870,4477021460685374),(877,17626474305191),(885,17626207213756),(889,30917873289),(893,2310320030674353212),(895,2310319548154290238),(896,4620001234599870572),(898,1173363743756462919545396),(899,8915967357323404),(900,16315023723140),(901,2364666751991700027433),(902,2364612604068494342203),(903,22279759104525),(905,17626477227246),(906,17626477227198),(908,9024754715021479),(909,17557085609150),(912,4477020376692279),(914,30645766805),(917,13378667598345781),(937,7009925527627107332),(938,63037151),(940,34155127023),(941,9024618095304892),(942,8600680110843048),(943,17349583166180),(944,203625),(945,16862759955090),(950,207625),(953,1025255083605281739782),(954,8878985924376629),(955,32527967890),(956,204565),(957,32527967893),(959,213789),(961,219933),(962,4263158245241868),(964,201509),(965,51728549),(969,10384342939601924),(974,199467),(975,45664479812),(976,13414058934171183),(977,217901),(978,4512343793626674),(979,17414663260825),(980,174895),(981,221999),(982,45664479764),(983,62215821),(984,4618382748631463471),(985,9019453372170293),(986,215863),(989,204601),(992,211771),(993,11091820987079742),(995,17625656159897),(997,174907),(999,204607),(1001,121515),(1003,201541),(1004,203589),(1007,208709),(1008,215881),(1009,28672417895450),(1010,24469110335),(1011,217933),(1012,17137101782681),(1013,3212407602299559465),(1014,4511953607518925965),(1015,13449243306260015),(1016,1803448045188420102),(1018,2310319750949661231),(1019,4406446549923860),(1020,219989),(1021,23380214458933),(1022,2310120247046198598282),(1025,32125832838),(1026,208745),(1030,15970888659592),(1031,220001),(1032,17555867407561),(1034,204673),(1035,215929),(1039,17144231334569),(1042,22992723590),(1043,9024343203475110),(1045,17488614064680),(1046,17143546867353),(1047,17418833472196),(1048,63034021),(1049,4620286976086569552),(1050,13484425798539344),(1051,217969),(1052,9021243294521915),(1053,595841864647958121848575108),(1055,61165199),(1056,6627054319071270),(1057,34425096841),(1058,8986473002528409),(1059,3501596492101913732),(1060,2292093695784418351),(1061,3897948924718953110),(1062,4602449116047688857),(1063,2364251468223021345331),(1065,8606190431797),(1066,20081805642249),(1071,17143548969655),(1072,33480354509),(1075,25411275413),(1077,4439367835569164935),(1078,49895071),(1095,9059872261660855),(1096,4582847360693999669),(1097,13484427409922619),(1098,8777906835777173),(1108,4367733418487251569),(1109,2003297547205745161),(1110,32274501324),(1112,17557486951074),(1113,4277026867214125733),(1116,14588565850165),(1119,34020367043),(1120,17557084270239),(1121,64309897),(1123,8986886527348377),(1125,12673878489058825),(1129,2365677428312044556962),(1130,17556949271230),(1131,17140997254809),(1133,2356453948724779509922),(1134,17556937469593),(1137,1182883855703665060412),(1139,17549412349081),(1140,83597),(1141,8777846038549145),(1144,17488632950913),(1147,122539),(1148,17556950080692),(1149,17488096068142),(1151,4401786243832358924),(1152,4476814217215031),(1153,3500750622851933322),(1155,16520376803409),(1158,8316591373621310),(1160,8738255423467571),(1163,8315766739900466),(1164,47270537),(1166,4402985264509692548),(1168,61164173),(1169,29715954356),(1171,8811238468959898),(1172,3212337508568026660),(1173,14872049166469),(1174,6696727920795175),(1175,4403726888331469986),(1177,2310264362924567259315),(1188,17419508744885),(1202,26130613859441),(1227,17136699139222),(1236,8743644357193),(1253,17556946911897),(1261,8636758507211417),(1274,17626462252697),(1275,31327623305),(1276,33339535373),(1277,8881057728362565),(1281,61171877),(1282,7191366691199497),(1284,619897339776818115637693961),(1291,17488083485242),(1296,17280317884556),(1303,4512343405131311),(1304,2328621563735804318860),(1305,8989151983593518),(1311,27428154381),(1314,4617960541018718258),(1315,13284240077358),(1316,4602590409605350562),(1317,2364575727395788843571),(1318,14596225182351),(1319,17418424774303),(1320,17555863715481),(1321,8774265772523161),(1324,2310320029590386231),(1325,28501420683),(1326,4367909822055121521),(1336,8954180075061800),(1341,2365442813545666369577),(1342,17626476936372),(1343,1912738515754624294532),(1348,28501420679),(1350,2310249035521357362),(1353,2310249035252639756),(1354,6697971986495541),(1355,4477021452531247),(1359,14181757689481),(1362,34273579167),(1369,8883532698041461),(1379,8456780446752819),(1383,16796194531993),(1387,34288797342),(1392,2364575797764533022259),(1393,3897737271282053780),(1394,17626476957897),(1395,17549418646681),(1398,17625670315673),(1403,4406376754608187),(1404,17350649800821),(1405,24203315865),(1406,32930613901),(1407,54085263),(1415,13766482530950),(1416,75405),(1417,9293627412716041),(1419,2179928144054429436436),(1420,3897946999632505999),(1421,32930615461),(1424,2365749661759223448729),(1425,34020383373),(1426,3807664452081842223),(1427,3392699689545527343),(1430,12531137281588),(1431,47273637),(1432,25414158997),(1435,8597241712372266),(1436,17418832677012),(1437,28501427861),(1438,17625653529225),(1439,2338043234479824012450),(1440,1025039121929406258692),(1441,28367202948),(1442,2310319541435784730),(1443,4456393353426447503),(1444,17626200897707),(1445,22276404709925),(1446,12515413874215),(1447,44908182),(1448,8918235100058308),(1449,8954177672808090),(1450,4512342854366767),(1452,8386823752571957),(1453,16270022729),(1456,2310108442731260436),(1458,4512343257019951),(1460,32132898445),(1462,62496963),(1466,3960796998179221465173),(1467,612899310999034576588597922),(1470,34156413057),(1473,34154317454),(1475,1034912703361620644356),(1477,9024610562558596),(1478,4620002472355758140),(1479,17343125158452),(1482,17556937457305),(1483,2355442992444243473972),(1484,7225763713033),(1485,31859231381),(1487,8881056112505461),(1488,8319480007563368),(1489,14535414348801071),(1490,8882975681083513),(1491,8742234299363386),(1492,7588573702365670953),(1493,8954181146182264),(1494,17419498516127),(1495,17557488263887),(1496,8458008256619017),(1497,62490254),(1498,27698740883),(1500,2364720687567690043964),(1501,17144227410085),(1502,2310315555570867738),(1504,7613590855297156),(1505,8953905200300596),(1506,17555861094041),(1507,917894804927156614145158),(1509,26267917514287),(1510,21594305752623),(1511,17419498516121),(1517,4618310317374732300),(1518,8953347644386928),(1520,2032968233056112549508),(1521,4492424281690288686),(1522,8883532701166138),(1524,9023511037245482),(1526,17626462252724),(1527,16520375738938),(1528,17349582638820),(1530,17626207196860),(1536,26267918594670),(1537,14595422990932),(1539,33885641449),(1540,8460632641868942),(1543,28361698446),(1544,4403829690248259692),(1546,17488632971393),(1547,2356327778596313185423),(1549,2365785690349556040866),(1553,4186249528665739836),(1554,8918236174582453),(1556,8989434393762466),(1557,34273578143),(1558,1211282343754041521109030),(1560,8883537142995668),(1562,17488635093121),(1564,17557489019545),(1565,7331291516180560),(1567,17625670849193),(1570,1182883855357919393812),(1580,7859602274427465),(1581,34157461633),(1582,1196985397120419733516932),(1586,17549418652825),(1588,16247776430220),(1590,4439367835573112470),(1591,6131522617335656533),(1594,15969947824776),(1596,87695),(1597,8318861794376741),(1598,1792258112351079304324),(1601,17626462240398),(1605,44912805),(1606,59853449),(1609,17419511915196),(1610,595813447149213152348541572),(1611,17556950844057),(1612,2272956331815449743510),(1613,10256404224585),(1614,1192327720621387318373519),(1615,4259573764684042300),(1616,17556947698329),(1618,2356526289790286267554),(1619,51170553936),(1621,8601229862164533),(1622,33460399125),(1623,9024618764531893),(1629,4402950633113561660),(1635,4580803641041026094),(1636,17419509793461),(1644,33887977601),(1646,17556937978518),(1647,2328765677407749621908),(1649,29167006862),(1650,2328621563323759043738),(1659,4294759441364491396),(1660,64309909),(1661,2254834446429674904232),(1662,17625662189237),(1664,34291970773),(1665,2356290586102069290642),(1666,2300518254813610327704),(1667,14320815146638),(1668,2347284903490343759529),(1669,8777842277298838),(1671,26198914135602),(1673,17625662188185),(1675,28398205038133),(1676,9058697573914277),(1677,28642194053),(1678,8953347659858032),(1679,2338025502451256627332),(1685,4511926113561108),(1688,4566244398649936060),(1690,4404043896648199347),(1693,13766483055238),(1694,6627193233942674),(1697,6977933679333511),(1699,64828052),(1702,55390868),(1704,58551359),(1708,61165221),(1710,2365081049073094523942),(1714,28360124552),(1717,15902170780814),(1720,4294053208595132463),(1721,4602589856089602210),(1722,27686410889),(1724,41492101),(1726,31316856454),(1728,15146913442949),(1731,61165193),(1740,21594306541103),(1747,17131724417160),(1748,62215823),(1753,119979),(1757,4511425704497862283),(1762,17209454042763),(1763,17487022118055),(1766,14045646463560),(1769,4620286976084731984),(1771,595950534525805778083589269),(1775,8177645568496324),(1776,51199119),(1785,17143959761079),(1787,14539958841013807),(1788,31871062732),(1789,33885903591),(1790,31853726349),(1792,8811378329070221),(1793,31585291913),(1794,34426678943),(1803,34154340069),(1804,28367202957),(1808,6626916879636530),(1814,34157490305),(1841,8316593791113278),(1842,4584391757901098549),(1877,34548848840),(1881,28635905689),(1885,8175713487212604),(1886,9018486460541481),(1888,16246161098813),(1890,18147320795652),(1891,17419511101621),(1892,600516582396629781905176623),(1895,2199348511588986419247),(1899,61177993),(1902,8737284881150504),(1904,7330603511881781),(1907,2309813579994122501775),(1911,4258020139957767717),(1915,3392979916565015077),(1919,2310141560949086746),(1920,34291942047),(1921,4620286973400348729),(1922,13449173917819502),(1924,22279223282185),(1926,4566420320913822361),(1927,6909078241572869),(1928,31327619725),(1931,17350658451109),(1933,13837218165288),(1939,1737062242570145390116),(1940,17416687291012),(1951,4511930544058421),(1954,8918790362464949),(1955,9018623884291635),(1956,8315765919869461),(1957,32265834577),(1965,5318266220830557223),(1973,3681986697720269366),(1982,10281059184822788),(1987,8601642183781028),(1990,25280464532),(1996,26130614385265),(2000,17209722251917),(2001,6777925769848187433),(2004,1736953515702154978852),(2012,7753020652974709),(2014,4511930544057909),(2015,1182883855705268317743),(2022,4619861047132606519),(2029,8670021022487190),(2030,4512201395435061),(2031,8460632373433486),(2032,6767923599013429),(2041,6803734499719224),(2064,3429186848987620486),(2067,4294053211568921660),(2068,14321488055943),(2069,17139786148505),(2071,13766487775881),(2072,53575693),(2073,14592735259277),(2076,2180108781720246972981),(2079,25953658932),(2084,8316453102055437),(2085,4476814898795070),(2086,47278235721),(2087,8316453123029048),(2088,6626366312183864),(2091,4618310318302451237),(2098,17074694995049),(2100,8527906587098770),(2102,1211115458365077825026088),(2103,47278235209),(2106,17487022116011),(2108,5299931857844981254),(2109,62212745),(2111,16524543891627),(2117,529875341137308366412297),(2118,6489096433257451560),(2159,28642218644),(2160,4618309490581721609),(2161,4620002468326045733),(2162,4620604871867201701),(2165,25543126155),(2167,32528492165),(2169,31588436629),(2170,8811378329066123),(2171,4259573757019726396),(2173,1211263862705618693455925),(2175,4566173758384342178),(2178,16317162541221),(2180,317486650717222439884412975144),(2181,27022147225),(2183,16383207117454),(2184,27836912270),(2185,31182898824),(2186,1894190812848198150),(2187,34022468292),(2188,27017948296),(2189,13833189533832),(2190,8425243860378778),(2191,17625670871253),(2192,3500504126356786308),(2193,8775229330510472),(2197,34548842664),(2198,32930621074),(2200,17626476948149),(2201,13378874565257276),(2203,4566420599288202402),(2204,2310120247737570400922),(2205,29039080084),(2206,26887393924),(2207,17626477220583),(2208,29032788628),(2209,26268053304887),(2210,8954169058982009),(2211,215893),(2212,33461973652),(2214,213885),(2216,211839),(2218,17625670869705),(2219,33468265108),(2220,29712019103),(2221,25952075418),(2222,31328406153),(2223,33460399252),(2226,17556937472159),(2227,2301059004598753235588),(2229,32140284620),(2230,4620604464257415868),(2231,16797136956100),(2232,17349582640361),(2233,32805067465),(2235,17139791915673),(2236,2356363878522562372770),(2238,8812890460731),(2239,14321488071822),(2240,8777913827689634),(2241,4620283948412502069),(2242,9024618089248923),(2243,34022468244),(2245,17488077193768),(2246,31320002725),(2248,8918789690590370),(2249,17625670332599),(2250,9024618095294652),(2251,16524007018663),(2252,47278252617),(2253,34013014681),(2254,11056284949048885),(2257,612804715951486085588665498),(2259,213819),(2261,32132906127),(2262,4512205824620052),(2263,28635902614),(2264,28636426900),(2265,34291942071),(2266,17555863731388),(2267,13378874294433333),(2268,13378874295744053),(2269,17488632939120),(2270,8811239547181722),(2271,2310108442726264852),(2272,16797136153241),(2273,16593392079502),(2274,9024618898758332),(2276,8989158440010914),(2278,34291970750),(2279,9024618900873933),(2280,34425137303),(2281,45665790517),(2282,17626478013678),(2283,37033097),(2286,17626476964056),(2287,33862779519),(2288,34157441153),(2289,34157429294),(2290,17488635036206),(2291,6777925769438981673),(2292,6836922121784452),(2293,17626208522421),(2294,21594976841269),(2296,8777844836624021),(2297,8455124053687863),(2298,4618312109858519081),(2300,4566174034208326818),(2301,17418838702235),(2302,8918925657080994),(2303,28636441241),(2304,2256100638004901944),(2305,4477021453314601),(2306,6777925769841634857),(2307,2365659413220155226169),(2308,21247108239),(2309,6489413298764664871),(2310,2364575797764532493865),(2312,4295746327954907708),(2314,51734693),(2315,8670227180917398),(2317,4258729338942300220),(2320,4638616728295019148),(2321,26130613836347),(2324,4169151857939541654),(2325,4602449116050057890),(2326,17144231355081),(2327,3970500136121995909),(2328,33468265096),(2329,25543128217),(2330,47277739),(2332,17626477200055),(2333,11567329787023),(2334,2310246355461496346),(2335,13449243309435966),(2336,4477021452532795),(2337,6836922120737924),(2338,55868174416),(2339,8807521751572),(2340,17350254516970),(2341,1996074603826924301460),(2343,26267917515835),(2345,13764335571590),(2349,12390349482628),(2351,39131786),(2352,17418430028489),(2353,16245767606917),(2354,34425131207),(2356,9024341595752584),(2358,4620462897966174856),(2359,620148162032834709914984068),(2360,2198555242810909416968),(2365,8989227832680129),(2366,4618312379886761519),(2367,16524814698700),(2368,29032788616),(2369,32122162831),(2370,64828040),(2371,28507736741),(2372,16383072373902),(2373,4511926112784949),(2374,13449243309407287),(2375,17626477228782),(2376,34291970798),(2377,17556950077656),(2378,32125832847),(2379,2032968233056112547972),(2380,17625670345385),(2381,9024343485272729),(2383,9024756740372668),(2384,27022144148),(2385,29039080072),(2386,16383207118025),(2387,24206458789453),(2388,37558916),(2390,4620002472362049596),(2391,7472854977292937),(2392,195387),(2393,1182847506186934969370),(2394,16864779538629),(2398,27824827531),(2400,2365785021154450566818),(2401,17625659043497),(2402,17556950855873),(2404,2365785690005681306786),(2406,4258096021056289852),(2407,13378874286306869),(2408,8175715633625129),(2409,17144230548161),(2410,4258729339753898044),(2411,2328765853329610073236),(2412,17209723291294),(2414,4258024414548883464),(2415,61429389),(2417,17419511104181),(2418,13449243307570735),(2419,4512343801244213),(2420,16524807344271),(2422,17626204326588),(2423,3500820990655270020),(2424,27692703373),(2425,17418428455620),(2427,27025822361),(2428,29175135898),(2430,8953344425262201),(2433,4294053211561056828),(2435,34139075191),(2437,52769415),(2438,2143431818481076572220),(2439,14252095626833),(2442,17475970035247),(2444,17350658479796),(2445,29175148210),(2447,8988951879997118),(2448,2291818253066404204724),(2449,3429010225277723695),(2450,67478208),(2451,3429010225277725231),(2452,4618382748630674991),(2453,32677944012),(2454,8601642183780004),(2455,9024756340327071),(2456,17626468549279),(2457,8813154168373),(2458,185097),(2462,3842321375841801),(2464,9327575639805446),(2465,2310319545199393851),(2467,13378874294433851),(2468,31856872077),(2469,9024748669456009),(2470,4620463863251415177),(2472,14321487256711),(2473,4006810749037784198),(2474,2365677497993184497289),(2475,4403268670215775896),(2476,9024748270479539),(2477,8883537143519924),(2479,3735817413582200452),(2480,24206465347661),(2482,62740111),(2483,19526681900052),(2484,13769692717637),(2485,14592727393421),(2486,31856873637),(2487,7825802244214951),(2488,8668436840656009),(2489,32274487459),(2490,4602518733436027505),(2491,21243959942),(2492,31856872085),(2494,32927468181),(2495,4620602260527876796),(2496,20218434833935),(2498,10351222039006729),(2499,62738057),(2501,10351839440555529),(2502,21243959945),(2503,13215379258935),(2504,32926669449),(2508,9024679955229854),(2509,24471752329),(2510,30914203273),(2511,1173364702432691474763926),(2512,17074703667395),(2513,17074703667363),(2516,24471752335),(2517,1182847506186799704602),(2520,21381067406),(2523,58536596),(2524,6849983639571442236),(2527,30645766797),(2528,30645766793),(2530,27836759149572),(2535,8318859116353572),(2536,16247771699237),(2537,31316855437),(2538,87693),(2539,8742248823246024),(2542,17062865195577),(2543,8354461990884038),(2544,11694763786934796),(2545,2365785726222466402504),(2547,13835337804948),(2548,22455852682),(2549,29043274376),(2550,24337789573),(2553,3970676264559809164),(2555,17349582637219),(2556,3627733156054515353),(2557,14588969297037),(2558,16317309628629),(2559,19535271834644),(2562,24203315861),(2564,14592735267477),(2566,30783137413),(2567,8742243840378504),(2569,17557486934716),(2570,19526680065044),(2572,17626474054327),(2573,31998188233),(2575,529875341137587553456132),(2576,2291727934577092434574),(2577,8390194910039181),(2579,8495681052187276),(2580,16383207119502),(2581,13218473113684),(2583,27699225161),(2584,4620001234599870500),(2585,4331774299940685964),(2588,13766487779977),(2590,28367743155),(2591,13378874565253180),(2592,9024343482675401),(2594,32273432743),(2595,17419503764151),(2598,51035562555),(2599,42810511),(2600,17419512439497),(2602,17556950045337),(2605,13288259746872),(2606,17625670871193),(2609,17618139442847),(2614,9293627406424585),(2615,17557486923423),(2616,4618312934492239925),(2617,1197058823209025473116213),(2618,31317111444),(2622,33467740819),(2623,27022144150),(2624,4385324914931492506),(2628,2365477294646656792623),(2631,2143215012239865051183),(2634,49901219),(2635,1178142607094646495851158),(2636,17487003451944),(2637,17487022105231),(2639,3483512069511215146),(2641,17140733536921),(2643,17556942717621),(2644,21594993358383),(2647,34288004767),(2648,17625670307471),(2651,32932973188),(2654,53555213),(2656,32265789453),(2658,264042619744616104774077444),(2661,20217633197577),(2662,37558921),(2663,17694793507520),(2664,16797136160921),(2667,9293627407995398),(2668,54889101),(2670,32140282060),(2671,33887215341),(2675,9024618758498456),(2677,9024610562560165),(2685,4620675177538224799),(2688,34291942077),(2690,32932974757),(2692,13288267918478),(2693,17625670346393),(2695,4258201643951094834),(2699,17138171851414)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32975,get4 s32975 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32975 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d398762bb87ce200452302b80c201180ce94a832a2928a46456a3aa10b8519128e846978442f253907e0338d56352889236b9b8a9f481963359dce18843ff02b80c2011835a102833b0d68b5a292899a28282e2007a506033833a2d28b563098cd6065433b0d6831e104949e91d416f2688329046d8462c240db2b99b8d030c0ae036835e10280da02b835e701804683d816e9a581b28f28ab66d980c20d79afa9c3811906ce73a29180c26be891e9a6416f02b80da03080460d7a70e7019afa5d9812a05b8b3e2f2817213fa3160ce81c905bc0ae2bd80d9046ca3a767834e6b840db02b80460ff816e03681b2046840a0118e32306a83217c831e96892a5046d0568f18c1a046a4e2767833a0d49bfa28e411b046a5a10ffc41206cc0da06c83fe10199b10ffc1b2036813106cc16e5d980ae0d882b6011840e06c84060ffa51e949893e67185f90ffc1b2036840662d41b302b8046103816e5d980da0ad81b25f8879906cc0da2b0416f036804630281320118ae630286d2036c0460368b3e05c804603680ae0ad916206c8c0a306816e8c581ca96889da0ce41b3036816e02b82b6011916210196f9036c41205b80ae0ad80460cb80da0d8841606c97662ed83fe8d9a3aa2918cfa0caa1fe22543ff3d791f69389d9e6b88d22264891205c41b31058ae62908bae2eaa36610681728149005036c16e06c80ae0d68362036816e02b842e146a3668ea84a26b89d9e942a7b9036c16e02b82ee0118b5e2b98a423aa8baa8d98cb235b85226d990061728e228288a360e387ca0368d22232842e4a6939e23388ea88c82420e081ce4f681c20ff86a23d4885505bc672011816e02b82b62188b2a2cf8c1a3028c2627081ce5d9a5a29328be24bd92f21f687e64be4673011816e2cf817201180ae05b84062ac82b62188b2a2cf8c0a0d6992630997662f8a56a3e9987661193a905bc416104874a34480ae011832e1038ba2352a4ca3208c9e19c816e891871a1dda5221f68b7a1c78a6a84e9bce2a2a15129aca6a61193d51ddc2b62b98a420698b9e2ea474b10480ae01183620d6816e93684fe0e398761f28be65d8416f05b95ca93497061d7874a05e416f93282b620c882e2cc87461f78a422ea816e8e685ee1dd4be3103a3028aa4bcb0ad840e05ba3029aa466b66c866a5be4bb71db81792e8c36202b4b0796894e12a2c9921344a3b28e9ed10cedd9e6b883560d3a4e20cea04e28edd5a0f99e59270dab28f5a9d504ac12a8ea49131c7877a1348911264ca6a2f3a159244e14676583e67fc47cb2c19b251e6c40e60d477700e90051d2c2b62b98a4270b8eb227046d728c892205be26e35240af02b816e30280451aec3d6057455ba6e8a0a0de416f05b84150a2c91237087d2226a3b906cd3ba39893bd05bc41205b804602b8ae62d2a9be26a899226591a604c416f10480461dd8fa67808d6e256879a06c816e0a2837a9c68172253842e5928fda87a8b7d0a2c16e06c80461dd80ae7808a2a8b581a69eba2229bba6162cb929505bc0461dd81b205b879a0cb8cb23e980ae388a3663618dea344987e28c840e88ba4fe32d876e113828a0de994228ea55e787855a5939e4ea479dee7be8f1a40a874a399455b2589dc2519428b1dd9e0201181b202b840e93f876e1568a8906cc79a01187763e99e0202b81b28d582a506cc0461e68fa60a9877632c879a01180ae3e98a361f2828a0dea0a2388a3667808d6e2568ba225387462508bb61b5811204086ba06c88c92edca360a2842e832a91d2e8c046a6e88322808112903428b28aa2d6069a7ae1c2881288886760a28e0d1f2c79a1dd8cb20118fa682880ae388a3667808d6e61f8a32103a4fe2538cb6376844e3279c421f28376650a55e49d9dee7d447cb2538a368288d6e256837a28a8d3e069a37a2e89af21f29bc2a27814a41d4ba328a81a61139c422e89e4e119918a52e93552e8d0ee43a99491e6c0461dd8fa67808d6e02b82b2282a0f60dba4fe2538dda67c82422e8a6921db879a324855a2e7819a10b964e9eea91d2e8c77635b80ae0118a0a93f894e37699f20dba0f60ac8fa67808ae629f8bb62f29af20668ba20ba4bcb090842e7649d752edc0ae0118a0a93f894e1dd8cb229fa0f635b8dda67c82420db82b23e98e22780987e28c994a20b819a4a59272a47874b2f9874a7d64b7f588826906dc1b61124ac32b0a3752a2ca2a2a2980d28ec79a0de808293747772df877601180ae2b98baa28e8bfe22292962e2ce524a84b7f1dd85192c2e1526f386a284e4b076e083aa6d84aff71c9cf26c9815e73a47770118c0a02b471b18c863668346d31038b4902bc0463e980ad046ca0a88240cb222987e04640af02b804683d80ca01180ae1dd80ae1c686d20328d4a67c8b091c6c6d21c6804602b8a0a0db82e202782424784ac33948b051b4c71a032804602b8a0a0ac8ac22bfa3d6352a4ca0ba8c8200a80a61b4a4d22cc8aee20c87ce2dec802854a15a2f3843d) (ReplayFast.packedGroup 6 0x9783860f3858a19a94a239692b24aa979a173a47a3e092c242884369dc8c5a179d59e07343870f383864ad85f2473821a0a6891a7dc85fa44191024d9939a58c8ce223c838b349938d0e1c3ce1628d6639688de0e1838a07388363198fee9dc81c242890b642b82423e085524078ff240b86f625988521c885e65e6a40a0c090ea4aa90ee4b7822603e978d179d2b24dc91ce086845624696e90e2c58a2378e5a8d7821a4b3a89a14490b64b0901e33fa3324af43872378e5a359825e37a858a13b98ca088842212ea35e09281ce23c8836319a77295990a242d8f82154901e3fc858625988520e283860e087221798f9a1c187fa83793d5167c5ce16746731878bed19ace7e4fa45fb1879c090f3d29a0f3871e05c866a4a78e7e05988de396992249f825e359a4468be9dfe428928617e928d19ad29e0f3858a4a595ee49f43cf0f38e7e4a7929a49f8e5a49a85f270290da49ca65249e45fb15486f640843cf4a5928a16281324a7929a49f8b1aa268d6642d90b24078f468cc928633f81ce49c8fee0e0826e0f345833389f79156d35e4e884b24e04553359825e241452f3e19b31148cc6634b852e9a344ff38f8df5134cb1a2c895e1128cd6a160433b33d833911ec1124f8433b89d82220f7419b06683390f9c3e6574443f8a6a77110bd4de33f94d90ffcd6a51743e79c7957d0f7c4ba14c43d723591c5066c19a0eb83aa750433b80f9cb60f19e71066defe0ee9c5d030c416011c0ae6f88046030819a3028c261018c1a860a15e85b86a60f583de6d4833a8029eda0ea83fe73f43df8609daa1e882890f5c0ae011819a306a16e8709be10a2d2f28e192f9066c41202b80460669b5280280c20d69eda0d8a16e0cb828a860842e82b428b06680ae030a0ce0d8a16e6f880462b98c0694a80da857a3661a9a9be2d28d4a7818a061b993d9066c0ae76a80c20d69eda0d8a16e011828a860819a13fa0090a9cbd210f419b02b83e6066847a4cc428b02b9daa030836285b835a7b69be20118ae629080da2eb8db6802819a857828a1a982a681483de0ca85ee84d419b02b8046106a0ad030c0ae6f880467db80c23028c261018c1a860a15e85b83461289daa6d4a00aa4483d60669cfd128c3f24b740c303084110f5c0ae0ea9eda0598f16504419b02b80466fea55205c9eda026871e318a14d05ec98215340c302b9f6e6f880460cb80c26d4817a85b819a860a91210b9cfe4cc83d611ecbd2857442f02b80460ffe21205c43d702b9be20118abe05997721d79325066c0ae6f880c205ea16e011832e066a15e0a2871e833837a83680025cc9cfe3b5a14e09b8f7690a9e3211799f27818561066e9368d587be7809bf6069417b02b80466d4a00a0cb9f6e02d9aa60db9eda05ea182a44a7160ea8f3273f8eda04e817292f877a1db9e32853a15e1a6a9ad05ec9f2a6e980e28a8bfe2539e0235b81a68de847a90440c302b9f6e6f8804676a80c205ea15e066812a85b86a60a282a60f597d10a9d3324c887fa88893290a2c0ae8579be2011a9ba05c8a0673fa14e1b99409066c0ae8579daa86083f21e893324ca880a887932105ec0c202b9daa7db9be2011819a85b828a86083f20a9817a2d4428b02b9be27db80c2066a16e76a8046156871e1d78fa685386ba802419b02b9daa0cb80b6011836e7b6806204aa1820fca7169e28f3104ac9f2a6e8a2aa1081a5030c0ae7db9be2030a15e04aa16e936a4ca1a993d66e687fa8bf93cd04ac0ae76a9aa60118b0e2948aba04a8a921c6840e2b9a9ba2ff980e0698d6e780828a1b5a37a01086d9030c04610380ae76a832e7db9be2030a16e066a18227883f20a9c71e1d79411066c0ae85b9be2011a9ba1c7875e5cca14d030c0ae83380b60118b0e294836e2ae9eda20c87661d7a14e27b8fe278c80c204ae1820fc93322fe9321030ca922b98bfe6038a7e1b58cb688b967502bc0ae04a835e10280ae04a835e030a73a292a736011a70e0a98c2606685ea54f8b9624ea2b5066c19a9f481521f342a702b8af604ac04610b8c0a30996da04a80ae0ad866a10b80ae0118c2612883fe0309b5241f840e93282a63098c0a978a8461c58b55128c42e0118c260ff80c26d496460a9442f105812b030804602b80ce04a842e3028c261018b5a9d489862668a4a2d58cd6066819608b85ea875442f04a83fe02b80c241f842e941a752a0c8b0510bc12a0ff80ae03080ce011832e10b986a6fd832aa0c85ee3418ae6301a9be2eb87c638a8916518813a92f84ea013442f26a8b526d4907e0338d12352840e932a492a6f899a0ca84ee33d8d562398cd211784a21c787ca0e3a04e8288bce28785521348f7e402896a29b86a627598761d79ec104ac3fe03080466d480ae41f82b604a8c2610191622cfa75205c87ca0e398761a9842e968a31510bd0be986412b02b80c210ba50604a83fe41fa5a2a4c442f0ff80c201180ae148a366146a3660369b5241fa58633d840e932842e20c8172)) (q (ReplayFast.packedGroup 6 0x505913219c91c69fc92064f58a664c0447b4a5843b04d847a0ce927e04d847a10e833b23d81328ab833a13595da1858e99128c5ea0a6932e14e84be187a96111ec1360f3847a49f82223588e46162a3fe07388d24e7866a31991c6090a2766a393523668a6223c85ca9b8963d11ec3ce3588136162843a11ea3fe07384a24b4866a319a2764d48d9a23c85d655044a38ff81ce23482223588e4617aa2b68ac829a24e84a219a8c669dc824289d90b6a6688f240796ea7a58965128ce460ff933511ec43a0f381364efa3fe39181ce8d68c6692081c24d485d689d88f25b1443b0f38e4610bc3fe49c43cf04c941e04c93a604d81320f3842e10e8fd24b6443b04c93c510bc3ce04d813210b945a162a89a4288f8233d8d6608b85ea14c84228ad825a1618382521442f04c94ed0f3cd66397813604c858a4a885be0f3961219aa89a42d901e8cca27623c95dd0f3cd6639785eaa4aa89a42d901e8cc83ce19aa27623c93e10f3d2629fc984d082e8fe4ea413704c83ce04d820a10b8e5e39197f510bc42e56f95b250f886e07388d255e8d623399f3242890b68a8901e21d8df28cca6c256a8b5e568a836569442f4e9939a4d98d62339842e08689be8a4886e07081ce2349f3242890b68a8901e3fc8b3a37c8d929b0885603c948e2d787e218e829a246893a5b6a99a5298786489442f7cc90a28a88b3a51b420b4e281370f381360828e4610e842e4dea3e68a190c68d38d666cc954d10bc43a391842ea2690a28a88fde54d443b391858a10e937a8a185d24318efe8d3a29aa1f847a8a481c209784a20ee827d11ec58a391a286431a34e174825e128838251e443b162843a21b81ce234851210b81ce234a29207089be0868e467cc83fe42d80f2523901e3fc829a246893a2598856a6687e218e87864dc443b10b8e460ff946910bce4628b420b0828132397941d082c1324b6813250781324e181320828612451914a529420b35981324b290a23e0979a52141374ae813260a8e9a0f393ba4f1936a0978d661628ce68a185d252c90c6825a34e128813623481ce689842d04de29aa1f8ade29e8efe825820a1fe9282689821a073a2be1ae81c204d862a09f88563ec8e1d0f3c3ce4ad83ce04c986a162843a11e85224dea286431a29a4a5a266a1f85e613445232378d66162851228b869aa2690a242da2a24079e0a8cc95865628b5ea0d958111ed5928a190c68a6a89a580443b584960a5668d662c6945a17e88dea2690b642b901e40ba3328f3824211e92a50f3c13261a858a0f3843a5fd97ee4de94ca086a35e0738c6613f85da5ae443b16293a6358843a33788de2c6a87e42890b68a8901e37c89662f491c60739d662db946d10ed7927cc90a28a88b3a5af43cf04c986a0f3858a4e1937e33796aa4c543cf359813261a858a0f386d610e950a59a986608697ba151a35e14881cd1b5ca2e50988dea2690ae5d4930d0f3cd6616283ce507843b8a190c68a694169dc929675981cd0f3ca2e0f3a3324a8a2164f843cf359900e4048f828a8a29a8a1a89a5e696fd04cc43a04c83ce64b84d61b5877633ba5a647588f65e046d70f3843a04c994264b84d6a3a841110ec6d60f3843a23da8aa33b8e76a2ea2aa13597821ddc02600a90991d2c8d260146d74ae83ce10e8aca0868cee68581ce23da8fa8af825207984d6a2e8d5238e8a524c793ba443992a17b93b110ec6d64ef43cf4a083ce10e874a0f3861256b914e915474b39e85f246a8b9a064a45657f990510ec43a104471b39786991c5c83a23998d91c1c2f20e09f2d17bc7fa2dc8bf510ec70616f83ce10e8e7a17b8d063528d5612fa63510ec70634185be17b83ce39e8e2a35f8d7aa4a99fa2a48aa62ac892210ea6ea1c5443b2a981ce961871a316843a45e471b0d8904d1c1c70616f84061c6945639792951c6c3ce33b8e3aa7d83ce17c8cee38ea65e35f8d7a2a48aa61c58e5e45d91511c5d16e45aa5911c1c5be1c1945650f84061c6470716f83ce1c18caa3168e7a89881ce33b987e99785f210e94d252f8b02994948110ec9363578916234858a36790b64078ff225988521f8863a101843a1e09e951c1c5be0f3a58a1c1871650f94561c6d432513859e50e471739ea6611c1ce7694c430f34185f606f830e5e346db0978d661fb46d734486d604c93c11b5c6d634481324ae46d71b58d1204c93891b5cd1204c92821b5821a4da910e44585f661581be0a6954a033978d1b5c58a75985173388d6639688de0738c663fb85229dc8866070854642d82424bb901e3fc8112364a6d23cf42f733885460bd85151b4d6e68be96dd1aec8363f1469ba2687fa65345e73168c66179467307081ee8d681cd0e1c22217ba1d6481954904cc3ce04c92d6450913e19c413304c83860f394a24b441330e1939e0e183ce04c941644d913a4b4a89a17c91ce086829a42d963240788f28cc93d919ac1c207b8fee07345fb07081ee24081cd0e1c3ce0e185fa52892b517ecd66) (ReplayFast.packedGroup 6 0x16980ad19fc1ce1e9867e3fd490b24281cd0e7cb6e176839e82341170459281278d31e34393c5270c59a50b4993246a309167cd6e39aa522376a2da35242ef16b859a5f541170bb840604544034ce94225e593a1045c1320bb840216789922708e8a78094d60459485270d4d2520951639f8115264ccde393927e25ac52e49c4117166838202b804680281160e448b316680ad1ebc96a22c933a1eb93a125ad39e1eb9335167c2ee100929e9719299128c96a50944030bb813210085f28da44031008d864a8a3c249f92720ce9279100c2ee8ad84ba0968e3a3a3929a4a8927e12892710d9c5ae02b42ef4a582ee0d98e5e39885f232c899254342ef0d9927e0bb85f232c929e49c859e49e42ef61582ee08b85f232c829aa57817e2d7927e4a792720e0a89a1008f5642e499304ca2c925ad39e8a1937d24dc13e2df467f2128c7118dc63619f477745f8775248c1327c3491f04c9a79244c1323ae47af35aa9510bdce521eb421308482f5235c13281f48cb272a11922cc13276348970d7a05d21de3363d3486733a8c85218c132491485f04c8b35139c13213944eb04c84e9138c13213844df04c84dd170c13217045b704c85b516ec13216e485335c8c01208c13270c480304c92311fbc1327c647e704c8b85182c13218247db089978d1f2c03e3fe47c789d95c51f0c132497479b04c96ed19fda3619f477768d98b91b5c13263743470d1970d08ec08608e46d33a0964112fc4be499403b00ea5ad1aec13266f46b716895191a6c94a68f444726d8445199c8b21f0462b0d18abd185d16694345fb3978be916fc5a254945b35fd8e4e5fb43670d9929514bc25e1669689148c59a4e943672e28365135d0da7fb44bb04ca8c510bc80a4e3436749f842e4a8433b097859a5de40af38e80ad04dc94e0568fa66d983929ea81561e4898a0078c5619b413300e85b24ae803a16c938a0d981328cd8136162833a39b931e0e0821a5a78d86443a85621781728189cba2589caa12ea8fe10244bb4eb93aa208863e5d79ca62278666925436700e85b2105433b4f1931e0c8d38a5be96ca4ef413700e813208685b223da2be61ca502079813617f829a02f84163a087ba8f54137086a2be12e88f6940803a3288cf60ce836504cc03a16c928100ec13600e813250a413704d803a4b541370c8813600e93a200e81324ce9c5a00e858a0f7c25e5aa977a33797bd04dc32200e93c2135821a00e813604c858a17aa2b68ff83de5a785228aca1d60a6825a24e8456134852e4ce9c5a4e88382175968a7288cde4fc458717f84b50c8c4d604d832216f44d700e929d133c21aa3e98f912dc21a425433b8aba46213584ba0ce403b12d803a4ad44b712d813200e93a512dc4ce75984b5133c4ce00e938a073858a00e8586179ce464d9939e4c68c667df4587162803a49f821a2348d6239185ea8ad939e0a6a1d624ea77219a90a242d824a8a8901e22684d2600a61e25944cf04d84b60c8803a4e244b700e927d0cec8f60868cf66f9a45a14d8ab2a1c43230868e8e0c8aa1100ec03a16f41978389aba0cc9ee100ec03a04c92da04d833a187821a184829a0c8a466096840675981ce20d803a35981321629426396a772319819642890b6241901e3fc8d923cf87224fe432326fa2920c880be07987b90c8c88a35284d66a3403b04d8406184803a391833a0c88fca18792aa0e0a0223e9a7aa645a1a62b39d190c8c22214883220f79c069ce9b66261a782187843e8089ee20ea9d1910fc5d64aa43df088a50a0f782410c8c22214880560c88a460f7a27609088f281742af086845692f824100ece460ce8136162843e00e861e11084b631682ae428a2a28a1a49e4df44b71108e4600e84061849d66073819605ca1ae7468c664fc444317485d64c54197919893a246821a0a69d660658816110a552a13a52e302a835110c93a246821a0798242115a45d065e46624e8932246821a875829a5a79d662578d66162862e065953e006a616942824294b866a12e84ce1ad8c264c1948a48694f615c847900ec21a8af8e8e26f81e6135a8ba3528cda1ee803600e80be5f1828e096844110fc33a086969e75981ce2348e46359813616285ea8ada2b23f481bea4a829a875825a24e84d2062852214b817216196329fc978e98d8b5a12d89862668b962d587e24868966175901210f86d1161d0ee175844291e8cde492452f2058b962d6a7da97b97c1148c52a14e84ba6a344d3064819603383cd0cec33a04c92a10cec33a16f447b72e83c679e433b0ce858a391825e49e977a49c433b11e833a391858a50c96ca51444a3337844111ec5ea39190da18792721758f610cec33a49a443b1748ce635a8b6e14b43cfa4a968e14e413704d81324e8843a0f3942910ec13650643cf39483fe04d93390ceccf608b84a104dc4d211e843a0f381360ce98268ff96ce5f385d69209819134c47a10e83ce04d858a0ce92ce17aa92a088a1d606fa3fe07388d2391939a))) (q (q (ReplayFast.packedGroup 6 0x2979f99065c61206584b60e1855913fc19209288ea07395f23329e42074935e4d093624d1935a17484fd096c0c661a82863a48259064c1924d785a24d1419316a8191156d65a4d842a7257a752607a6dd096c02a045821a094a23209088ce23a81c207395f23329c162168fe629ea2a240484a2259855a98396c21a9825a4d342870a981160318132086a35e115969e104836a0a181da1ae84a50a1c11600a80c63a4813218885ca086a8fe0a1a7da0a9835e03ea35e0f580f261a805209985ea0a344cf6cf9ce20d59d3d0a9c0c63a48132011811600a8622086a35e090827607981da172a2320a1825222688920f5969e0a984ce134c28e6a1a241133c116086802a0318e9204c86228d783d688c824201185ca0a181da07981ce05f94fe16684450a9c4123a4986a257835a0d882a60a3891a24f9c0272e83a671942a753f862e94a882e74f9d4e0a99d350f5c2be26582b226e8cc2138439f0e190f103fc84233a83d68b340c7045a29226f808600a80c611796860e78a4a16480ae03f9146394912d03fc9be23d821a257841203ea6a618480fd0e7c39e00a81168a480c6117812626f808623d81520e184b61848e861179716169a8e50e7cac20e7440318480ad0e7c1168a489be02180c600a821a054819209681ce07783860e7828e099805203e84110e7c11600a80c605488f60e184b65f1a292064825a07381de26f8086117968608680be257a6a6170839d0e1d146440a66643e425b2348401064ceea50a415345290fe999910503fc2260e140c7045802a0318a3a26f88f603f8ac1031c11600a80c64d0936243d934643c8ce614b97c5031c11626f88f600a80c603fde8a6648ca233aa0f624840c7045802a086a35e07388d28a489be02181c223d895e13481525c1829a0a384ce172891a096893224e826603f80c64358cda33c81921f487de1f888322d78baa70b896637f8ae619b901250a93a61e48efe168a7fd064c11600aa292070821a8d781ce23484d25f189be021882e06482ae94b41932349e96259900e404a2a229e88564fda47e500941e4e986da4fe4153045802a8a481c2086a35e07388d2134a8fa04c89be02188f625780be064aa2e18c85ca03c8152243a6a60a1839f18685e90a1d14a44c90fe4418bf24809119054c28602f88d225796a601494fe054813a20b839e1c49e96259901229e836a1b54633a3e89be0d78385134c2b226e9146440913e24885a23169889064c11626f80be00a821a8d7a29269da8fa04c8086257831a0e180f20a184d217a89a25a9819225445eb01494fe053813a2eca91209d9d4e72e83da72444d3045802aa3e89be02f831a1868385064c9ae0648baaa0d44474e9939a0bd93910f5c8f63228ceaa4b439f257a0d2210a9010e1d4a626889b626b90ee452913243f845a0c3cbaa0e7402b045802a632a2b624f85ea086954a91c8e7ea4aa2b23f4829a780993a0738e3a97b95ce0338d0624ea1d6089830e3bba25a57c83ce26d844607483863d6a6d60288a7a30790127a58d910f3d72e4d1430f045802a17a954a5739e02a4a8fd20c3835e450913a44182421688d6619a402b045a2b608685ea0a6a2b2a4a8fd20f3802a527993a07381d2234845e71695f23d68fe68a883d6100dfba97393a50f5c40250a402b045821a3f485ea08983ce117a1d60a6a2b2a4aa2b618c802a6c084b6073889a233a6360748eee146893a1348eb21f387e22599a56403942650593366fb939d0f3c11608685ea0a682263f483ce38e84ba3428bba5e184062d643cf045821a17aa1d60a6a2b2089a92a3f4a2b6298949e64e81ce0f3936243d93464d6935e9fca35a16883d64d381c229992064b843cf8ad893a08685ea875829a12e8c1230c84065b684d20f38b962d64a6317aa92a3f4863200aa7f229893624d593464d6934e2028d0e4c44a6308685ea0798a6118ce2b624e821a17aa1d60a68226a4a8fd213494fe268863226b90ee452913a2ea87ce1f88d0e4414a636a382422bd8539045c1164a045b316c8e5239897fd292d3a63949399291c8d622c4a434d88e4e4d64a3b4d58e524d84a3723ba32d28bcc5a88f496b4d193624d58fde4c446b320e86b119fd76a6814117045896a17c9e0228a867e28b94d239694cd28bc96a045804e19f8e3a17ca47228b467f49f867e045896a17c8a2f28a9e0228b929e4a690a649e467f49f811625a804e91c8e7e341822e28b9e0217c8a2a19f883a4a5929e4a68e5623790b640789668cc87fa4a19fb64a3467f073867e8a390ae49fa59e4a7496b25a8a3638e81168f0a9ce290496b49f8a3a4a692a2337896928eca362398a2e04592a29999a0a49e4a3749f8a3628e8a434a88e4e4a64a3b28d8a2e073a3c25d685920978e3a07488d24a8927a394a3da4a58f8a3e4a28e3c18f5a215827e316863a058a97a8e78b3e5104a37073927e2348a2e7ee92a24a7a66649e975a4a68cde8e98fe68a8a5ca49c4a2f045927528ace7a53e47a7) (ReplayFast.packedGroup 6 0x482a35e0f54153045821a00e85f20a683ce03f80c6045803a17c91ce2469e02054910612d88f24e88ce27dc838a4e64153031802a4d940ff031811600e972a4e740c7045821a00e85f20a69e0203180a25cb859203cc5c202b40c7045821a00e85f20a680c65cb91ce246972a78080fe03c858242981ce44f993903cc116086803a17c829a031972e473891a5ca9e02508913603c40ff045821a00e85f20a680c65cb91ce246972a780802a43e80fe4e0993a2379fba07340ff045821a00e85f20a691ce246972a780802a5ef921e03ccd6664e8909031c11600e85f204c821a8d781ce5ca9e021888e7e00a91ce098826603188d20458132104a7da00e85f216680f2173838213540f3045821a00e85f20a691ce0989e024cc84d21c69339031c21a8d783d603190fe090891e481808a09640a31178a4500ec03a03c80a24e78e4e4e940a300e80f20288116072802a03f8a42086969e0e084068c595f60b19e5614f854a4df40ff04c80ae148859a393939d03cc03a38e80a200a811623d89be2a08de603f8c4e054967a101816e03c817e4d993464e984724ba417f166840105bc9be8a48086086a466089829a24f820654f869a206a4c2786415338e8c4e26f88f62a08de68f1815205b84064158fd64e98e464e8416f4e08e464e141534d88e464d740ff04ca5c602b836616693a100ec03a03f80a200a816e3a281524d993464e793a64c6854217685a6a2da0cd054c0a205b8e8a045802a101803a05f815203f821a5a781b29cd9232064a60e0a188d6065854a23a9e7e07341b3028816e3a2811600a840600e817e03f821a094824223aa80a04981ce544824a0c682861848a9e235419306c933505bc11600a80a2101803a05f81520e780fe086819208f85c207388ea94082a612d9232186a3e900ec0fe04580a2086969e101802a04c803a3a2862203c816e4d9939e4ba82f21519fea7d3a0ce0e9831e7ae416f0458132028803a3a2862203c885e08680fe5a7840600a816e9cda78206ca60e0a1852e4c34287166a3e906cd3061c1937d05bc59a011403b045821a8d781ce03f80a2101802a00e81c205b93664e8939e4e992ea3398c66151a37d00ee35e090811e00c891e9e0898e116803905bc16e4ce86724cd40ff04580a2086969e101802a23d89be3a381b24218a8211580fe0e7815205f8c4e065a3ea06488528fc84a503fc11626fa29202180a23a39086344840600a821a25781328d7a8fa97180fe18881ce116892217288d21b58c5a3f9a28e3e0a2a242b828610d936694693a50a1c7ae50a425b0a694fe54f423f064823e4e885e64e9423f092823e0bd93624d6a4824d7424b110855a0bd938508fd3824dfa4824e1416f16680c6097816e19c83de50a416f5de9425031d37e19c9381028c02a045821a031816e1469a3a0e78412a3f815202880f208f828603e81060ab824a070812609681ce0778052099a57a0a38bb210e86120da96b1096c8d209642af23388ea07381d2096428700a8116086825209088ce23a81c2073825b096880a10b82f64db425b2599a560a1900d08fd3624d1935a4d3880a34340a3045802a05b80c61468152104839e086822687580a212d823e481415305490f5028c116104821a875802a096816e031851a0ab829a63c8226112a46624e891aa3f9a3a094824222688ce23a81c20738206526801a028809e0c384a20ce837a0e1839a27da6410e1c55a11193110cec51a94a832a1f3898626787e233389660e6900e8a889690c3c61e23584823168dc63d6a86629e9e9692242f71609cc905fd2e24ba92e6999930d05bc0c6146802a0ce81160868412a3f80c614681325a7816e17280f218684464e9852293e416f045821a0a6841205b8132045821a5a7836a00a82262478456128835e9f6a35e073817e0bd838613482be26989b20c390f9111c3fe4e7938e10b9091047c24a23c811e008808a247416f04c816e01184461669399111c0c6045821a88c8412a07813205b8046148862203c824207681e6094889a224851a096895e2db83865c1828e111891a24f851e0369c0209d9d4d10ecb6e2dc914653f940105bc0c6146802a05b833b4e6833a507416f04c825a045861a919824205b84da8fd8b0e0ac821a0a6a23203183864f896b6509438705f8116086a35e07381da079802a0bd84d20e190fe10e910505bc11609081e6086861a0a6a5525a780c6146813200a84a205b939a0ced37a0ce9331128d3864cf93a614885ce048416f045821a104861a0a6817e8d781ce09081da07982f613484a20dea22605b44a3045821a186829a090a2320318a529d0a74612844d3045821a43a90ee53f932905bc02a033816e0e144a3045821a07681e653f80c6146a35e073838617b9401111c21a134438704581e607680c6146821a8d781ce05f94fe0ff84450a1e2a2128425b096811600a80c661a82860648e9208684fe0498412a3f85c2833a0820dd836a0d794964d093564d6934e)) (q (ReplayFast.packedGroup 6 0x5480164b381de06281ce00581e608fa3664b492ae16092b108fc1ce005823e4b541e7079818a077804e073801639e992e4e5994228aa51e294823e0918c8243990de0c08b9e17b92c5091c0164b5423f2348016084dfba4ab41e7077818a08481ce005929a07981ea8d994361609439084ce7a073801607981eaa8082121649435084c0162dd943507ac01651541e723480167ee9435077c1c604581de04c818a00581e6166a3664ac92d239c8d6e011a0ce15192a6044a0ca85ba5da9f141e704581de04c81ce234883600592d24b5867231985a214484364b090a242d85524078ff21bd89668cc8f3e1f887fa4af863a4b188f295086761f387c630f9bbd077c18a072c11664b8c5a46e99424e5987239e8132097801643990de4b592b296485a21728046833a5666c395c106fc132328859d062c18a06f81c700592cd06fce5206cc0164b6418b0628151065c0164b4418b00592da00592ce00583fe4aa417f3dd854d054c0164ad411f005944d045c01649a40c71ac86868f4403b1ffa099005c02a4e2802a00585b622c401700a910e06c80c6005811e00a91164d2803a079936900ec02a257811606c803a0318d12005811e05493ae445883a23c821a914817e4f08656a378b8e4ec87ea278417f00a811e4d2801620e80c6237803a045a37242d901e97ba54e4bb93b2901867642293c5054c8f21dd881e251864e8b986361e1865a7d0411f005803a04581ee23c81bd005c02a44380c600a801608f801603181b200a811e054a8de09781ce4d293c64eb883616481d28e98f0a35a9a563f987262414153092817d047c0c600e81b200a881e073811ea378b3e20d825e4d293c6164a3a63c28d6a3f981622e98905047c1ce23793c27ee9349005c18a04780c600e81b2097802a04581ce06593ae031802a4da813200e81b2045821aa3f92ee0058e6e4c782f21669859005d36a1518ce220d910a44488de09793c60548d6a17490c64328fc69a18d3229e902e3da86fe1c087222968a5690282122158c5e0718015065c8364da911604c88de23c821a207894e2cfa8264f1815235a90c64328fc629e902e1bda8fe1e396a24bb863a194a40a2158c5a070a3f637882460a3967e6ba418b04780c6045803a06c825e00aa8de04c88de23c81ce4f1883635a8cde4c789e297290c629e8fc689d81c23d68856316863a1c89a624eb411f031811600e88f200a81ce4f0a35a070a276062410b07b87ed031c1b200a8116086895e44393be03181ce042936a077811ea158cae07b93c613981931088f49042c11600ea05604240c700a93be03188d2443911600e81b204581964d281927ee94924f04197443911623c811e16140c723481b200e8aae04588f200a821a33da526354a8a24f18c5a4f085a2656988900ec02a44381ca00e80c606c802a445934a4da8196079e66642993c64f085b66b941cb04581ca23a883a08681e617d87aa46341e700a931e031934a164803a34483224f141cb00e80c606c802a065c8de097934a4ea81ce1648f0a9459fba07481624eb93c2695894e2cfa84e065403b03181b200a8116086895e072803a077d34a4ef936a164a6664f1a8aa39d9a0233b931e1c592ee16ea41900ec95e045802a09681ca06c93be8c88cf623a883a086895e8aba46212d81de07a803a17d992a6eb9a11072c0c606c802a07281921d2934a4ef93aa0739fba07493c292398524eb41cb00a874a03181b2045821a4d293be0739fba33d93c23a0a2ae918a53600e40c700a910e0459d6603141bf8a08115031c1b200a80c606f81ca04c93aa07393ae079863e39ba6fe166a14d079d3aa07393ae1fc93c1072c02a06f80c64ea93ae1ff89e106fc0c600a811608693be4ea81ce4eb99368af411f445909a4ef40c704c81b203181be047a826062c02a0728115047c1be00a8116086911609885fe0a6822606294fe1f681e60478241098c02a06f874a0658966403a2a205441bf06c81165e2811606f80c600a81b208691160a981e60a1870a95e881609842a700a81b2031911604581be344821a89d824222682861c288161f494fe022808e931a5e61ae428700a819600a89e1065e85e4ea40c706c811608680c606599ba42640c700a80c64ef911604588f600a8585031c02a0318115098c05253fa6a1096d1ae48f40c708693be8afa46233d80c600e84ca0d78535092c04e460417f16e817e344973e3328e96861423f073934a160936908ec5ba3a880c1072d3c24da85a214541b300a8415065c02a4ef410b33d895e23d821a094a2ae97b810a08e96861afa3e264c41934d29fc24f1417f164971d05bc2be0ac84e1054d3c68a19369031c8f608682528af8cf66f9837600ec0862579a768b380be607402b00e802a528811500ac0c6045803a5ca9e0200a80ff03f8e5a39897f103fd74e5fe402b031803a00a811603f815205b81ce440821a473891a5ca9e0217c993a0a6416f1609365054c0c6045803a5ca9e020868152) (ReplayFast.packedGroup 6 0x1aa416305485a204780a2062801604c80ae065816204581ee08492c24ac819215192a6950a2fa4af419333885a204c80ae3598016900a0ce3168e7e13981924b6421323781eb4b085124b3416306280168ff9269047c0a2062801603ca94e0138e7a91c811e57991be470959656e955607a82e658188061cf411f06280f239ea94e53e816216880a2100818aa53804e39ea51e2d794fa91c811e64b99423168a52303843642c906e17286b6005958e17e92c1047cd66062a94e0138e7a53e85ca91c80161e7811e50e914e50da33a46d8f924078235079c016512411f3598016047943650e944a8cea562331416306280f22398016058919a46781e6329a589058c0f239e818aa53804e91c8cee53e88e6028883a00595a6466919e55e82ae6508c4e0b9a27e2d195b231f8b16844a0aa13d9fa103cc15203c816238e818a07a9a26084424b220855103cc16216880f1058c16209141df50d943a9999459058c0164b680160288162077824a4ab85264ac424b3a3818a239801642fa326316843642d901e4168237512803a51141df3a3818a6898115058c23605880160a181de4dea66658241df00581de57a959a5568cc6109a62a68741df00585260779126561416333d818a239801605892ce168801609288da8cc851240395ea6fb9545092c0164b68222062883a005824a90b92c21be92c5092d5d65508f4233142370628236005886e516943a5128e425134237062a056058c016513944a33190a28a88259028c0164b582620288236058818a2518016396824a256804e96c82a64b482e7329992d0a9c016437424b0928161098c16200592d60058e5e4b340a3062823605881328bb80ae09880a24e8426339685a24e7421317087a6084423707a816206289460058e463968e5e4b492ce43790e64b690c2a5382e5058c15200592d6062811623a8236251801609881624ac90a64ab81328e081ee4ed87c5058c262062811608d88de25180168ffa36207090de31a843616f90b642b8162407902e25987e20a992be18da7e50a9d2ae21f84064a942630458236062894600582624b38c6a4ac90a633892ae34981ee86f92bd098c18a04588ea08d8946005a3fe95192ce31a92ae39590b642b901e40ba3327d192be04492a508fce7e5f6423706282a609880164b48e7e33ba94e56b804e47ca4f691c823e47c8b9233b90c225689460b9803601288e208da1be1a286610b9d1f22398ca69aba2f10a9c26206580164ad818a20ea94e28a8e7a013a47233b88e60a9994289f8c7e64b8c5a0629a3643080164b5825e1728016168a56610d958e42d901e8cc82f214092a60b98e150bcd5629d595810a9c0160a9943d0abc01650f42a707a825e062a94e28a85ca39e804e91c8cee005943650e8a2e9d54263098819600592da00581164ad818a251a94600592ae999905a4ac426306580164b680164ad801604592d60628016098a2e63168436428a2a24b38fde4aa426300592ce168818a251a94609788e6005826299992be4ac88da8cc880a8d8901240585960708efe8a68fc22c3827e8db8162316a86618e8cf61aba545098d5628cc900e8a8826255741bf06fa5fa584428f00c961d098d5323f79575096d43e50c945a3f7944d077cd623f281dd084c5c20d98a465ce41df37ea51a2db953506fce4e3949601022c08a02184e9062c15207781be073801606292ae4b484b24aca36609692d9062c1de06f818a0738016559828e39f804e91c82120988e5a55c84b25654263005956e564960e554922207485ce15f8f963d642132348016098821255c8582565428f005828e5d58e5a8a2428f23480160988016234828e55c96163fa95550a3dfba55d952e54c426355b9fba58341df04c81be062801607792d209892daa0980a23a2813241c92c1098c016096d2aa3378e4e14b41df04c81be06281ce00581de39f81164b492d63198e5a168a18619ca35a4ed93ea09b891e5889cfd077c1be07380164b692d24b5843e92041bf06281ce06f8116077823e47c41df00581164168e8e09781de0a192da43990de4ac81d216486d28f68d763e28f928a38f063d6a6ce316a39e4b041df07780164b5824b0058e464b641df07791f2045823f3039941077c016045905a4ab92da072e6664ac41bf1178a4606281ca04c8e8e005a7324168115062c1520778e3a06281be013a472073801608f937a096956a12c960108fc1de06281be0968e62397801655b824a08f425b096818a64b8c5a06f8a2a17281ce234801609882860748592109885a4aa97463f9428700592ad098c18a06f804e0778e3a91c80164ac425b06f81de06280165138e5e4a7801650d824b164aa0202b41bf077818a00581be09295b2096801639895b5096c01661c81e5092c1be49f41e756c8e5e56e41bf077813202b818a00585a206f81e64b48e624b341e700598724b541bf077801606f81e508fd74a58341e72cb944d06fc1de04c80ae168818a00581be51541df)))) (q (q (q (ReplayFast.packedGroup 6 0x597927249ea64e49f40430ea88d60a980420af8e3a04c8316200940625f824235297da15542bf0d982a60ea85c243387722638e3a04c802687991a60af43170c583d6816848684343d70c5849e11aa0a50eac8d60a98042187a1120eaa1da67c8ad278f846a82a43ab127846e78f966282a431778e9dfa11b9e0d0a9c04a23541bf4de8b1e2c697b1012c172012813291a804a01083160a98042187a8621848132058844a9ac822606f42a70a78612187813212684960ea836600984ca0498ef60a9898e2678c52960986a06fa2b23744317010829e184861e01281320c5849a12583de13283d50f7c1320eac3aa0588c490eadde60ea9c390c5c61e18481320f7831617081c28c381d207343df0a78c5a12783d60e7c39e76c43d735281263bd904e8c9898e28d43170c5839e13283d50e7ddc60ee9c290c5ddb21329e75012c042012817248b829e119846a11b831617080420a7861248684f204c839e0628c9e0f5df020ee9c610e7c3660099e6e70f9db279d8d5a3279e6207f873a5e794a65614317010804a05c922e0a784661708042187a8620afc61232c8519097c25e11f84967a483ae7ea425f58b83ae7768466775404b012825e36c85c1097c15a184825e9ea82be01281320e490da05585c23728c5625094b66a692690afc8ba22d85320109aa263d425f056804218798f247ba7aa09742b75a1999e658846a665425f7ef981200d9eee7149ee67ba8bc6a6041df668999a11a9965012c042170861e012894a2c08dd1012c5e204c94b60e44043058804a2d483fa3718dce2c381660628016010937a201957a097943a21aa9a2070863a1d0a829010cb523718162062861232c83fa01081c221aa30e15581dd010cb52371804a04ca656058844e373818a0af82b61848cb2201801605983fa2c383160978042a0a945a3c0a9a23f3a7c10c5cb52371804a04ca656058844e373818a0af82b61848cb200583fa18795be39484810adc0160fe858a0ad85ca17881c256c80160978426a0a8efa3e085760e0954d0adc0160628cb24e682b6070886a51342b7005825ea0a8efa68b9609012cb5299581320ad84ee113804aa8083fa3718dce187818a0af848239493f90afd7361a742b70588016561404b00595e1010ce52999403748387fa20193e5009c016468831618783160e783fa0ae82b20af8162009848237186122a780367a79fc60eba0a900dc2ba0ac82b64279e8e484402705880260059191009c3160e783faa8086120f5802647292361018e5248a40270fe8612a8082ba012802601082be00d842699183de174998d0f7c6120ae82b20af9e867ec89620eb83aa821aa1e1069cc10f5c2b20ad82be0b1853e7a99252792439f170831743c83fe0ae82be0e785a626c82b226580ae0c583d60f78e1a7a083ae1bc85650c5c3660af89ba26c82b2012802601082b6265840254a831648484f214143ff0ff839f43c82ba0ac82be18684221e9839e12284627a744230ac82be02b9eda82084667f943ff43c83fe3a282ba0af910216380ae38643ff43c83fe16982ba48a8cb248d89b22698baa47684222dba001108d22a48d89b20ad89a62ea91da2dba12e0f49f65100c2ba0af82b681a9fae7cd83d247643ff43c82ba0ac82be16383d60f79e820eb856602b8e1a36e83990f7c3d643c858e0ac857254a43d743c858e0ae82b20af9fae79684667f243cf0d982ba97743c70ef9e690e7deba7f983a67fa438b04c81623288e864a4999228c89f2248836e0e1c922244a1de0b8436700590e50cec222573911e14e43233a08b3e657418f0d0a415052e55a0529f060ed9e79052c3a60f0a045034c66605280d2063431b15b97dd0c0e7a29e74163058803a8d983020c6979e146431f0c79c1a0f29d5d0c7c3c20ef9c250c6c03a0c0949e8d981625e7830f4b48e4e4b6430300a9269058c02a49a803a00a818a0c0a88e058858a4aa92d25b292b5058c18a23a803a00aa88e8d9816289d42630d78261058c16206288768cd8c8e3bd92ae169a8e10c0c03a8d9802a4b641633a281624b642f74a99d7a4b442f37a598750b9c9469fe42af34793f10a9df0a87683c6754427f43099f5098c2221b38529077c01611781de0ab425b251a9a1092cd7a325423f312a32a11342373f292d9087e32a24841634b492ce4aa92b6337818a1758d6a343a09649a87e21fe88064af92c64b081629104213a279bc260b41eb0e6812614341e76c29ac6213998903ec0fa087419713a81ae138419333c88eea204163985a6ee888411f226a7d5038de0249a40a3114839900ec246028801605481620478192079819600e92ae42992b100ece5a237801608f803a4ab92da4afa40678d403b35985a200e900e40490163bfa29a3f080e236841e723785a200581e9065c0164b0419339688de16880160799436144a372429944e428943a8a8823e5168cde9729431047c11e06540e31ff88da06288ea168825e951a36203881c209f873a1ca824a) (ReplayFast.packedGroup 6 0x160c7e200da21e7a543fb1fe92c507bc1ee0fe457f6949dba6a7457716b93dd14be0f614b8241159da6e0d099e9037c8ae2298846037450b142a599156e5aa15683b60f09e65156e02e0e99ee5155c5ae4b545536d783b66da454b05c816a1df813e87a8daa672452f2828e4910ec43a72b83ca80c443b0ed83b274e43c710ea09d0e3c38e0f183b214b45477959c9a0ef9fc9150e03e85c83a67bf453f750a1720ef9efd14cda9264483be66d452f0e99c55149d8220ed83c279d4443110993d148c526148452b05ca97a63b45270af9742348843b10e9cda0ef9ead148c2be5d097b6348a091147dc9a0e99c45145c15a2c09b760e445136fda7ad0f1c3c672b450b14283b60e99edd142de5e0f0a019134c082024824112fe42a48c94060d68afd122cd1e849430b7ad830909ac98a09a44831178509074c06607444670d0a0f1113c0164aa444b02587f5042c10a009416f05b802510fc7ee009412b3028129092c24a2a1442321187c90fec1321f143d705b87c1026c78202681690ebcc22129433f6d183b66d040df03780510c9dbba0ed9b7d0c5dd820029a920eb99a50bdc92e24a82f627a9a890a3e21e0a399ed085c0660854303693846a66042f76b79ada25042639d892b9097ccf610b42573148d8101cc69601c89d21cc880d08bc6a21a59bb5077c0ce9a941b71d9a271032c1b6032836a0ad40cb077840601082f606d8612187886204c8026170aa02588805649a84d29db82426a69a8e007a1ea09880ca36c844a09541df4ae81b706d840616d41b758882f604c80260b785b61708612187aa0207181b621e829a08a844a22888c60258f66355851906de7aa16d861e184817221885c225782de2c3a55218b809a025870a1e087be06d829224f8dd212f825e3d98bda2f19ef506dc2de04c88ae08b81b60a0825e07742f70bd924258885c20dd82424a0840618786120d881320b7aa022ee844a3d9851aa7381890bdc3760ad42df00581324ab42db2828b490b1d91a030429f2828ebd09ac99a1c38489088c0ae6a942172748696287a83d074c9d21a88345066c932249893e04f9c028eb8241064dbe26e883b26cf41471138045049e0c2347a16103dc0160498032051a78228480f5051c12600c82b667c80f703d8dd5049ca0a0b8a782027824204540f73a28411012c52a1e584c289d403f867a0160eda12500cc01618783fa18481d2049803214aa6364a9926a0b182223e3a54614c92d20bda70e1529eb203d9ea500cc01649a81d2a80801618783fa00c830e0bd403300c8dca37180160748146a80861204c802618788f6012803e21182168af825206a828e06484660e483d6486830288e92da37b8199012c8f600c8dca36c8dc60fe80164a982c604981d20518612187804a006801e09a82da021a50a10a825222288ba0c98942056921a0a7922e0cf853e15c95790b6c3fa0c59a9a05681dd012c8f63278dca3718126074814618783fa04c82060c59a8e0909782056888a8aea5a61e4804100cc126074aa020058132009861e0fe85e20958852352842233ca50a00c808608184b6012403304c802618780320089a761ee8aa21328041095c61e0fe830e1204127005813205881b6112812600c80220959269074c14604c82de0b6a81a074414700581460e7c09202082b70909269051c412015962204c8612005814649a8222810414704c802658880560148146005893605c88622e1aa0218783fa11292a649a82c60ad81de9b588ea12da4c20bd843e69d8251077c5e20778db225043171788dc648b829e097846a0e741d30fe81323c5aa0a597a6daa02967259b831607383ba07491fd141c3fa375436702ba179031c36603144ff0d9a6bd135c36622344d30d99205132c36623f44b70d9a32112cc36692144a30d9a391126c3661e6448b0d9a34508ac36608a447f0d98a9511ec3668fe44730d9908d119c36689b41e30d981e1014c36601443d71878e02a1883ae11e427f0f5a00a72e83be79e41eb022a0f648e86b9012e33621d8e86327a23e07a8d4a0128cf209f4463265a7ed0cfdb5e791833e79544535dd8e4903fce3a03f80c1113c59a16c444729185b1110c4427bc83a680c44430f083b679a42a70a9a43503fc59a03f42a70a983c20f29c5110fc21a0c3443b0f083ca711443711781e910bc8f6354442722a88b63f6442388fa8ba07f44030d6a77d0ffc61a18480ae0af83d63e9a93d0eac61a18483a90f7de720ef9cb50eac3aa0f5c3d60e9a0ad0f5deda0ec9c650afc2be7b69c660f29f050afe1c60f082bd0eac61a1849cba79e83bea4f42bf0ef9d490a9dee60ef9d31010c3660ea861e04c82a65018d4a2008612235a42a00985c2a80804221d824263a94b654481ce02788320149e9608992d231b9ba5010c042235855605882bd0eac3660a98132009aa0a67ca96e007802248181150afd1222c7802a51340430d982a601099f2a5b801ea828132009802248188d62b486120d6852a)) (q (ReplayFast.packedGroup 6 0x63098be0ec82aa6cd4013004800e104836e0cb8176186861e02d817a01682760eca0be84984fa0f4a682039427709d9ff905ec00e28284120db817605e800a72b9a220aa417b004800e104836e0cb861a187817a9bca69270d9cd673c9d0a123822f0f480d105ec00e28284120db861a18282ce05e9d0a6ab854905ec4120b3860a11780120038a0a0db832e0f480d27359a6615240d302d84fa15389820be40130038a0a104835a0db81761879f5e7c999e267983b20aa9c81003ca0a104835a0da8176187800e00498826dc9b6e62183b20aa9b19004c00e28284120da81761878012002988e03482aa6c740d309d9b81004ca22034800e104836a0cb861a18780120ec9bc613e83d20bf8f2e3dd854e117a6f209b9b55004c0d20038a0a01284120da832e186861e05e801262798a20aa9b2505eca2290a877a1179b2a13e83d201ec17a0bf4013034800e282804a104836a0cb82c2186807a08b80121a598b26cb98ae0aa422f288876e6ca817f13e856a0f482fe3cb8f9e177407b28880d2003804a1c784120da832e186817e1db9b2a13e83d20bf8f2a3cd8fae4029b2e274864229d807a3479b1267c9b3905fc00e28284120da836e18686e605f9b2a62998aa0aa417f15a83d25ab40d30038a0a104836a05d861e6269bb26df98960ec82aa6c8400f0128176186861e00380d205f822e09d9fc908bc71e0eca0b20f4815e18aa0b61a9875e82e417f034800e01284120da836e186861e0b6817e08b9ccd0b6c00e282817600299fe72682ab025854908bc17e734821715a83d24c6417f1db877a9a486e6182817e1a9822e839417f0258a0a4c883d26968549034c00e28284120d6817618790827cf9f1267599d20b383b21529c6d003c04a1c784120d6832e18780d2003973205f82767d5875e90a9f5a11780023b58f76158826e3479dd267c9f6905fc04a1c784120cb80d20039732016836e05d861a1878a2202d80e63b38ed625e8f7611983060e584f605fa42a1918d1234782160ec83da113883e84b42178079fb236e9e2d05fe11e0eca00d034c04a1c784120cb861a1db877a9a4845e05f80b606782161588d1234780d1085cf723de8fae3b69e12000a189067c4fa05e8465034c04a1de871e104832e18680d220f973286440d3012877a1db871e104832e186819e864a19a034a1a9067e692182809628282a905fe692182845e012877a025876e282871e104835a0cb817e08585623448d1e06782ab2da8549085cf723de8fae3b69e120009f81067dfa67e280d27e4417f012876e1d580962b9829e39c8bb22ea868295487d1003c04a1c784120d6832e05d861a187800e2b9829e20f8e722ea8a1a05f9c72723849234785623dc8f7a3eb8eda784800271e875e71f417f05f9ce67459ca21248d1e1588f6e3de897a3b6819e0009c22a4d9d0505fc0b613e84663ca8f2e3eb8f76784854e157845e347a42a74a400f012871e104835a0cb8176186800e7289cb671a83ee0e5815e3cb8f327298f763b6875e0008215003c04a1c784120d6832e186861e0aa800e71c9ce602d83da11984fa12f8f2e117817d003c04a104835a0cb861a0038e8636e82da71d9c8e15a83e234796bd0b6c71e0f683960578f2e3cc8f763b68002085875e7409d2a13e849215342ab7229d1202d846613e83d23cb815e3dd9d26153845e90a400f0b68ad626a871e1229c7615a83e20039c7a1d79c7e2f49331003c6a278480663ea8fbe3ce8ede0aa800e03b448b1c783da0e5815e3cb8f323dd8eda00082161d79d0213e854e157845e1238492344a6f29ad9c39085dd1e741a42a13e845e15340d32f48215031c0c603442af19b901a07e404b1618b5299584120d6836a0db8176186861e0ab81160908876027a6f21638e1201298ea7559e967d6a06e848969a7fd444f84c848a82c42af1618a0a2d48e8693f8dba104835a0db8176186859605c82ae0ec9d1271d83da11342af05c9ca2807a0160ab9fcd165c5862d48e72164c016162c16208d458705d861a187858639c8589163c4c23bd458b05c8162731801608d4587104835a186861e05c816207180164b58b1a16b858d09ac0f600e4177186817643689da1e584120daa54649a417709a817668c89da186861e436858a16385927339c7273981c613e8b1e16194ad164c592a60458f73d9f6284aa0c213e947d162c58a9b2861a436826a05d9a32276858e07185932c792c1163c58e1648276736459309d9d0e70984fa0fa9315163c276721458b1868412436836a0db826a05d9a3227681c6162926a090a50a67c842e4b4858e09d9d3a3479d45163e0fa6ee9cda7d2a0d68428a5e0fb8629162c61a276826a05d84120db81c6436836a0f2858a163926a0f2824294299f210b858613d84fa7309d167429d121308492382458f7358bc2737458b7208bc2722458706f8876062426b47b861a104836a0db82b26d98b020e4965e4368156182926a090842a94299f209a8e3610b8e91) (ReplayFast.packedGroup 6 0x35481ea49d404b01e805a0048b0e003841238e81c602292d649a804a3a480f24aa92da08d8d622db906a37e40f3186833a0d7a461012c08a0038002187804a01e801200d805a61d875e1d98e7a49a80da924986298c88ea07b40dba688189022c012003807a6fd89aa118861e000804a016987620b8412186822606180c6006808a39e851202a848203689220ca92760418379036c87a974a95d02ac46220fa492618a632a5781e2247408b003807a03c8e9101ec00e1878002012805a61d882e00480361d787661868dba05b808a01e825a21c80c607c92760588435022c61e18680020038036012805a00498761d187661d78e8639c8daa36e8b42022816e20b80aa031807902ace72003861e000804a016987620b80360048412041811e0059af29448bfe0368379022c16e61d882e255841223e926a49380c602280aa07f81360a6887a23089223aca51104dc93205b82829cf837a0778312126408b006808a9298475031c22613f8229016c04a016801601ece72000861e186858a048859a054405b004800e11887e2000861e0128036071805a062894601ea04e2f4838e1448d428b88d3a8b78aea1fe865e031880a4f340c7251a8520318cd501edbf62b981a61c29461016c80a15d404b3e9801100dc012003800218780363e9805900dc00e0048b5239c80e636e8daa36fa6561048002186861e012803620a807a12081367ef924e0a0a8fe49d8162248413724e87b60a540d31479ccd01ec61e186800200380122d48dbe39c80e601280361f88dba034403701e803661d404b436804901ed15a104895619da54a24e8aee2d3a7be97c8079039dc2e93f40d33e9a6564568b52104987620a895601e926a985811223ca5ee090832a248837a12a86c2417407b49aa616044a5ee10a832a1a49bf20de405b75582f1012d15a104815a2bc9b5283fa0ea6fc8a0660486e60449269004c61e00084a618690da004403f0fb80d1004c03e004861e00084a605698d2003841249a804a016894e01e882e044842a145407b2c0881204d405b003861e00084a6056801200f926a01281c6104861a4b58b1a14c805a20b807a039858a2c08e35039c89e22f80fa41287dd01edede74383be84a405b187800212998d218681129428516245875a38d98ea2ae8e91012c832604a616412403f000861e47b84a5004c61e00084a647b861e00084a605698f200382a6160878e2518189003c002186861e1018c223048c2a30c83ae00390da4a9400f5d083c60a9834e00387d654f80120c7803e7b7853e0fd90da4aa40137b49d5a0049ebd00fc31e0f29c5e71380131e88231003c3c65d0834e0d59b1696883ca6da4003000840609a40031878176104836a003800200483266ec4013187861a05d8412012871e00380120da835a000803e288832e0169b826e59b860f284fa6c780e601e861e05d84120da861a012800e000835a00f805a6e59b866e083ca6c780960faa5520cf40e7117849257e9b9d016c71e004836a0d6803e288832e0169bd66f183ba13e83d26c982fe3cb8f76153845e2aa95fa2639bde127846e6d58ef66ea405b00f8a220ed817e6fa403f6de9b720ed9b6d000c61e1868176104804a1c7800e004835a0cb803e01683b60ec80e60579f7672180025cc9f85000e42a1d8845e7e380023b58f76158854e34784f27e784c67ce415f0ec83b61c780b606782160f4822e057845e1249d2257ea1b5085c2aa863419f02da42a117822e06780027318762865419f2888ece3b5897a3dd830615884ee13d8d1e822843286840e70ed9f4a085a0d5016c03e187861a05d8412012871e00380120d6805a830a0b27cf83ba0f49cce99e839682d8f361d8900a465a0b9016c00e187817600f861a104804a1c780120d6836a0db832e0399f620ee9c7201697327d5405b18784120d6800e7d88176186804a1c780121d8805a7d640e71c780b60aa80e690a845e0679cc684a876209da121039e14284783ba13e83d206784662bf845e3cb95fa3dda14a347855d00fc61e1868176104804a1c7800e004835a0cb803e7f29f167fb80b606784661178f2a90a8fae7849ff100fc00e05d861e1868412012871e004835a00f9fde7c483ca72680e60169fd5039dfce1d89fd299e925a0fa9fe25b49d6900fc00e05d861e1868412012871e004832e03980b600f9cc68068276804876280382ab1a8a22909dd19605ee66a00040e70038176187861a104804a1c780120d6832e7ca83ca71a97327c787627c8805b2f781c500fca2202d84fa9c2819e3ca845e12384923eba42a7849de267ca025004c35a0da836e0cb803e004805a7fe9f267f6843a02580e603483ea9549d71039c45e12495fa80d405b016a16282f9f5e0ee84fa02d83d273c82fa03480963ca8f2e1178fae3dda42a0ba95fa157a13e271a16a0198c6e192405b0ed843a83e9f960f480d2117849257ea1cd004dc0e6f483b66e4400f104836a0db81761878a0a00380126f49b92))) (q (q (ReplayFast.packedGroup 6 0x3287e503fd24220e802a31d88aa22b9a5265d9a7e6909a8a284a7221009aca627853667686a213d94a9031c83a00a8c76036402b00a8f16031402b031883a94388a6224802a0db836a1bb881e10540c30489a920ee98ed00ac0c690a813200a8d8620e8a1621088a622a8892185991a0db8002101824e61f80c203f8cc201a8d966bf406b64783ca6bd402b00a813201a402b04588a6224802a1bb80c6285991900ac02a20e80c6285884222a88ae22486c604a8cd233084da3559b4e043412b20e80c694386c61d7892e22ba38a01a84da88d810f000928101ae42a031402b043811622a8892354812a24b890e37880c620ea50e28588a622a88ae2248f1601a800a646835a09386ee14e8122207802a08e406b031883a943892a243806a1e3881e0588415045c83a03188a62248616045412b229883a224861603141170319242273410f043a87a13080c622b8f169f38116031883a24b88a624388921858de1045c83a06294e9043c0c624b883a22988aa22b890e224811690a8f1640f861604d835a3789a6e6938b6214d810e67a41170459a520318a1690a83ca04d991a09398e5045c92e2438b0e37880c628588a622a88ae224a42a3c5903e04d991a0d6824e1bb853603983ca0888002a6740e764798e264280e6635410f13d97bd039c4f634797bd033c8aa2248d5269f9a9e6949a8a63b99da1ce8d1e0d09655031c0ce03984c213688a622481361baa0f622488a603380e613684c204d86ea0da88aa3548132031811604383ca0ee9a7e6a79a526a2800a1ce8d1e27696560d099d9043c0ce03984da130813604381326a4812a04889da002413727f83d504ac0ce0399a6e1309a4e67a84f622a88ae14d84da22988921ba8d522d89ada0da856658e411703380e6136892e2438132378810e13080c622a88ae64798ee63898e663f99120488d9600289da14d98d613d81be5eca45a1cb97be6408d1e30b9909039c0e604588ae88d802d048c3b60ec9911045c0ce22b80e688d81320318529039d186039810f0318171039c0e6041c83a07340e722488a604186ea27f86e203380c630b811603980c6033889222981061ba89fe1b88c2e04c810e65d411704c9976647810f036a0fe0ec8009041e0f6033813203641036449a9209e998103cd8ee365991d036c83a03681ce65d8b660f280e7633884e63f40db661991e09e9a9d034d8ce647848663840cf229889248c94061ba40c7031881e24a88a624388920338792418a0f61ba40cf49080c620788a622486ea0da8411031c8a622486e20dc86dd02ac42a0b58096029809e0b380aa03180ce661826e64740cf20e81ce033884e09b98fd033c8aa2249972003836e6628d4625c9299031c83a21088aa22488863338e860db8d5502ac8924aea5024a0408b084812901ec0d20ec8545016c00e02b804683d827d010c01206581ae00fc39a0a140373e9804200f8036003840683d852e012c02e011404300f803605c83ae309987618889620ea403f00d840600c85c100dc036005915a9b980422d48172003827e28280f683d847a0dba1ca49aa50a09098ea22299f27a5883241992d100dc0162d48e3a00d8a0a93f803e8ea889e231a0f6094926900fc0362d480f638e801683d836e49aa50a222851900dc04202b80162d48172012a4fe00d805a071803e2f5838e61d93ee38e926a94288321048502146405b38ea3aa49a88c60108412a3f88320bc404b05c804238ea6562d489f2280838e00fa36610389221209356398935900fc17201080ae0718bce03980370f783b20e99c5d00bc59a49f402b00382c60ff402300592b9004c4ea1438285003c00e9ea800e004805600aa6ed004c61e1868002003801205c802200b8592142402f1c28c2210687d2a148a3e17140231868cb200e40130038002186861e0048e7e32c8e7a10491d205c962218ba7aa00881c600b829a08a887a228821a0249256247867e33281f500bc31605c91d2256926a0fe84d2156816a1da882ea6ca1ea0448d7a35f847e63a40231868002003801239f8cb239e862e4748e3a2c389aa6fd81a60088e36357893e2ba804e0a5a49213a8922070926a09281ce4b589024b4402305c88c638184260a68935004c61a00380121b290da0e74013045861e186800e00e91d2134862e08a81722538002162850a1de8dba036400f004800e1048002186861e00d804a058808a26a9bf601e803e49a802e0068022043832a0de8aba3a480aa016407b6fd89aa118a6160448079022c04a00d801236ea2e6062407b942832a0de980e2ae847e98f8e9100fc012187861a000800e00d804a00b83a249a82266fd89aa11884120cb80c6014822a12c81a604080ce0a4837a49f893e2ae847e3a487b21169c42016a632117859a048a04e0838572151803e7c5405b10d892249d402f49a895e6fd8462104802e0078266875847222888ae230832a0168aea06d874e1b883761b7405b23188a28b88b4a924837a0b98436) (ReplayFast.packedGroup 6 0x855a1421e2940a1cca21e4f940bb00ca15627e80ba00c9da21e88b5e6a49a960149f620d8828a03540d32758a1e2f483521a9a11502ec34a83040a3777805302e83f23b9404300c8c2a0d9403f00380320d9401b00c99c20e99aa5004c032004801a00f92ba102804230a8c32110855a4a0821a11580fe1a98209010c032004803e375814a0bb80ad00fc032036801b00c84a60e4803200484a6055814e0989281004c032004800e375803200382be02b84a60e4815663c801a9d8802d006c03200382be15580ad004e7aa00c800e052801230b8962156401300c80129ea84420038dd605280ae0068d163639421006c03214940130288e8e4a0803200f801200680a23a3840a024804205b88f610b80fa942805201780d100fc03200f801a02884e23a3928210b825e04a403f00c803e0378012006842e0979129037c0320a1928200387a60af403f00c803d028cd4a006cc2a00c801a2aca7a6037a23e2198cf624880a1037c0322ac801a9e9801202480de04080320108012028aa16080410300c84e2040a8ba04accea996410300c80429fd8011037c032004809f01095da9fd401b00c8a9a2ac8c2e00682a630a89620af401b0b8809e006404b050801f81183ca72e401b27f83720ac836e0b8a31a006801e04a8c2a128a3a20e49afa040804a037801618140df00c904e00580dd012c032012412b00c836e8c684e627f813a04a9a6a0588131050c3b20ed9d4904ec36e8c689fe23b841e003a3263538cea0e140cf0059521031dc1286ea1d27529fa203180cd00cc03216daa02170403300c81b104dc356874405f020813a01741330db841d04ac98e2678ac5048c75e0ab4117134819a954a761043c4c2a0440cf27480cd042c0661a880b63c9a995041cb3e00d40cf1a88a220338a75040db4e0dc84e9038c54203883b60f09e7103fe5ba15483c20e99b95028c0420288285037c60203740f327080ad039e1120f29ce1038e60615040df0f99cc5036c14292f8011034c13e098407b01ea0a1033c6a24118eda58940cb24d8fd9031c0c68768d1e87440c73488d1a87340c30038621017c0be0144033054805e0b7801600c81c9017c01605892b900cc02200c805e8ef403300c80362cf8e52071403338e8032117850602accba062403300c806b1e9828500cc0323948406071405f062805e0428e4639481c612d8245017cdea005830d00ac0164384003041805e282a0f600081329b680aa0ba4003017a0f601a8a0a03080966fe924210080ca0318002101a55222488aa3559aca282883a00a8c7624a88a61f480ce0a780e22ec40cf24b884220e88a622a8a4e38984d60518cc207940cb282802a24a88a61db844a309a9ba12b40c701780c2025a0f601a9aca24c88ae9548735030c06a01780c200082223e9800a0ec827263340c301a805e83d9aca4a0406b017809e83d883a211842a07e405f20e8846017806a017883a00a8c7603180ca13180da031883a00a8c7601780ca131997603082b202583b60378009032cd3601740c7017813234d40c3017883a00a8c7621180c22d984c689640c320e884601ac09e1308205017c05e69b9a4e01a82de0c0846e67c9af501ac05e69380ca6a480c2002810227699ea69b883a00a8c766b0862667c806a2798c4213d91ee63c9aee6548a260fc80ba0c28ad66d9405f032805e0d689da00280c20b790cea8283ba034405f20e884622b8892031809e03380e604c805d039c0ce03188aa22b853624a890e20e802a31d80ca1e4893224b80fe043811667c84f637880e60f29a7e6a7989e1ce846e5ea97b25c486a204d82f5039c83a00a8c7663f80f25ec863e5eb40cf03188aa22b853624a890e20e802a31d80ca1e4892e22488020daa6fa37883720458452033806a0f28d9603940c70328122200836a0318a129e0412324a890e20e802a31d80ca1e49aca22a88ae14d883a00a8c7604881320b7940604a9a5e63998960569a6504ac12a059815e638416711a84f665a415f20e802a31d9a466249a4a056c73a1a894f104ac83a00a8c7604a815a11a9ed6691415b20e802a31d997a65f987a1ce86a25ea412b20e802a31d9ed663f41236b288aa22b853603f810e04584f620e802a31d94ae7b5816663f411763983ca694410f69083ca63840ff67683ca63540cb490883a00a8c7624b88aa2438892043800a032882267c8de235480fe0ed9a5269f9a8a6a78d1e0458382048812a62786a299e96520d699d904ac02a2089a524909a8a04888aa22499f2354836a15f41230d5834262788966764117043800a0ed9a524909a8a347883a00a8c7669f97e65fe86a21a58d8a6279a826a9836a003a25503fc8aa2249242354892e2438de2043800a20e9a4e2d89a926bd856e5fe8d8e5f280026bf40cb043800a490809620e802a31d81166b280ca6b09a4e2d99ada631a96e1a880fe15b94c1032c0ca0ed80fd045e7221399231043c0960ac80df276814296f98f2262991a03740cb)) (q (ReplayFast.packedGroup 5 0x74f40270afa7aa052400700c800685c8c120d9400700180260d6808d001c0327d8808e00c803e6f5802a8558042009836e858a1ee1a9805e7688b82014896e0018345017c03200aa15600f9bd6009836e85886a60179cf645598f27ff405f00c802600f9bd600aa1560dba1ee85881d285080a6954403f01080260da803e03340430cb808d009c02600ac03e00ca64a0d9402700c802a7b3a0c2009834e0cca16241f9f61009c02663c8029009c0327b38062789807610f802a0109bd683080268558b5e129808201781a201ba16290889d62879efa0a18f1a3c884ea3bc900a29c868e1a5a142283866e21281d5018c032018a1620109bd601bc03e76b406300c802a0109bd683080268559ece29489d62878bd201b8f224028a6e29c8126018a17501bc0327b382ca01ba99a73d402700c80be7b3845e81c84960099e2602181ae0f3805e129406300c868e1a5857a850404300a804263c80327b3802a41f9f620cd80627ff83da9c58f323b69d89010c0327b3a1562d7a16290889d628783521a9817a29c402b00c8b5e0109bd600f802a0209da210280720cb835e0dda1569089f622e08ae21b29ffd01cc0320109bd600a9da27b3803e05ca9b2102871e850832e0d7a0c201f89ee7d8a7022098f2a117849681c8fae789a0662129695010c03200a9da27b380b2018803e102962205c832e1c78072010a9b285882aa850404300c832e0d89f629c08f2a3c48fae78880428509e2627b969602482ca212917101cc0327688b5e855a8521e893b1010c0320cb8362788a0c27d8a142125968100ac0327689ece129804200a803e00c8c2ea229f620fc931d00ac0327b3a162060803200aa1428588a1e7b389d673d80726f586a2a368ede402803e2c48a7101cc0720d7808f00f840901cc0322d79f629c08f36402803e99280328309ece85889d685e85222be818d00ac0327b3a1622759cf601b812e830834e01c9bd602c802a0289e2602e80ea1a3808e15ea17502ec0327b3a0c20d39cf601b82a23b38ed23a98f120689efa1178ec665540a30d3806e1258a8e7be408f00ca162830834e2a390a901cc0328309ece02386c689e9f622098496655857a789404300c82ba7689cf604b8b5e85587a20109bd6028a1629088072850808e830834e0149f620d7828e4be40a300c80426f59da273da15604b9b0e0289f61010c032768a1561e89cf604b8b5e034a16203589fa02e868e010a32e7d8833601440d700c9cf6) (ReplayFast.packedGroup 4 0x6648ca21de821e13aa22e027400b00c801625380060038d6e3768c92004a53e1db8cb217ca3661828056588926a03284d69bb845a22b800a088805e104a8fe0e999ae0c69995004c032001800e005894e129827e2cf8b420048d6e32c85f232d8dda324807a49a92d21048d220e3808a0dda50a8ea401300c84a62cf8006003827e005845e0e28445001c41600c8b3e0c584a62ef8016182894e1c78d86018814a30c8c1230a80e2110806600189ca2b68b264148ec200492ba1028da6014832e87a8752232a3ae04640671669389018c0320c8a82603c405f1c29ad5006c01a00240170058021014c95e87a8099010c59a4d140170a1800e00c805209f804225385a600581626aa9aa608fa1f6032405300c87a5010c032003806a052403f23c811219e847e1ba402b06a81fa32ea4b5007c02a00f89da007403f039803e13383ca04d9c1100fc03e0f29c1286ea1d27e880c601986a202d96369be80ee1319e3e3b3897682a402b0cb836e0d6802a039803e0f29c1286ea1d27e880c601986a202d99f203b9e3e3b38976042a0aa13b843100fdd2e7529d3e6cf9c9227786a201980b6288a98900ac0361c78fa600c819280a9f2e00a80b60aa402b80e83b2))))) (q (q (ReplayFast.packedGroup 3 0x2b803a38e8dd616980aa0a1400700d8b326d98005004c0322539692002c03200180c203d836a003894e0028d6e17c8dda13682b5002c03200180c203d836e10182d200382c60d6836a0b382b2253802e21d8242942811e04384da0768d2a37589925fa8eb613281221838b3200f8a4e045a762974a52d001c03225380160018012002a826612816200c9622030891e18381169fd400b00c801611780060038012014800a111814a006802a8cd818900ac032030860a25380563248dae3f6a1ea00a84de108a0d206e402b0248029015c032003894e08784ba49a405300c894e) (ReplayFast.packedGroup 2 0x64585160b382d2101836a0db82c60079e5200e401300c80060068025001c00e3e9803200680061699aa66aa80461178036016a3ae83d877e005813e87a86920138c46095a305001c03a003800600c80362d081060b18012010401b00c80ae00e801a00d8b3216982866d98009006c032)) (q (ReplayFast.packedGroup 1 0x22003803200480060068002005809605c803a0029715005c0320129719000c032004a7aa597860a0df8002001801a) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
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
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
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
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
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
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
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
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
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
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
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
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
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
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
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
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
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
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2643:=zu 51 0 [49,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3341:=m.conC 6 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3527:=zb 21 0 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3542:=zb 22 4 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3587:=zb 27 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3608:=zb 30 1 (by decide)
  have Z3610:=zb 30 3 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3663:=zb 36 1 (by decide)
  have Z3665:=zb 36 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3690:=zb 39 1 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  intro h14 h16 h22 h48 h72 h78 h87 h88 h92 h93 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u15 := (R u48 (R u16 (R u14 (zu 15 0 [14,13,47] (by decide)) 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 (zu 15 0 [13,11,47] (by decide)) 14) 16) 48)
  have u8 := (R u48 (R u16 (R u14 (zu 15 0 [13,7,47] (by decide)) 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 (zu 15 0 [13,31,47] (by decide)) 14) 16) 48)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u46 := (R u48 (R u45 (R u14 (zu 45 0 [44,47,13] (by decide)) 14) 45) 48)
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32975 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 44 0 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R Z1171 u24 24),(R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2061,(R (zp true [28,61,62] [] 0 0 (by decide)) u93 93),Z2061,Z2061⟩,⟨Z2868,(zp false [3,39,54] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨Z177,(R (R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72) u93 93),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z177⟩,⟨Z1369,(R (zp true [11,55,59] [] 0 0 (by decide)) u12 12),Z1369,Z1369⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,39] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,30,33] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z509,(zp true [25,26] [16] 1 0 (by decide)),Z509,Z509⟩,⟨(R Z1621 u93 93),(R (zp true [14,55,59] [] 0 0 (by decide)) u15 15),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk113.1.2.2.2.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨(R Z3237 u47 47),(zp false [9,24,63] [] 0 0 (by decide)),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z959,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72),Z959,Z959⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [53,63] [46] 0 1 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3455,(zp false [17,53,57] [] 0 0 (by decide)),Z3455,Z3455⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 51 3 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1284,(R (R (R (zp true [11,14,31] [] 0 0 (by decide)) u12 12) u15 15) u32 32),Z1284,Z1284⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [35,37,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk49.2.2.2.1.1,(zp false [5,17,24] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [29,33,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1417,(R (R (zp true [14,22,35] [] 0 0 (by decide)) u15 15) u87 87),Z1417,Z1417⟩,⟨(R u109 Z2328 109),(zp false [6,29] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3095,(zp false [5,53,54] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [31,61] [32] 0 1 (by decide)) u32 32),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1754,(R (zp true [19,28,55] [] 0 0 (by decide)) u93 93),Z1754,Z1754⟩,⟨bk113.2.1.1.1.2.2,(zp false [24,29] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3266,(zp false [9,57,63] [] 0 0 (by decide)),Z3266,Z3266⟩⟩,⟨⟨Z998,(R (R (zp true [7,25,26] [] 0 0 (by decide)) u8 8) u72 72),Z998,Z998⟩,⟨(R Z1969 u46 46),(R (zp true [25,31,59] [] 0 0 (by decide)) u32 32),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2777,(zp false [3,6,20] [] 0 0 (by decide)),Z2777,Z2777⟩,⟨Z3527,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 2 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1316,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u12 12) u87 87),Z1316,Z1316⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,18] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2973,(zp false [5,18,51] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨(R Z323 u8 8),(R (zp true [14,19] [16] 1 0 (by decide)) u15 15),(zp false [29,54,63] [] 0 0 (by decide)),(R Z323 u8 8)⟩,⟨Z1490,(R (zp true [14,26,35] [] 0 0 (by decide)) u15 15),Z1490,Z1490⟩,⟨(R u49 Z2505 49),(zp false [9,53] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3153 u93 93),(zp false [6,24,54] [] 0 0 (by decide)),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z761,(R (R (R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u12 12) u32 32) u72 72),Z761,Z761⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [22,25,35] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2659,(zp false [29,39] [40] 1 0 (by decide)),Z2659,Z2659⟩,⟨Z3301,(zp false [17,24,29] [] 0 0 (by decide)),Z3301,Z3301⟩⟩,⟨⟨(R u22 Z1044 22),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1990,(zp true [25,55,62] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2810,(zp false [3,20,29] [] 0 0 (by decide)),Z2810,Z2810⟩,⟨Z3589,(zp false [18,33,39] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 6 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.1⟩,⟨Z1341,(R (R (zp true [11,28,35] [] 0 0 (by decide)) u12 12) u93 93),Z1341,Z1341⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2993,(zp false [5,24,30] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨Z459,(R (zp true [14,61] [32] 0 1 (by decide)) u15 15),(zp false [39,51,57] [] 0 0 (by decide)),Z459⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (zp true [14,31,38] [] 0 0 (by decide)) u15 15) u32 32),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2521 113),(zp false [17,63] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3201,(zp false [9,17,39] [] 0 0 (by decide)),Z3201,Z3201⟩⟩,⟨⟨Z883,(R (R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u15 15) u72 72),Z883,Z883⟩,⟨Z1875,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u93 93),Z1875,Z1875⟩,⟨Z2676,(zp false [33,53] [40] 1 0 (by decide)),Z2676,Z2676⟩,⟨Z3328,(zp false [17,29,33] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R u22 Z1113 22),(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u32 32) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2035,(zp true [26,59,62] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2841,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),Z2841,Z2841⟩,⟨Z3654,(zp false [20,24,57] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 47 1 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R u88 (R (R (R Z1250 u72 72) u86 86) u87 87) 88),(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),(R u88 (R (R (R Z1250 u72 72) u86 86) u87 87) 88),(R u88 (R (R (R Z1250 u72 72) u86 86) u87 87) 88)⟩,⟨Z2076,(R (zp true [31,38,59] [] 0 0 (by decide)) u32 32),Z2076,Z2076⟩,⟨(R u88 Z2875 88),(zp false [3,53,63] [] 0 0 (by decide)),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z187,(R (R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u32 32) u72 72),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z187⟩,⟨Z1383,(R (zp true [11,59,62] [] 0 0 (by decide)) u12 12),Z1383,Z1383⟩,⟨bk109.1.2.2.2.1,(zp false [5,53] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3052,(zp false [5,30,54] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u88 Z1653 88),(R (zp true [14,59,62] [] 0 0 (by decide)) u15 15),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3246,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3246,Z3246⟩⟩,⟨⟨Z971,(R (R (R (zp true [7,22,25] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z971,Z971⟩,⟨bk109.1.1.2.1.2,(zp true [25,26,37] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u22 Z2747 22),(zp false [3,5,9] [] 0 0 (by decide)),(R u22 Z2747 22),(R u22 Z2747 22)⟩,⟨Z3489,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 53 2 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R u65 Z34 65)⟩,⟨Z1304,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u12 12) u15 15),Z1304,Z1304⟩,⟨(R Z2176 u46 46),(zp true [37,59,62] [] 0 0 (by decide)),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨bk113.2.2.2.2.2.2,(zp false [5,17,39] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [11,14] [32] 0 1 (by decide)) u12 12) u15 15),(zp false [29,39,51] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨(R Z1435 u32 32),(R (R (zp true [14,22,59] [] 0 0 (by decide)) u15 15) u87 87),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [6,53] [40] 1 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3102 u92 92),(zp false [5,57,63] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [41,62] [32] 0 1 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1769,(zp true [19,35,59] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨Z2628,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z2628,Z2628⟩,⟨(R u48 Z3272 48),(zp false [17,20,24] [] 0 0 (by decide)),(R u48 Z3272 48),(R u48 Z3272 48)⟩⟩,⟨⟨Z1005,(R (R (zp true [7,25,41] [] 0 0 (by decide)) u8 8) u72 72),Z1005,Z1005⟩,⟨Z1976,(zp true [25,35,55] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨(R Z2784 u86 86),(zp false [3,6,54] [] 0 0 (by decide)),(R Z2784 u86 86),(R Z2784 u86 86)⟩,⟨Z3542,(zp false [18,29,30] [] 0 0 (by decide)),Z3542,Z3542⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 8 (by decide)),(zp false [24,30,63] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1320,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u12 12) u32 32),Z1320,Z1320⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,24] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2979,(zp false [5,18,63] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨(R Z348 u72 72),(R (zp true [14,26] [16] 1 0 (by decide)) u15 15),(zp false [30,33,57] [] 0 0 (by decide)),(R Z348 u72 72)⟩,⟨(R u14 Z1525 14),(R (zp true [14,26,59] [] 0 0 (by decide)) u15 15),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3173,(zp false [6,29,30] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u12 12) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1840,(R (zp true [22,25,59] [] 0 0 (by decide)) u87 87),Z1840,Z1840⟩,⟨Z2663,(zp false [29,53] [40] 1 0 (by decide)),Z2663,Z2663⟩,⟨(R Z3311 u112 112),(zp false [17,24,53] [] 0 0 (by decide)),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1994,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z1994,Z1994⟩,⟨Z2818,(zp false [3,20,51] [] 0 0 (by decide)),Z2818,Z2818⟩,⟨Z3595,(zp false [18,39,57] [] 0 0 (by decide)),Z3595,Z3595⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 62 4 (by decide)),(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.2.1⟩,⟨Z1351,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u12 12) u93 93),Z1351,Z1351⟩,⟨(R u48 bk43.2.1.2.1.2.2 48),(zp false [5,17] [46] 0 1 (by decide)),(R u48 bk43.2.1.2.1.2.2 48),(R u48 bk43.2.1.2.1.2.2 48)⟩,⟨Z2997,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u14 Z478 14),(R (zp true [22,25] [32] 0 1 (by decide)) u87 87),(zp false [51,53,63] [] 0 0 (by decide)),(R u14 Z478 14)⟩,⟨Z1585,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u15 15) u32 32),Z1585,Z1585⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3205,(zp false [9,18,29] [] 0 0 (by decide)),Z3205,Z3205⟩⟩,⟨⟨Z924,(R (R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u15 15) u72 72),Z924,Z924⟩,⟨Z1880,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u87 87),Z1880,Z1880⟩,⟨Z2680,(zp false [39,54] [46] 0 1 (by decide)),Z2680,Z2680⟩,⟨Z3352,(zp false [17,29,54] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨Z1159,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),Z1159,Z1159⟩,⟨Z2044,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u93 93),Z2044,Z2044⟩,⟨Z2846,(zp false [3,29,51] [] 0 0 (by decide)),Z2846,Z2846⟩,⟨Z3677,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 10 (by decide)),(zp false [20,30,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1254,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u72 72),Z1254,Z1254⟩,⟨(R (R Z2097 u72 72) u112 112),(R (zp true [31,41,61] [] 0 0 (by decide)) u32 32),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R u88 Z2881 88),(zp false [5,6,30] [] 0 0 (by decide)),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z192 u72 72),(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [29,30,39] [] 0 0 (by decide)),(R Z192 u72 72)⟩,⟨Z1403,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u15 15) u32 32),Z1403,Z1403⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,63] [40] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3070,(zp false [5,33,53] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [26,59] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R Z1674 u80 80) u92 92),(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,51] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3255,(zp false [9,29,51] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨(R Z985 u87 87),(R (R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1944,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z1944,Z1944⟩,⟨(R u22 Z2754 22),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3496,(zp false [18,20,39] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 3 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.2⟩,⟨Z1308,(R (zp true [11,19,41] [] 0 0 (by decide)) u12 12),Z1308,Z1308⟩,⟨Z2202,(zp true [55,59,61] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2956,(zp false [5,17,57] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z247,(R (R (zp true [11,31] [32] 0 1 (by decide)) u12 12) u32 32),(zp false [29,51,53] [] 0 0 (by decide)),Z247⟩,⟨(R (R Z1439 u12 12) u32 32),(R (zp true [14,25,35] [] 0 0 (by decide)) u15 15),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u48 (R u16 Z2455 16) 48),(zp false [9,17] [40] 1 0 (by decide)),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨bk45.2.2.2.2.1.1,(zp false [6,18,29] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [59,62] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1778,(zp true [19,41,59] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2646,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),Z2646,Z2646⟩,⟨(R u48 Z3281 48),(zp false [17,20,33] [] 0 0 (by decide)),(R u48 Z3281 48),(R u48 Z3281 48)⟩⟩,⟨⟨(R u88 Z1022 88),(R (R (zp true [7,25,62] [] 0 0 (by decide)) u8 8) u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1982,(zp true [25,37,55] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2790,(zp false [3,17,29] [] 0 0 (by decide)),Z2790,Z2790⟩,⟨Z3569,(zp false [18,29,53] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 61 0 (by decide)),(zp false [24,51,63] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1324,(R (R (zp true [11,26,28] [] 0 0 (by decide)) u12 12) u93 93),Z1324,Z1324⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,29] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2985,(zp false [5,20,30] [] 0 0 (by decide)),Z2985,Z2985⟩⟩,⟨⟨Z406,(R (R (zp true [14,31] [16] 1 0 (by decide)) u15 15) u32 32),(zp false [30,53,57] [] 0 0 (by decide)),Z406⟩,⟨(R u14 Z1529 14),(R (R (zp true [14,28,35] [] 0 0 (by decide)) u15 15) u93 93),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R Z3182 u46 46),(zp false [6,29,53] [] 0 0 (by decide)),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u12 12) u72 72),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1853,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z1853,Z1853⟩,⟨Z2668,(zp false [29,57] [46] 0 1 (by decide)),Z2668,Z2668⟩,⟨(R Z3316 u112 112),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2006,(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),Z2006,Z2006⟩,⟨Z2830,(zp false [3,20,63] [] 0 0 (by decide)),Z2830,Z2830⟩,⟨Z3613,(zp false [18,53,63] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,(R (R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u15 15) u72 72),(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),Z141⟩,⟨(R Z1355 u92 92),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u12 12) u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,24] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z495,(R (R (zp true [22,31] [32] 0 0 (by decide)) u32 32) u87 87),Z495,Z495⟩,⟨(R Z1594 u32 32),(R (zp true [14,37,55] [] 0 0 (by decide)) u15 15),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,51] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3209,(zp false [9,20,33] [] 0 0 (by decide)),Z3209,Z3209⟩⟩,⟨⟨(R Z932 u86 86),(R (R (zp true [7,19,25] [] 0 0 (by decide)) u8 8) u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1885,(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),Z1885,Z1885⟩,⟨bk49.2.2.1.2.1,(zp false [51,54] [46] 0 1 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3382,(zp false [17,30,63] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨Z1163,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),Z1163,Z1163⟩,⟨Z2049,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),Z2049,Z2049⟩,⟨Z2854,(zp false [3,29,63] [] 0 0 (by decide)),Z2854,Z2854⟩,⟨Z3690,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 48 5 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1275,(R (R (R (zp true [11,14,22] [] 0 0 (by decide)) u12 12) u15 15) u87 87),Z1275,Z1275⟩,⟨(R (R Z2101 u72 72) u112 112),(R (zp true [31,59,61] [] 0 0 (by decide)) u32 32),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u88 Z2886 88),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [7,55] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [29,30,57] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R Z1409 u92 92),(R (R (zp true [14,22,25] [] 0 0 (by decide)) u15 15) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3077,(zp false [5,39,53] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,25,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3262,(zp false [9,29,63] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨Z991,(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z991,Z991⟩,⟨Z1956,(R (zp true [25,28,55] [] 0 0 (by decide)) u93 93),Z1956,Z1956⟩,⟨Z2768,(zp false [3,5,39] [] 0 0 (by decide)),Z2768,Z2768⟩,⟨Z3505,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 9 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1312,(R (R (R (zp true [11,22,31] [] 0 0 (by decide)) u12 12) u32 32) u87 87),Z1312,Z1312⟩,⟨Z2206,(zp false [3,5] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨Z2965,(zp false [5,18,29] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (zp true [11,59] [16] 1 0 (by decide)) u12 12),(zp false [29,53,54] [] 0 0 (by decide)),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1477,(R (zp true [14,25,61] [] 0 0 (by decide)) u15 15),Z1477,Z1477⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [6,20,51] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (R (R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u12 12) u72 72) u87 87),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1782,(zp true [19,59,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2651,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z2651,Z2651⟩,⟨Z3294,(zp false [17,20,54] [] 0 0 (by decide)),Z3294,Z3294⟩⟩,⟨⟨Z1031,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),Z1031,Z1031⟩,⟨Z1986,(zp true [25,41,55] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2797,(zp false [3,18,29] [] 0 0 (by decide)),Z2797,Z2797⟩,⟨Z3582,(zp false [18,30,39] [] 0 0 (by decide)),Z3582,Z3582⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 61 3 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.2.2⟩,⟨Z1330,(R (zp true [11,26,41] [] 0 0 (by decide)) u12 12),Z1330,Z1330⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,33] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2989,(zp false [5,20,53] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(R (zp true [14,55] [16] 1 0 (by decide)) u15 15),(zp false [33,39,63] [] 0 0 (by decide)),bk65.2.2.2.1.2.2⟩,⟨Z1558,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u15 15) u93 93),Z1558,Z1558⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3191,(zp false [9,17,20] [] 0 0 (by decide)),Z3191,Z3191⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u15 15) u72 72),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1866,(R (R (zp true [22,28,38] [] 0 0 (by decide)) u87 87) u93 93),Z1866,Z1866⟩,⟨Z2672,(zp false [30,53] [46] 0 1 (by decide)),Z2672,Z2672⟩,⟨Z3320,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u22 Z1103 22),(R (R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u32 32) u72 72),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R Z2021 u47 47),(zp true [26,37,61] [] 0 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2837 u87 87),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨Z3635,(zp false [20,24,30] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R (zp true [7,25] [16] 1 0 (by decide)) u8 8) u72 72),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),(R (R Z166 u8 8) u12 12)⟩,⟨Z1361,(R (zp true [11,35,37] [] 0 0 (by decide)) u12 12),Z1361,Z1361⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,29] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [5,29,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z505,(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),Z505,Z505⟩,⟨Z1608,(R (zp true [14,38,62] [] 0 0 (by decide)) u15 15),Z1608,Z1608⟩,⟨bk113.1.2.2.1.1,(zp false [18,54] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨(R Z3232 u47 47),(zp false [9,24,30] [] 0 0 (by decide)),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨Z941,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),Z941,Z941⟩,⟨Z1889,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1889,Z1889⟩,⟨bk113.2.2.1.1.1,(zp false [53,54] [46] 0 1 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3417,(zp false [17,51,53] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z1167,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72),Z1167,Z1167⟩,⟨(R u48 Z2054 48),(R (zp true [28,55,61] [] 0 0 (by decide)) u93 93),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R Z2864 u24 24),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2864 u24 24),(R Z2864 u24 24)⟩,⟨Z3713,(zp false [20,29,33] [] 0 0 (by decide)),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 44 1 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R u88 Z1245 88),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u72 72),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u48 Z2063 48),(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z2869,(zp false [3,39,57] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z181,(R (R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72) u93 93),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z181⟩,⟨Z1371,(R (zp true [11,55,61] [] 0 0 (by decide)) u12 12),Z1371,Z1371⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(zp false [5,39] [46] 0 1 (by decide)),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨bk107.2.2.2.2.2.1,(zp false [5,30,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z510 u78 78),(zp true [25,26] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (zp true [14,55,61] [] 0 0 (by decide)) u15 15),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨bk113.1.2.2.2.1,(zp false [20,29] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3238,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z3238,Z3238⟩⟩,⟨⟨Z960,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72),Z960,Z960⟩,⟨Z1913,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z1913,Z1913⟩,⟨bk113.2.1.2.2.2.1,(zp false [54,63] [46] 0 1 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3456,(zp false [17,53,63] [] 0 0 (by decide)),Z3456,Z3456⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 51 4 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1296,(R (R (zp true [11,14,35] [] 0 0 (by decide)) u12 12) u15 15),Z1296,Z1296⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [35,37,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [29,33,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1422,(R (R (zp true [14,22,37] [] 0 0 (by decide)) u15 15) u87 87),Z1422,Z1422⟩,⟨bk109.2.1.2.2.1,(zp false [6,30] [46] 0 1 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3099,(zp false [5,53,57] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [31,62] [32] 0 1 (by decide)) u32 32),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1755,(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),Z1755,Z1755⟩,⟨bk113.2.1.1.2.2.2,(zp false [24,33] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨(R u48 Z3267 48),(zp false [17,18,20] [] 0 0 (by decide)),(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩,⟨⟨Z999,(R (R (R (zp true [7,25,28] [] 0 0 (by decide)) u8 8) u72 72) u93 93),Z999,Z999⟩,⟨Z1972,(R (zp true [25,31,61] [] 0 0 (by decide)) u32 32),Z1972,Z1972⟩,⟨Z2781,(zp false [3,6,29] [] 0 0 (by decide)),Z2781,Z2781⟩,⟨Z3531,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 59 0 (by decide)),(zp false [24,30,39] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1317,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u12 12) u87 87),Z1317,Z1317⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,18] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2975,(zp false [5,18,53] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z341,(R (R (zp true [14,22] [16] 1 0 (by decide)) u15 15) u87 87),(zp false [29,57,63] [] 0 0 (by decide)),Z341⟩,⟨Z1491,(R (zp true [14,26,37] [] 0 0 (by decide)) u15 15),Z1491,Z1491⟩,⟨bk113.1.1.1.2.1,(zp false [9,57] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3158,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z764,(R (R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u12 12) u72 72),Z764,Z764⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [22,25,37] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2660,(zp false [29,39] [46] 0 1 (by decide)),Z2660,Z2660⟩,⟨Z3303,(zp false [17,24,30] [] 0 0 (by decide)),Z3303,Z3303⟩⟩,⟨⟨(R u22 Z1050 22),(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1991,(zp true [25,59,62] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2813,(zp false [3,20,30] [] 0 0 (by decide)),Z2813,Z2813⟩,⟨Z3591,(zp false [18,33,53] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 62 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.1⟩,⟨Z1342,(R (R (zp true [11,28,37] [] 0 0 (by decide)) u12 12) u93 93),Z1342,Z1342⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,53] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2994,(zp false [5,24,53] [] 0 0 (by decide)),Z2994,Z2994⟩⟩,⟨⟨(R u14 Z466 14),(R (zp true [14,62] [32] 0 1 (by decide)) u15 15),(zp false [39,51,63] [] 0 0 (by decide)),(R u14 Z466 14)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R (zp true [14,31,41] [] 0 0 (by decide)) u15 15) u32 32),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨Z2522,(zp false [17,63] [46] 0 1 (by decide)),Z2522,Z2522⟩,⟨Z3202,(zp false [9,17,53] [] 0 0 (by decide)),Z3202,Z3202⟩⟩,⟨⟨(R u22 Z894 22),(R (R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u15 15) u72 72),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1876,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u87 87),Z1876,Z1876⟩,⟨Z2677,(zp false [33,63] [40] 1 0 (by decide)),Z2677,Z2677⟩,⟨Z3333,(zp false [17,29,39] [] 0 0 (by decide)),Z3333,Z3333⟩⟩,⟨⟨(R u22 Z1114 22),(R (R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u32 32) u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2038,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u93 93),Z2038,Z2038⟩,⟨Z2842,(zp false [3,29,30] [] 0 0 (by decide)),Z2842,Z2842⟩,⟨Z3663,(zp false [20,24,63] [] 0 0 (by decide)),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 47 2 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u8 8) u72 72),(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88),(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88)⟩,⟨Z2078,(R (zp true [31,38,62] [] 0 0 (by decide)) u32 32),Z2078,Z2078⟩,⟨(R u88 Z2876 88),(zp false [3,57,63] [] 0 0 (by decide)),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z188 u72 72),(R (R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u32 32) u72 72),(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),(R Z188 u72 72)⟩,⟨Z1385,(R (zp true [11,61,62] [] 0 0 (by decide)) u12 12),Z1385,Z1385⟩,⟨bk109.2.1.1.1.1,(zp false [5,53] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3063,(zp false [5,30,57] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [26,31] [16] 1 0 (by decide)) u32 32),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1655,(R (zp true [14,61,62] [] 0 0 (by decide)) u15 15),Z1655,Z1655⟩,⟨bk113.1.2.1.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3248,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),Z3248,Z3248⟩⟩,⟨⟨Z982,(R (R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z982,Z982⟩,⟨bk109.1.1.2.2.2.2,(zp true [25,26,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2748,(zp false [3,5,17] [] 0 0 (by decide)),Z2748,Z2748⟩,⟨Z3491,(zp false [18,20,29] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,(zb 54 0 (by decide)),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z35⟩,⟨(R Z1305 u93 93),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u12 12) u15 15),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R Z2177 u46 46),(zp true [38,55,59] [] 0 0 (by decide)),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z2942,(zp false [5,17,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [11,22] [16] 1 0 (by decide)) u12 12) u87 87),(zp false [29,39,53] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R (R Z1436 u12 12) u32 32),(R (R (zp true [14,22,61] [] 0 0 (by decide)) u15 15) u87 87),(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,53] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R Z3103 u92 92),(zp false [6,17,20] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [55,61] [32] 0 1 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1771,(zp true [19,37,59] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨Z2637,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z2637,Z2637⟩,⟨Z3275,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3275,Z3275⟩⟩,⟨⟨Z1009,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u8 8) u72 72),Z1009,Z1009⟩,⟨Z1979,(zp true [25,35,61] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨(R Z2785 u86 86),(zp false [3,9,29] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩,⟨Z3543,(zp false [18,29,33] [] 0 0 (by decide)),Z3543,Z3543⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 59 4 (by decide)),(zp false [24,39,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z1321,(R (zp true [11,25,35] [] 0 0 (by decide)) u12 12),Z1321,Z1321⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2982,(zp false [5,20,24] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (zp true [14,26] [32] 0 1 (by decide)) u15 15),(zp false [30,39,53] [] 0 0 (by decide)),(R (R Z349 u72 72) u87 87)⟩,⟨Z1526,(R (zp true [14,26,61] [] 0 0 (by decide)) u15 15),Z1526,Z1526⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3176,(zp false [6,29,33] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u12 12) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1849,(R (zp true [22,25,62] [] 0 0 (by decide)) u87 87),Z1849,Z1849⟩,⟨Z2664,(zp false [29,53] [46] 0 1 (by decide)),Z2664,Z2664⟩,⟨(R Z3313 u112 112),(zp false [17,24,54] [] 0 0 (by decide)),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1995,(R (zp true [26,31,38] [] 0 0 (by decide)) u32 32),Z1995,Z1995⟩,⟨Z2819,(zp false [3,20,53] [] 0 0 (by decide)),Z2819,Z2819⟩,⟨Z3596,(zp false [18,51,53] [] 0 0 (by decide)),Z3596,Z3596⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 63 3 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.1⟩,⟨Z1352,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u12 12) u93 93),Z1352,Z1352⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,18] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2998,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z2998,Z2998⟩⟩,⟨⟨(R Z483 u12 12),(R (zp true [22,26] [16] 1 0 (by decide)) u87 87),(zp false [51,54,63] [] 0 0 (by decide)),(R Z483 u12 12)⟩,⟨Z1587,(R (zp true [14,35,37] [] 0 0 (by decide)) u15 15),Z1587,Z1587⟩,⟨bk49.1.2.1.2.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3206,(zp false [9,20,24] [] 0 0 (by decide)),Z3206,Z3206⟩⟩,⟨⟨Z925,(R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u15 15) u72 72),Z925,Z925⟩,⟨Z1881,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u87 87),Z1881,Z1881⟩,⟨Z2681,(zp false [39,63] [46] 0 1 (by decide)),Z2681,Z2681⟩,⟨Z3355,(zp false [17,29,57] [] 0 0 (by decide)),Z3355,Z3355⟩⟩,⟨⟨Z1160,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72),Z1160,Z1160⟩,⟨Z2046,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u93 93),Z2046,Z2046⟩,⟨Z2848,(zp false [3,29,53] [] 0 0 (by decide)),Z2848,Z2848⟩,⟨Z3680,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 48 0 (by decide)),(zp false [20,33,57] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1255,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72),Z1255,Z1255⟩,⟨(R Z2098 u72 72),(R (zp true [31,55,59] [] 0 0 (by decide)) u32 32),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u88 Z2882 88),(zp false [5,6,53] [] 0 0 (by decide)),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z193 u72 72),(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [29,30,51] [] 0 0 (by decide)),(R Z193 u72 72)⟩,⟨Z1404,(R (zp true [14,19,38] [] 0 0 (by decide)) u15 15),Z1404,Z1404⟩,⟨bk109.2.1.1.1.2,(zp false [5,63] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3073,(zp false [5,33,54] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [28,37] [16] 1 0 (by decide)) u93 93),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3258,(zp false [9,29,53] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨Z986,(R (R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z986,Z986⟩,⟨Z1947,(R (zp true [25,28,35] [] 0 0 (by decide)) u93 93),Z1947,Z1947⟩,⟨Z2755,(zp false [3,5,29] [] 0 0 (by decide)),Z2755,Z2755⟩,⟨Z3498,(zp false [18,20,51] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 54 5 (by decide)),(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.1⟩,⟨Z1309,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u12 12) u87 87),Z1309,Z1309⟩,⟨Z2203,(zp true [55,59,62] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z2958,(zp false [5,17,63] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R (zp true [11,41] [16] 1 0 (by decide)) u12 12),(zp false [29,51,54] [] 0 0 (by decide)),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1467,(R (zp true [14,25,41] [] 0 0 (by decide)) u15 15),Z1467,Z1467⟩,⟨(R u48 (R (R Z2456 u46 46) u47 47) 48),(zp false [9,17] [46] 0 1 (by decide)),(R u48 (R (R Z2456 u46 46) u47 47) 48),(R u48 (R (R Z2456 u46 46) u47 47) 48)⟩,⟨bk45.2.2.2.1.1,(zp false [6,18,54] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [61,62] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1779,(zp true [19,55,61] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2648,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z2648,Z2648⟩,⟨(R Z3286 u32 32),(zp false [17,20,39] [] 0 0 (by decide)),(R Z3286 u32 32),(R Z3286 u32 32)⟩⟩,⟨⟨Z1025,(R (R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72) u93 93),Z1025,Z1025⟩,⟨Z1983,(zp true [25,37,59] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨Z2791,(zp false [3,17,39] [] 0 0 (by decide)),Z2791,Z2791⟩,⟨Z3574,(zp false [18,29,54] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 61 1 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1325,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u12 12) u32 32),Z1325,Z1325⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,30] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2986,(zp false [5,20,33] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [14,31] [32] 0 1 (by decide)) u15 15) u32 32),(zp false [30,53,63] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨(R u22 (R u14 Z1536 14) 22),(R (R (zp true [14,28,37] [] 0 0 (by decide)) u15 15) u93 93),(R u22 (R u14 Z1536 14) 22),(R u22 (R u14 Z1536 14) 22)⟩,⟨bk113.1.1.2.1.1,(zp false [17,29] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3185,(zp false [6,29,54] [] 0 0 (by decide)),Z3185,Z3185⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u15 15) u72 72),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1856,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1856,Z1856⟩,⟨Z2669,(zp false [29,63] [40] 1 0 (by decide)),Z2669,Z2669⟩,⟨Z3317,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u22 Z1100 22),(R (R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z2017 u47 47),(R (zp true [26,31,61] [] 0 0 (by decide)) u32 32),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2834,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),Z2834,Z2834⟩,⟨Z3620,(zp false [18,54,57] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u15 15) u72 72),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1356 u92 92),(R (R (zp true [11,31,59] [] 0 0 (by decide)) u12 12) u32 32),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [5,29,30] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z499,(R (zp true [22,55] [16] 1 0 (by decide)) u87 87),Z499,Z499⟩,⟨(R (R Z1597 u15 15) u32 32),(R (zp true [14,37,61] [] 0 0 (by decide)) u15 15),(R (R Z1597 u15 15) u32 32),(R (R Z1597 u15 15) u32 32)⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3210,(zp false [9,20,57] [] 0 0 (by decide)),Z3210,Z3210⟩⟩,⟨⟨Z933,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72),Z933,Z933⟩,⟨Z1886,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z1886,Z1886⟩,⟨bk113.2.2.1.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3388,(zp false [17,39,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z1164,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z1164,Z1164⟩,⟨Z2050,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),Z2050,Z2050⟩,⟨Z2857,(zp false [3,30,39] [] 0 0 (by decide)),Z2857,Z2857⟩,⟨Z3707,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 51 0 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1276,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u12 12) u15 15),Z1276,Z1276⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [31,59,62] [] 0 0 (by decide)) u32 32),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2887,(zp false [5,9,51] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [29,30,63] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨(R Z1410 u92 92),(R (R (zp true [14,22,26] [] 0 0 (by decide)) u15 15) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.1.2.1,(zp false [6,20] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3078,(zp false [5,39,63] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z559,(R (zp true [28,62] [16] 1 0 (by decide)) u93 93),Z559,Z559⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3263,(zp false [9,51,57] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨Z992,(R (R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z992,Z992⟩,⟨Z1959,(R (zp true [25,28,59] [] 0 0 (by decide)) u93 93),Z1959,Z1959⟩,⟨Z2771,(zp false [3,5,51] [] 0 0 (by decide)),Z2771,Z2771⟩,⟨Z3506,(zp false [18,24,29] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 57 0 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1313,(R (R (zp true [11,22,37] [] 0 0 (by decide)) u12 12) u87 87),Z1313,Z1313⟩,⟨bk43.1.2.2.2.2.1,(zp false [3,6] [46] 0 1 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2968,(zp false [5,18,30] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (zp true [11,61] [16] 1 0 (by decide)) u12 12),(zp false [29,53,57] [] 0 0 (by decide)),(R (R Z298 u78 78) u86 86)⟩,⟨Z1487,(R (zp true [14,25,62] [] 0 0 (by decide)) u15 15),Z1487,Z1487⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,29] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨bk109.2.2.2.1.1,(zp false [6,20,57] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R (R (zp true [7,11,25] [] 0 0 (by decide)) u8 8) u12 12) u72 72),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,61,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2652,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),Z2652,Z2652⟩,⟨Z3295,(zp false [17,20,57] [] 0 0 (by decide)),Z3295,Z3295⟩⟩,⟨⟨(R u88 Z1034 88),(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1987,(zp true [25,41,62] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨Z2806,(zp false [3,18,39] [] 0 0 (by decide)),Z2806,Z2806⟩,⟨Z3585,(zp false [18,30,53] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 61 4 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.1⟩,⟨Z1338,(R (zp true [11,26,55] [] 0 0 (by decide)) u12 12),Z1338,Z1338⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,39] [40] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2990,(zp false [5,20,54] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [14,55] [32] 0 1 (by decide)) u15 15),(zp false [33,53,57] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u15 15) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3193,(zp false [9,17,24] [] 0 0 (by decide)),Z3193,Z3193⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u15 15) u72 72) u93 93),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1869,(R (R (zp true [22,28,41] [] 0 0 (by decide)) u87 87) u93 93),Z1869,Z1869⟩,⟨Z2673,(zp false [30,54] [46] 0 1 (by decide)),Z2673,Z2673⟩,⟨Z3324,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u22 Z1104 22),(R (R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u32 32) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2026,(zp true [26,41,55] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R Z2838 u87 87),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨Z3637,(zp false [20,24,39] [] 0 0 (by decide)),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R (zp true [7,25] [32] 0 1 (by decide)) u8 8) u72 72),(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),(R (R Z167 u8 8) u12 12)⟩,⟨Z1362,(R (zp true [11,37,62] [] 0 0 (by decide)) u12 12),Z1362,Z1362⟩,⟨bk107.2.2.1.1.1,(zp false [5,30] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1617,(R (zp true [14,41,55] [] 0 0 (by decide)) u15 15),Z1617,Z1617⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨(R Z3234 u47 47),(zp false [9,24,39] [] 0 0 (by decide)),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z944,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72),Z944,Z944⟩,⟨Z1890,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),Z1890,Z1890⟩,⟨bk113.2.2.2.1.1,(zp false [53,57] [40] 1 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3418,(zp false [17,51,54] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨Z1168,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u72 72),Z1168,Z1168⟩,⟨Z2055,(R (zp true [28,55,62] [] 0 0 (by decide)) u93 93),Z2055,Z2055⟩,⟨(R Z2865 u24 24),(zp false [3,33,54] [] 0 0 (by decide)),(R Z2865 u24 24),(R Z2865 u24 24)⟩,⟨Z3715,(zp false [20,29,39] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(m.conC 4 (by decide)),(zp false [20,29,63] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R u88 (R (R (R Z1248 u72 72) u86 86) u87 87) 88),(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72),(R u88 (R (R (R Z1248 u72 72) u86 86) u87 87) 88),(R u88 (R (R (R Z1248 u72 72) u86 86) u87 87) 88)⟩,⟨(R u48 Z2066 48),(R (zp true [31,35,61] [] 0 0 (by decide)) u32 32),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨(R u88 Z2870 88),(zp false [3,39,63] [] 0 0 (by decide)),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z182,(R (R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u32 32) u72 72),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z182⟩,⟨Z1381,(R (zp true [11,55,62] [] 0 0 (by decide)) u12 12),Z1381,Z1381⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,51] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [5,30,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [25,28] [16] 1 0 (by decide)) u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1623 u87 87),(R (zp true [14,55,62] [] 0 0 (by decide)) u15 15),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3239,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z3239,Z3239⟩⟩,⟨⟨Z962,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u72 72),Z962,Z962⟩,⟨bk109.1.1.2.1.1,(R (zp true [22,61,62] [] 0 0 (by decide)) u87 87),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2731,(zp false [57,63] [40] 1 0 (by decide)),Z2731,Z2731⟩,⟨Z3458,(zp false [17,57,63] [] 0 0 (by decide)),Z3458,Z3458⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 51 5 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.2⟩,⟨(R Z1301 u93 93),(R (R (zp true [11,14,37] [] 0 0 (by decide)) u12 12) u15 15),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2155,(zp true [35,55,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [29,33,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1428,(R (R (zp true [14,22,38] [] 0 0 (by decide)) u15 15) u87 87),Z1428,Z1428⟩,⟨bk109.2.1.2.2.2.1,(zp false [6,39] [46] 0 1 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R Z3100 u92 92),(zp false [5,53,63] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [37,59] [32] 0 1 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1756,(R (zp true [19,31,61] [] 0 0 (by decide)) u32 32),Z1756,Z1756⟩,⟨bk113.2.1.1.1.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3269,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3269,Z3269⟩⟩,⟨⟨Z1003,(R (R (R (zp true [7,25,31] [] 0 0 (by decide)) u8 8) u32 32) u72 72),Z1003,Z1003⟩,⟨Z1973,(zp true [25,35,37] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨(R Z2782 u86 86),(zp false [3,6,30] [] 0 0 (by decide)),(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z3533,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 59 1 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1318,(R (zp true [11,25,26] [] 0 0 (by decide)) u12 12),Z1318,Z1318⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,20] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2976,(zp false [5,18,54] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨Z344,(R (zp true [14,25] [16] 1 0 (by decide)) u15 15),(zp false [30,33,39] [] 0 0 (by decide)),Z344⟩,⟨Z1519,(R (zp true [14,26,38] [] 0 0 (by decide)) u15 15),Z1519,Z1519⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,63] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3169,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),Z3169,Z3169⟩⟩,⟨⟨Z767,(R (R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u12 12) u72 72),Z767,Z767⟩,⟨Z1833,(R (zp true [22,25,41] [] 0 0 (by decide)) u87 87),Z1833,Z1833⟩,⟨Z2661,(zp false [29,51] [40] 1 0 (by decide)),Z2661,Z2661⟩,⟨Z3305,(zp false [17,24,39] [] 0 0 (by decide)),Z3305,Z3305⟩⟩,⟨⟨(R u22 Z1051 22),(R (R (R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u32 32) u72 72) u93 93),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1992,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z1992,Z1992⟩,⟨Z2815,(zp false [3,20,33] [] 0 0 (by decide)),Z2815,Z2815⟩,⟨Z3593,(zp false [18,33,57] [] 0 0 (by decide)),Z3593,Z3593⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 62 2 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.1.1⟩,⟨Z1343,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u12 12) u93 93),Z1343,Z1343⟩,⟨(R u107 Z2241 107),(zp false [5,6] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2995,(zp false [5,24,63] [] 0 0 (by decide)),Z2995,Z2995⟩⟩,⟨⟨Z469,(R (zp true [19,28] [16] 1 0 (by decide)) u93 93),(zp false [39,57,63] [] 0 0 (by decide)),Z469⟩,⟨Z1572,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u15 15) u32 32),Z1572,Z1572⟩,⟨bk49.1.2.1.2.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3203,(zp false [9,17,57] [] 0 0 (by decide)),Z3203,Z3203⟩⟩,⟨⟨Z907,(R (R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u15 15) u72 72),Z907,Z907⟩,⟨Z1877,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u87 87),Z1877,Z1877⟩,⟨Z2678,(zp false [39,51] [46] 0 1 (by decide)),Z2678,Z2678⟩,⟨Z3341,(zp false [17,29,51] [] 0 0 (by decide)),Z3341,Z3341⟩⟩,⟨⟨(R u22 Z1115 22),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2041,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u93 93),Z2041,Z2041⟩,⟨Z2843,(zp false [3,29,33] [] 0 0 (by decide)),Z2843,Z2843⟩,⟨Z3665,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 47 3 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u88 (R (R Z1252 u72 72) u87 87) 88),(R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u72 72),(R u88 (R (R Z1252 u72 72) u87 87) 88),(R u88 (R (R Z1252 u72 72) u87 87) 88)⟩,⟨Z2081,(R (zp true [31,41,55] [] 0 0 (by decide)) u32 32),Z2081,Z2081⟩,⟨(R u88 Z2879 88),(zp false [5,6,17] [] 0 0 (by decide)),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z189 u72 72),(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),(R Z189 u72 72)⟩,⟨Z1397,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u15 15) u87 87),Z1397,Z1397⟩,⟨bk109.1.2.2.1.2,(zp false [5,54] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3065,(zp false [5,30,63] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u88 Z1660 88),(R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u87 87),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨Z2575,(zp false [20,39] [46] 0 1 (by decide)),Z2575,Z2575⟩,⟨Z3250,(zp false [9,29,30] [] 0 0 (by decide)),Z3250,Z3250⟩⟩,⟨⟨(R Z983 u87 87),(R (R (R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72) u87 87) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨bk109.1.1.2.2.2.1,(zp true [25,26,61] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u22 Z2749 22),(zp false [3,5,18] [] 0 0 (by decide)),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3493,(zp false [18,20,30] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 54 2 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.2⟩,⟨(R Z1306 u93 93),(R (R (zp true [11,14,62] [] 0 0 (by decide)) u12 12) u15 15),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2178 u46 46),(zp true [41,55,59] [] 0 0 (by decide)),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2946,(zp false [5,17,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [11,25] [16] 1 0 (by decide)) u12 12),(zp false [29,39,54] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨(R Z1437 u12 12),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u15 15) u87 87),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [6,54] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R Z3104 u92 92),(zp false [6,17,29] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z618,(zp true [55,62] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1774,(zp true [19,38,55] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨Z2643,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z2643,Z2643⟩,⟨(R u48 Z3276 48),(zp false [17,20,29] [] 0 0 (by decide)),(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩,⟨⟨(R u88 Z1016 88),(R (R (zp true [7,25,59] [] 0 0 (by decide)) u8 8) u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1980,(zp true [25,35,62] [] 0 0 (by decide)),Z1980,Z1980⟩,⟨(R Z2786 u86 86),(zp false [3,9,39] [] 0 0 (by decide)),(R Z2786 u86 86),(R Z2786 u86 86)⟩,⟨Z3553,(zp false [18,29,39] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(m.conC 0 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z1322,(R (zp true [11,25,59] [] 0 0 (by decide)) u12 12),Z1322,Z1322⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2983,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2983,Z2983⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (zp true [14,28] [16] 1 0 (by decide)) u15 15) u93 93),(zp false [30,39,57] [] 0 0 (by decide)),(R (R Z350 u72 72) u87 87)⟩,⟨(R u22 (R u14 Z1527 14) 22),(R (zp true [14,26,62] [] 0 0 (by decide)) u15 15),(R u22 (R u14 Z1527 14) 22),(R u22 (R u14 Z1527 14) 22)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,24] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R Z3179 u46 46),(zp false [6,29,39] [] 0 0 (by decide)),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u12 12) u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1850,(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),Z1850,Z1850⟩,⟨Z2665,(zp false [29,54] [46] 0 1 (by decide)),Z2665,Z2665⟩,⟨(R Z3314 u112 112),(zp false [17,24,57] [] 0 0 (by decide)),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1996,(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),Z1996,Z1996⟩,⟨Z2821,(zp false [3,20,54] [] 0 0 (by decide)),Z2821,Z2821⟩,⟨Z3608,(zp false [18,51,63] [] 0 0 (by decide)),Z3608,Z3608⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u12 12) u72 72),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.2⟩,⟨Z1353,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u12 12) u32 32),Z1353,Z1353⟩,⟨(R u48 bk43.2.1.2.2.2.1 48),(zp false [5,20] [40] 1 0 (by decide)),(R u48 bk43.2.1.2.2.2.1 48),(R u48 bk43.2.1.2.2.2.1 48)⟩,⟨Z2999,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z488,(R (R (zp true [22,28] [16] 1 0 (by decide)) u87 87) u93 93),(zp false [53,57,63] [] 0 0 (by decide)),Z488⟩,⟨Z1590,(R (zp true [14,35,41] [] 0 0 (by decide)) u15 15),Z1590,Z1590⟩,⟨bk49.1.2.2.2.1,(zp false [18,29] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3207,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3207,Z3207⟩⟩,⟨⟨(R Z930 u86 86),(R (R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u15 15) u72 72),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1882,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u87 87),Z1882,Z1882⟩,⟨bk49.2.2.1.1.2.2,(zp false [51,53] [40] 1 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3357,(zp false [17,29,63] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z1161,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72),Z1161,Z1161⟩,⟨Z2047,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u93 93),Z2047,Z2047⟩,⟨Z2851,(zp false [3,29,54] [] 0 0 (by decide)),Z2851,Z2851⟩,⟨Z3683,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 48 1 (by decide)),(zp false [20,33,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1267,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u72 72),Z1267,Z1267⟩,⟨(R (R Z2099 u72 72) u112 112),(R (zp true [31,55,61] [] 0 0 (by decide)) u32 32),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R u88 Z2884 88),(zp false [5,9,17] [] 0 0 (by decide)),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z194,(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [29,30,53] [] 0 0 (by decide)),Z194⟩,⟨(R Z1407 u92 92),(R (zp true [14,19,55] [] 0 0 (by decide)) u15 15),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3074,(zp false [5,33,57] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [28,55] [16] 1 0 (by decide)) u93 93),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [19,22,61] [] 0 0 (by decide)) u87 87),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3260,(zp false [9,29,54] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨(R Z988 u87 87),(R (R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1953,(R (zp true [25,28,37] [] 0 0 (by decide)) u93 93),Z1953,Z1953⟩,⟨Z2762,(zp false [3,5,30] [] 0 0 (by decide)),Z2762,Z2762⟩,⟨Z3500,(zp false [18,20,53] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 55 0 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1310,(R (R (zp true [11,22,26] [] 0 0 (by decide)) u12 12) u87 87),Z1310,Z1310⟩,⟨Z2204,(zp true [55,61,62] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2959,(zp false [5,18,20] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (zp true [11,55] [16] 1 0 (by decide)) u12 12),(zp false [29,51,57] [] 0 0 (by decide)),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1468,(R (zp true [14,25,55] [] 0 0 (by decide)) u15 15),Z1468,Z1468⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,18] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u12 12) u15 15) u72 72),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1780,(zp true [19,55,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2649,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2649,Z2649⟩,⟨Z3291,(zp false [17,20,51] [] 0 0 (by decide)),Z3291,Z3291⟩⟩,⟨⟨(R u88 Z1027 88),(R (R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u32 32) u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1984,(zp true [25,37,61] [] 0 0 (by decide)),Z1984,Z1984⟩,⟨Z2795,(zp false [3,17,53] [] 0 0 (by decide)),Z2795,Z2795⟩,⟨Z3575,(zp false [18,29,57] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,(m.conC 7 (by decide)),(zp false [24,53,63] [] 0 0 (by decide)),Z87⟩,⟨Z1326,(R (zp true [11,26,35] [] 0 0 (by decide)) u12 12),Z1326,Z1326⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,30] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2987,(zp false [5,20,39] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [14,37] [32] 0 1 (by decide)) u15 15),(zp false [30,54,57] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨(R u14 Z1538 14),(R (R (zp true [14,28,38] [] 0 0 (by decide)) u15 15) u93 93),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨bk113.1.2.1.1.1,(zp false [17,29] [46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3186,(zp false [6,29,63] [] 0 0 (by decide)),Z3186,Z3186⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u15 15) u72 72) u87 87),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1859,(R (R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u87 87) u93 93),Z1859,Z1859⟩,⟨Z2670,(zp false [29,63] [46] 0 1 (by decide)),Z2670,Z2670⟩,⟨Z3318,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u22 Z1101 22),(R (R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u32 32) u72 72),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2018 u47 47),(zp true [26,35,37] [] 0 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2835 u87 87),(zp false [3,24,29] [] 0 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨Z3632,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R (zp true [7,22] [16] 1 0 (by decide)) u8 8) u72 72) u87 87),(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),(R Z164 u8 8)⟩,⟨(R Z1359 u92 92),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u12 12) u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [5,29,33] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z500,(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),Z500,Z500⟩,⟨Z1604,(R (zp true [14,37,62] [] 0 0 (by decide)) u15 15),Z1604,Z1604⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,53] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3211,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z934 u86 86),(R (R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1887,(R (zp true [22,37,62] [] 0 0 (by decide)) u87 87),Z1887,Z1887⟩,⟨bk113.2.2.1.1.2.2,(zp false [51,63] [40] 1 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3412,(zp false [17,39,54] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z1165,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),Z1165,Z1165⟩,⟨(R u48 Z2051 48),(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2861,(zp false [3,30,53] [] 0 0 (by decide)),Z2861,Z2861⟩,⟨Z3708,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 51 1 (by decide)),(zp false [20,51,63] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1278,(R (R (zp true [11,14,26] [] 0 0 (by decide)) u12 12) u15 15),Z1278,Z1278⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [31,61,62] [] 0 0 (by decide)) u32 32),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2893,(zp false [5,9,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [29,33,39] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨(R Z1411 u92 92),(R (R (R (zp true [14,22,28] [] 0 0 (by decide)) u15 15) u87 87) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.1.1.2,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3089,(zp false [5,51,53] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z593,(R (zp true [31,38] [32] 0 0 (by decide)) u32 32),Z593,Z593⟩,⟨Z1731,(zp true [19,26,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.1.2.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3264,(zp false [9,53,57] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨Z993,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z993,Z993⟩,⟨Z1962,(R (zp true [25,28,61] [] 0 0 (by decide)) u93 93),Z1962,Z1962⟩,⟨Z2772,(zp false [3,5,57] [] 0 0 (by decide)),Z2772,Z2772⟩,⟨Z3517,(zp false [18,24,53] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 57 1 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1314,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u12 12) u87 87),Z1314,Z1314⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,9] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2970,(zp false [5,18,33] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (zp true [11,61] [32] 0 1 (by decide)) u12 12),(zp false [29,53,63] [] 0 0 (by decide)),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1488,(R (R (zp true [14,26,28] [] 0 0 (by decide)) u15 15) u93 93),Z1488,Z1488⟩,⟨bk49.1.1.2.2.2.2,(zp false [9,33] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u14 Z688 14),(R (R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u12 12) u72 72),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [22,25,26] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2653,(zp false [29,30] [46] 0 1 (by decide)),Z2653,Z2653⟩,⟨Z3297,(zp false [17,20,63] [] 0 0 (by decide)),Z3297,Z3297⟩⟩,⟨⟨(R Z1039 u92 92),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1988,(zp true [25,55,59] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨Z2807,(zp false [3,18,53] [] 0 0 (by decide)),Z2807,Z2807⟩,⟨Z3586,(zp false [18,30,54] [] 0 0 (by decide)),Z3586,Z3586⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 61 5 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk1.2.1.1.2.1.2⟩,⟨Z1339,(R (zp true [11,26,59] [] 0 0 (by decide)) u12 12),Z1339,Z1339⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2991,(zp false [5,20,63] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [14,59] [32] 0 1 (by decide)) u15 15),(zp false [33,53,63] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u15 15) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3195,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u15 15) u32 32) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1870,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u87 87) u93 93),Z1870,Z1870⟩,⟨Z2674,(zp false [30,63] [40] 1 0 (by decide)),Z2674,Z2674⟩,⟨Z3325,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u22 Z1105 22),(R (R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u32 32) u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2029,(zp true [26,55,62] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R Z2839 u87 87),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨Z3639,(zp false [20,24,51] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z175,(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z175⟩,⟨Z1365,(R (zp true [11,41,59] [] 0 0 (by decide)) u12 12),Z1365,Z1365⟩,⟨(R Z2294 u112 112),(zp false [5,30] [46] 0 1 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨bk107.2.2.2.1.1,(zp false [5,29,54] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [22,62] [16] 1 0 (by decide)) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (zp true [14,41,59] [] 0 0 (by decide)) u15 15),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨(R Z3235 u47 47),(zp false [9,24,53] [] 0 0 (by decide)),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨Z957,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),Z957,Z957⟩,⟨bk45.1.1.2.2.1,(R (zp true [22,55,61] [] 0 0 (by decide)) u87 87),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3451,(zp false [17,51,63] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨(R Z1169 u24 24),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u48 Z2057 48),(R (zp true [28,59,61] [] 0 0 (by decide)) u93 93),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨(R Z2866 u24 24),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2866 u24 24),(R Z2866 u24 24)⟩,⟨Z3716,(zp false [20,29,51] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 47 0 (by decide)),(zp false [20,30,33] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u88 (R (R Z1249 u86 86) u87 87) 88),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72),(R u88 (R (R Z1249 u86 86) u87 87) 88),(R u88 (R (R Z1249 u86 86) u87 87) 88)⟩,⟨(R Z2072 u8 8),(R (zp true [31,35,62] [] 0 0 (by decide)) u32 32),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u88 Z2873 88),(zp false [3,51,53] [] 0 0 (by decide)),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z183,(R (R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u32 32) u72 72),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z183⟩,⟨Z1382,(R (zp true [11,59,61] [] 0 0 (by decide)) u12 12),Z1382,Z1382⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,51] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3047,(zp false [5,30,53] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z512,(R (zp true [25,28] [32] 0 1 (by decide)) u93 93),Z512,Z512⟩,⟨(R (R Z1624 u87 87) u93 93),(R (zp true [14,59,61] [] 0 0 (by decide)) u15 15),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨bk113.2.1.1.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3241,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z3241,Z3241⟩⟩,⟨⟨Z970,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),Z970,Z970⟩,⟨bk109.1.1.2.2.1,(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2734,(zp false [57,63] [46] 0 1 (by decide)),Z2734,Z2734⟩,⟨Z3488,(zp false [18,20,24] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 53 1 (by decide)),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨(R Z1302 u93 93),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u12 12) u15 15),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2175,(zp true [35,59,62] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk113.2.2.2.2.1.2,(zp false [5,17,30] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [11,14] [16] 1 0 (by decide)) u12 12) u15 15),(zp false [29,33,63] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R (R Z1434 u12 12) u32 32),(R (R (zp true [14,22,55] [] 0 0 (by decide)) u15 15) u87 87),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨bk109.2.1.2.1.2,(zp false [6,51] [46] 0 1 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨(R Z3101 u92 92),(zp false [5,54,63] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [37,62] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1768,(R (zp true [19,31,62] [] 0 0 (by decide)) u32 32),Z1768,Z1768⟩,⟨Z2626,(zp false [24,53] [40] 1 0 (by decide)),Z2626,Z2626⟩,⟨(R u48 Z3270 48),(zp false [17,18,29] [] 0 0 (by decide)),(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩,⟨⟨Z1004,(R (R (zp true [7,25,35] [] 0 0 (by decide)) u8 8) u72 72),Z1004,Z1004⟩,⟨Z1975,(zp true [25,35,41] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R Z2783 u86 86),(zp false [3,6,39] [] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z3540,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 59 2 (by decide)),(zp false [24,30,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1319,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u12 12) u93 93),Z1319,Z1319⟩,⟨(R (R u43 Z2225 43) u47 47),(zp false [3,20] [46] 0 1 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2978,(zp false [5,18,57] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (zp true [14,25] [32] 0 1 (by decide)) u15 15),(zp false [30,33,53] [] 0 0 (by decide)),(R (R Z347 u72 72) u87 87)⟩,⟨(R u22 Z1524 22),(R (zp true [14,26,55] [] 0 0 (by decide)) u15 15),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3171,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z3171,Z3171⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u12 12) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1837,(R (zp true [22,25,55] [] 0 0 (by decide)) u87 87),Z1837,Z1837⟩,⟨Z2662,(zp false [29,51] [46] 0 1 (by decide)),Z2662,Z2662⟩,⟨Z3308,(zp false [17,24,51] [] 0 0 (by decide)),Z3308,Z3308⟩⟩,⟨⟨Z1068,(R (R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72) u93 93),Z1068,Z1068⟩,⟨Z1993,(R (zp true [26,28,55] [] 0 0 (by decide)) u93 93),Z1993,Z1993⟩,⟨Z2816,(zp false [3,20,39] [] 0 0 (by decide)),Z2816,Z2816⟩,⟨Z3594,(zp false [18,39,53] [] 0 0 (by decide)),Z3594,Z3594⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 3 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.1.2⟩,⟨Z1350,(R (R (zp true [11,28,59] [] 0 0 (by decide)) u12 12) u93 93),Z1350,Z1350⟩,⟨Z2242,(zp false [5,9] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨Z2996,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u14 Z477 14),(R (zp true [22,25] [16] 1 0 (by decide)) u87 87),(zp false [51,53,57] [] 0 0 (by decide)),(R u14 Z477 14)⟩,⟨Z1583,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u15 15) u32 32),Z1583,Z1583⟩,⟨bk49.1.2.2.1.1,(zp false [18,20] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3204,(zp false [9,17,63] [] 0 0 (by decide)),Z3204,Z3204⟩⟩,⟨⟨Z923,(R (R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u15 15) u72 72),Z923,Z923⟩,⟨Z1879,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u32 32) u87 87),Z1879,Z1879⟩,⟨Z2679,(zp false [39,53] [46] 0 1 (by decide)),Z2679,Z2679⟩,⟨Z3351,(zp false [17,29,53] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R (R u22 Z1119 22) u24 24),(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z2043,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u32 32) u93 93),Z2043,Z2043⟩,⟨Z2845,(zp false [3,29,39] [] 0 0 (by decide)),Z2845,Z2845⟩,⟨Z3675,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 47 4 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u88 (R (R Z1253 u72 72) u86 86) 88),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u72 72),(R u88 (R (R Z1253 u72 72) u86 86) 88),(R u88 (R (R Z1253 u72 72) u86 86) 88)⟩,⟨Z2087,(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),Z2087,Z2087⟩,⟨Z2880,(zp false [5,6,29] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R Z190 u72 72),(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [29,30,33] [] 0 0 (by decide)),(R Z190 u72 72)⟩,⟨Z1401,(R (R (zp true [14,19,28] [] 0 0 (by decide)) u15 15) u93 93),Z1401,Z1401⟩,⟨bk109.2.1.1.2.1,(zp false [5,57] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3067,(zp false [5,33,39] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [26,59] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u88 Z1666 88),(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3252,(zp false [9,29,33] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨(R Z984 u87 87),(R (R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u32 32) u72 72) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1943,(zp true [25,26,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u22 Z2750 22),(zp false [3,5,20] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3495,(zp false [18,20,33] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 54 3 (by decide)),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.1⟩,⟨Z1307,(R (zp true [11,19,25] [] 0 0 (by decide)) u12 12),Z1307,Z1307⟩,⟨Z2201,(zp true [41,55,61] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2949,(zp false [5,17,54] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z244,(R (zp true [11,26] [16] 1 0 (by decide)) u12 12),(zp false [29,39,63] [] 0 0 (by decide)),Z244⟩,⟨(R (R Z1438 u12 12) u32 32),(R (R (zp true [14,25,28] [] 0 0 (by decide)) u15 15) u93 93),(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,63] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3105,(zp false [6,17,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(zp true [59,61] [32] 0 1 (by decide)),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1775,(zp true [19,38,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨Z2645,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z2645,Z2645⟩,⟨(R u48 Z3278 48),(zp false [17,20,30] [] 0 0 (by decide)),(R u48 Z3278 48),(R u48 Z3278 48)⟩⟩,⟨⟨(R u88 Z1021 88),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u8 8) u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1981,(zp true [25,37,41] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2787,(zp false [3,17,20] [] 0 0 (by decide)),Z2787,Z2787⟩,⟨Z3555,(zp false [18,29,51] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 1 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1323,(R (zp true [11,25,61] [] 0 0 (by decide)) u12 12),Z1323,Z1323⟩,⟨bk107.2.1.1.1.1,(zp false [3,29] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2984,(zp false [5,20,29] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (zp true [14,28] [32] 0 1 (by decide)) u15 15) u93 93),(zp false [30,51,53] [] 0 0 (by decide)),(R (R Z351 u72 72) u87 87)⟩,⟨(R u22 Z1528 22),(R (R (R (zp true [14,28,31] [] 0 0 (by decide)) u15 15) u32 32) u93 93),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk113.1.1.2.2.1,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R Z3181 u46 46),(zp false [6,29,51] [] 0 0 (by decide)),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z776,(R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u12 12) u72 72),Z776,Z776⟩,⟨Z1851,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u87 87),Z1851,Z1851⟩,⟨Z2666,(zp false [29,57] [40] 1 0 (by decide)),Z2666,Z2666⟩,⟨(R Z3315 u112 112),(zp false [17,24,63] [] 0 0 (by decide)),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R (R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2000,(R (zp true [26,31,55] [] 0 0 (by decide)) u32 32),Z2000,Z2000⟩,⟨Z2827,(zp false [3,20,57] [] 0 0 (by decide)),Z2827,Z2827⟩,⟨Z3610,(zp false [18,53,57] [] 0 0 (by decide)),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z139,(R (R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u15 15) u72 72),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z139⟩,⟨(R Z1354 u92 92),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u12 12) u32 32),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u48 bk43.2.1.2.2.2.2 48),(zp false [5,20] [46] 0 1 (by decide)),(R u48 bk43.2.1.2.2.2.2 48),(R u48 bk43.2.1.2.2.2.2 48)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z489,(R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u87 87),(zp false [54,57,63] [] 0 0 (by decide)),Z489⟩,⟨(R (R Z1593 u15 15) u32 32),(R (zp true [14,35,62] [] 0 0 (by decide)) u15 15),(R (R Z1593 u15 15) u32 32),(R (R Z1593 u15 15) u32 32)⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,29] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3208,(zp false [9,20,29] [] 0 0 (by decide)),Z3208,Z3208⟩⟩,⟨⟨(R Z931 u86 86),(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1884,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1884,Z1884⟩,⟨bk49.2.1.2.2.2.2,(zp false [51,53] [46] 0 1 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3359,(zp false [17,30,53] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z1162,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u72 72),Z1162,Z1162⟩,⟨Z2048,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),Z2048,Z2048⟩,⟨Z2852,(zp false [3,29,57] [] 0 0 (by decide)),Z2852,Z2852⟩,⟨Z3684,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 48 4 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1273,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u12 12) u15 15),Z1273,Z1273⟩,⟨(R (R Z2100 u72 72) u112 112),(R (zp true [31,55,62] [] 0 0 (by decide)) u32 32),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u88 Z2885 88),(zp false [5,9,24] [] 0 0 (by decide)),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [7,55] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [29,30,54] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨(R Z1408 u92 92),(R (zp true [14,19,62] [] 0 0 (by decide)) u15 15),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.2.1.1,(zp false [6,18] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3075,(zp false [5,33,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3261,(zp false [9,29,57] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨Z989,(R (R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z989,Z989⟩,⟨Z1955,(R (zp true [25,28,41] [] 0 0 (by decide)) u93 93),Z1955,Z1955⟩,⟨Z2763,(zp false [3,5,33] [] 0 0 (by decide)),Z2763,Z2763⟩,⟨Z3503,(zp false [18,20,63] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 55 3 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1311,(R (R (R (zp true [11,22,28] [] 0 0 (by decide)) u12 12) u87 87) u93 93),Z1311,Z1311⟩,⟨Z2205,(zp true [59,61,62] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z2962,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z2962,Z2962⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (zp true [11,55] [32] 0 1 (by decide)) u12 12),(zp false [29,51,63] [] 0 0 (by decide)),(R (R Z296 u72 72) u86 86)⟩,⟨Z1471,(R (zp true [14,25,59] [] 0 0 (by decide)) u15 15),Z1471,Z1471⟩,⟨bk49.1.1.1.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨bk109.2.2.2.1.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u12 12) u72 72),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1781,(zp true [19,59,61] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2650,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z2650,Z2650⟩,⟨Z3292,(zp false [17,20,53] [] 0 0 (by decide)),Z3292,Z3292⟩⟩,⟨⟨(R u88 Z1028 88),(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1985,(zp true [25,37,62] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨Z2796,(zp false [3,18,20] [] 0 0 (by decide)),Z2796,Z2796⟩,⟨Z3581,(zp false [18,29,63] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z88,(zb 61 2 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),Z88⟩,⟨Z1327,(R (zp true [11,26,37] [] 0 0 (by decide)) u12 12),Z1327,Z1327⟩,⟨bk107.1.2.2.1.1,(zp false [3,33] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2988,(zp false [5,20,51] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [14,41] [32] 0 1 (by decide)) u15 15),(zp false [30,57,63] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨(R u22 (R u14 Z1539 14) 22),(R (R (zp true [14,28,41] [] 0 0 (by decide)) u15 15) u93 93),(R u22 (R u14 Z1539 14) 22),(R u22 (R u14 Z1539 14) 22)⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,39] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3189,(zp false [6,51,57] [] 0 0 (by decide)),Z3189,Z3189⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [7,14,25] [] 0 0 (by decide)) u8 8) u15 15) u72 72),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1863,(R (R (zp true [22,28,35] [] 0 0 (by decide)) u87 87) u93 93),Z1863,Z1863⟩,⟨Z2671,(zp false [30,51] [40] 1 0 (by decide)),Z2671,Z2671⟩,⟨Z3319,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u22 Z1102 22),(R (R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u32 32) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z2020 u47 47),(zp true [26,35,61] [] 0 0 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2836 u87 87),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨Z3633,(zp false [20,24,29] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72) u87 87),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R Z165 u12 12)⟩,⟨Z1360,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u12 12) u32 32),Z1360,Z1360⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,29] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk107.2.2.2.2.1.2,(zp false [5,29,39] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z501,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z501,Z501⟩,⟨Z1605,(R (zp true [14,38,55] [] 0 0 (by decide)) u15 15),Z1605,Z1605⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,53] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3220,(zp false [9,24,29] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z936,(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u32 32) u72 72),Z936,Z936⟩,⟨Z1888,(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),Z1888,Z1888⟩,⟨bk113.2.2.1.1.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3413,(zp false [17,39,63] [] 0 0 (by decide)),Z3413,Z3413⟩⟩,⟨⟨Z1166,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u72 72),Z1166,Z1166⟩,⟨Z2052,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),Z2052,Z2052⟩,⟨(R Z2862 u24 24),(zp false [3,30,54] [] 0 0 (by decide)),(R Z2862 u24 24),(R Z2862 u24 24)⟩,⟨Z3710,(zp false [20,29,30] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 51 2 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1283,(R (R (R (zp true [11,14,28] [] 0 0 (by decide)) u12 12) u15 15) u93 93),Z1283,Z1283⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [35,37,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk49.2.2.2.1.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [29,33,51] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1415,(R (R (R (zp true [14,22,31] [] 0 0 (by decide)) u15 15) u32 32) u87 87),Z1415,Z1415⟩,⟨bk109.2.1.2.1.1,(zp false [6,29] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3092,(zp false [5,51,63] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z606,(R (zp true [31,59] [32] 0 1 (by decide)) u32 32),Z606,Z606⟩,⟨Z1742,(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),Z1742,Z1742⟩,⟨bk113.2.1.1.2.1,(zp false [20,63] [46] 0 1 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3265,(zp false [9,53,63] [] 0 0 (by decide)),Z3265,Z3265⟩⟩,⟨⟨Z997,(R (R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z997,Z997⟩,⟨(R Z1967 u46 46),(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2774,(zp false [3,5,63] [] 0 0 (by decide)),Z2774,Z2774⟩,⟨Z3519,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 57 3 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1315,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u12 12) u87 87),Z1315,Z1315⟩,⟨bk43.2.1.1.1.1,(zp false [3,17] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2972,(zp false [5,18,39] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨Z300,(R (zp true [11,62] [32] 0 1 (by decide)) u12 12),(zp false [29,54,57] [] 0 0 (by decide)),Z300⟩,⟨Z1489,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u15 15) u32 32),Z1489,Z1489⟩,⟨bk49.1.2.1.1.2.1,(zp false [9,51] [40] 1 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R u14 Z696 14) u46 46),(R (R (R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u12 12) u72 72) u93 93),(R (R u14 Z696 14) u46 46),(R (R u14 Z696 14) u46 46)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u87 87) u93 93),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2654,(zp false [29,33] [40] 1 0 (by decide)),Z2654,Z2654⟩,⟨Z3299,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3299,Z3299⟩⟩,⟨⟨Z1042,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72),Z1042,Z1042⟩,⟨Z1989,(zp true [25,55,61] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨Z2809,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z2809,Z2809⟩,⟨Z3587,(zp false [18,30,63] [] 0 0 (by decide)),Z3587,Z3587⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 62 0 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.2⟩,⟨Z1340,(R (zp true [11,26,61] [] 0 0 (by decide)) u12 12),Z1340,Z1340⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,51] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2992,(zp false [5,24,29] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨Z455,(R (zp true [14,61] [16] 1 0 (by decide)) u15 15),(zp false [33,57,63] [] 0 0 (by decide)),Z455⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (zp true [14,28,62] [] 0 0 (by decide)) u15 15) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨bk113.1.1.1.1.1,(zp false [17,54] [46] 0 1 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3198,(zp false [9,17,29] [] 0 0 (by decide)),Z3198,Z3198⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u15 15) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1873,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u93 93),Z1873,Z1873⟩,⟨Z2675,(zp false [30,63] [46] 0 1 (by decide)),Z2675,Z2675⟩,⟨Z3326,(zp false [17,29,30] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R u22 Z1112 22),(R (R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u32 32) u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2032,(zp true [26,59,61] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2840,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z2840,Z2840⟩,⟨Z3641,(zp false [20,24,53] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z176,(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z176⟩,⟨Z1368,(R (zp true [11,41,61] [] 0 0 (by decide)) u12 12),Z1368,Z1368⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,33] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,29,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (zp true [14,41,61] [] 0 0 (by decide)) u15 15),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨(R Z3236 u47 47),(zp false [9,24,57] [] 0 0 (by decide)),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨Z958,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),Z958,Z958⟩,⟨bk45.1.1.2.2.2.2,(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.1,(zp false [53,63] [40] 1 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3452,(zp false [17,53,54] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨(R Z1170 u24 24),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u48 Z2060 48),(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2867,(zp false [3,39,53] [] 0 0 (by decide)),Z2867,Z2867⟩,⟨Z3719,(zp false [20,29,53] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
