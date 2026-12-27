import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s26451 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 57349) (lf 57349)) (node (lf 123156108083344) (lf 16644014200) (lf 123156108083344) (lf 123156108083344)) (lf 69823216705583) (lf 1925349)) (node (node (lf 9731907717) (lf 3408249) (lf 9731907717) (lf 9731907717)) (node (lf 8633913991695816810658) (lf 792708306576998408) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 99135754527527676485877768) (lf 1925227)) (node (node (lf 7600842271574581174410) (lf 9664692240) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403384971431) (lf 8707628892800135020558) (lf 131403384971431) (lf 131403384971431)) (lf 53331750363153) (lf 66528306159701)) (node (node (lf 3691241495) (lf 810743598760230958) (lf 3691241495) (lf 3691241495)) (node (lf 134702322573461) (lf 1044939577892864062) (lf 134702322573461) (lf 134702322573461)) (lf 778333) (lf 1148555360443547838))) (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 15369347237) (lf 14161281104) (lf 15369347237) (lf 15369347237)) (lf 860289795624386718) (lf 7852597349)) (node (node (lf 13624254603) (lf 10939990040) (lf 13624254603) (lf 13624254603)) (node (lf 3288702989) (lf 6272559594774731063308) (lf 3288702989) (lf 3288702989)) (lf 13893197963) (lf 68726792233005)) (node (node (lf 10035389090457605750792) (lf 139648178307096) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 167129056133164) (lf 801728704534691860) (lf 167129056133164) (lf 167129056133164)) (lf 8117540287063797563540) (lf 1117027414004498612)) (node (node (lf 88520954929289) (lf 113261777895476) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819292327) (lf 7231916400593078714404) (lf 12819292327) (lf 12819292327)) (lf 2056415) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 6272523563778688778248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907840344261) (lf 16443547813)) (node (node (lf 112709673787525) (lf 13087752250) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 6494019602851450667020) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 121509793800333) (lf 16040943823)) (node (node (lf 1204243) (lf 116556554731548) (lf 1204243) (lf 1204243)) (node (lf 92487031319406406334308386) (lf 882786896194338836) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1827033) (lf 16577781943)) (node (node (lf 12550660251) (lf 112162668904506) (lf 12550660251) (lf 12550660251)) (node (lf 3959840811) (lf 7231916403891613597738) (lf 3959840811) (lf 3959840811)) (lf 6241820701) (lf 3391773))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (node (lf 1908913) (lf 1062937482117349384) (lf 1908913) (lf 1908913)) (lf 13893181639) (lf 13282196222757368004680)) (node (node (lf 113809185431691) (lf 17047249022) (lf 113809185431691) (lf 113809185431691)) (node (lf 61026049810447) (lf 1062926485121794060) (lf 61026049810447) (lf 61026049810447)) (lf 131405532717199) (lf 15973843176)) (node (node (lf 117108257235091) (lf 95669054717996) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 792727003643379754) (lf 1482805) (lf 1482805)) (lf 6510288969) (lf 8389615733)) (node (node (lf 105014166282391) (lf 123158993305676) (lf 105014166282391) (lf 105014166282391)) (node (lf 8389091381) (lf 1044931877553176624) (lf 8389091381) (lf 8389091381)) (lf 1843297) (lf 3211559)))) (node (node (node (node (lf 90119) (lf 3178813) (lf 90119) (lf 90119)) (node (lf 1351843) (lf 116007604191240) (lf 1351843) (lf 1351843)) (lf 69823216672799) (lf 1925351)) (node (node (lf 10268844169) (lf 3187075) (lf 10268844169) (lf 10268844169)) (node (lf 1417261) (lf 801715505831755784) (lf 1417261) (lf 1417261)) (lf 1044953874296258756) (lf 16040960235)) (node (node (lf 9346855575561) (lf 94568200896536) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015105872015) (lf 9002803819577788989454) (lf 105015105872015) (lf 105015105872015)) (lf 1990867) (lf 68727329169461)) (node (node (lf 10671546515) (lf 109962840309806) (lf 10671546515) (lf 10671546515)) (node (lf 134702322458773) (lf 129753110380624) (lf 134702322458773) (lf 134702322458773)) (lf 680011) (lf 8523849849))) (node (node (node (lf 1597579) (lf 3440973) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 950352990869733412) (lf 99517413499013) (lf 99517413499013)) (lf 1144019320927797406) (lf 7315693605)) (node (node (lf 13624500363) (lf 13087244316) (lf 13624500363) (lf 13624500363)) (node (lf 7315234853) (lf 765699906978791436) (lf 7315234853) (lf 7315234853)) (lf 59928820162629) (lf 13429788191944442740780)) (node (node (lf 97316511015053) (lf 12080021532) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524526737) (lf 6567779561946705330196) (lf 97318524526737) (lf 97318524526737)) (lf 729171) (lf 1117027413064843444)) (node (node (lf 10805780629) (lf 12080611380) (lf 10805780629) (lf 10805780629)) (node (lf 16711606453) (lf 9002803831672416895012) (lf 16711606453) (lf 16711606453)) (lf 1728667) (lf 3440913))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 15637733541) (lf 9002641686692668473352) (lf 15637733541) (lf 15637733541)) (lf 125907571875973) (lf 7047274535)) (node (node (lf 918813498284261508) (lf 13691805772) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189349391) (lf 9002776796880513089548) (lf 26941189349391) (lf 26941189349391)) (lf 990904631520952460) (lf 16040911023)) (node (node (lf 12013756563) (lf 100066161770526) (lf 12013756563) (lf 12013756563)) (node (lf 133602945179827) (lf 765702107344224292) (lf 133602945179827) (lf 133602945179827)) (lf 1728711) (lf 13872496543863466164312)) (node (node (lf 1946329101) (lf 136351925076026) (lf 1946329101) (lf 1946329101)) (node (lf 138001528610995) (lf 9002803834970951778346) (lf 138001528610995) (lf 138001528610995)) (lf 15101305045) (lf 3408159))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13356032135) (lf 13356032135)) (node (lf 90067113590792198824411146) (lf 7231862342004387381256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 13893165191) (lf 15638257865)) (node (node (lf 96217938927759) (lf 94567664025616) (lf 96217938927759) (lf 96217938927759)) (node (lf 61027123585039) (lf 720657313769357326) (lf 61027123585039) (lf 61027123585039)) (lf 1071978770998050958) (lf 15973810352)) (node (node (lf 117110136316053) (lf 100067101294636) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 1062942981286101034) (lf 29140480991253) (lf 29140480991253)) (lf 5973286937) (lf 1024109)) (node (node (lf 8191210140627843104918) (lf 116562057658446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3557138461) (lf 882809985938522174) (lf 3557138461) (lf 3557138461)) (lf 1013431976714764448) (lf 3162411)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 950356287794053132) (lf 1351717) (lf 1351717)) (lf 140200551866551) (lf 1990891)) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 882780299124572168) (lf 59926672416811) (lf 59926672416811)) (lf 1044953874296258696) (lf 16846282987)) (node (node (lf 44531361898505) (lf 102264782405656) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010555477762724118670) (lf 8781532962685419290638) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 102762974726248130400632900) (lf 136905641320661)) (node (node (lf 1253401) (lf 123156980039726) (lf 1253401) (lf 1253401)) (node (lf 11437260579116744491030) (lf 1099008062188847212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1007643) (lf 211114555015264))) (node (node (node (lf 1409359877) (lf 3440975) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1062972118612672548) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1663171) (lf 15906709733)) (node (node (lf 42333143965709) (lf 11678277678) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 1062937482385784844) (lf 95119232770189) (lf 95119232770189)) (lf 100344237589254090412032012) (lf 15906676909)) (node (node (lf 88520417976457) (lf 13422362652) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879702673) (lf 9002749779680795328532) (lf 11879702673) (lf 11879702673)) (lf 680007) (lf 16712130803)) (node (node (lf 14563942553) (lf 112162400469046) (lf 14563942553) (lf 14563942553)) (node (lf 1482905) (lf 882795692287361060) (lf 1482905) (lf 1482905)) (lf 9224371956932425629850) (lf 3277077))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 1908903) (lf 7231763262812585050120) (lf 1908903) (lf 1908903)) (lf 125908377182341) (lf 16577847527)) (node (node (lf 918828891648401540) (lf 14228676692) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026184060967) (lf 8560081960708442816524) (lf 61026184060967) (lf 61026184060967)) (lf 1695823) (lf 140203773485231)) (node (node (lf 46731190542357) (lf 113260301500446) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816619585683) (lf 882795697656070180) (lf 102816619585683) (lf 102816619585683)) (lf 1630359) (lf 8389615675)) (node (node (lf 10551960982613777399830) (lf 113263120072776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001260109995) (lf 1062942977796210730) (lf 138001260109995) (lf 138001260109995)) (lf 794719) (lf 3522847))) (node (node (node (lf 9740205138888510980100) (lf 3211631) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 6494001586253917896712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 40136939708425) (lf 16712016101)) (node (node (lf 113810124955787) (lf 100065222246416) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403519221931) (lf 765699907113009166) (lf 131403519221931) (lf 131403519221931)) (lf 53331750412365) (lf 16577896691)) (node (node (lf 954862087250813074) (lf 113261241024556) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7852171301) (lf 1044931881311469616) (lf 7852171301) (lf 7852171301)) (lf 16711885013) (lf 8523833455)) (node (node (lf 88521357598865) (lf 139651802185806) (lf 88521357598865) (lf 88521357598865)) (node (lf 1423169371576303644) (lf 1098982770468323390) (lf 1423169371576303644) (lf 1423169371576303644)) (lf 843877) (lf 3326251)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 78070896263182) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 105015642808479) (lf 1597603)) (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 7315234859) (lf 1098953083654373384) (lf 7315234859) (lf 7315234859)) (lf 13893214411) (lf 15772246187)) (node (node (lf 44533509398541) (lf 116558433779736) (lf 44533509398541) (lf 44533509398541)) (node (lf 8781505959783715618958) (lf 8707908115977032499214) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 119311307415701) (lf 136905641205941)) (node (node (lf 1261056275853262868) (lf 100067638165556) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12819292339) (lf 8560054952304818077732) (lf 12819292339) (lf 12819292339)) (lf 1810635) (lf 3252619))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1062972119417978928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 97926681079912863791333380) (lf 16443613413)) (node (node (lf 95117487743115) (lf 918841538447507508) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 738667310071709708) (lf 130303739076749) (lf 130303739076749)) (lf 130305886871749) (lf 69826438094895)) (node (node (lf 792713258540826760) (lf 15033171996) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1450129) (lf 7231925398996240449556) (lf 1450129) (lf 1450129)) (lf 581655) (lf 17114783987)) (node (node (lf 3959660571) (lf 136351656640566) (lf 3959660571) (lf 3959660571)) (node (lf 136351657132184) (lf 1062939679261327396) (lf 136351657132184) (lf 136351657132184)) (lf 8389402717) (lf 3424537))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 1351817) (lf 765699906710355976) (lf 1351817) (lf 1351817)) (lf 8412670170696942895236) (lf 9076870068535266164902)) (node (node (lf 43433863553039) (lf 16644595832) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637770743847) (lf 855760900383555596) (lf 34637770743847) (lf 34637770743847)) (lf 100948774286038799349235726) (lf 16040960233)) (node (node (lf 83417800140907063963435012) (lf 10604216350) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8929061901273753084066) (lf 792724804620124198) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 6510288981) (lf 16846315707)) (node (node (lf 88521357615255) (lf 13422788680) (lf 88521357615255) (lf 88521357615255)) (node (lf 1126004372998013082) (lf 9002866888664269963312) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1843423) (lf 3260709))) (node (node (node (lf 110510650499207) (lf 3178869) (lf 110510650499207) (lf 110510650499207)) (node (lf 129205167038635) (lf 765686708812726280) (lf 129205167038635) (lf 129205167038635)) (lf 57729259970569) (lf 16712016073)) (node (node (lf 113811198828687) (lf 113259361976336) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155279) (lf 1071944681774759950) (lf 105015240155279) (lf 105015240155279)) (lf 53331750412305) (lf 16577880243)) (node (node (lf 1237015) (lf 11543740460) (lf 1237015) (lf 1237015)) (node (lf 12148170901) (lf 97867272945714) (lf 12148170901) (lf 12148170901)) (lf 15101272217) (lf 115457101795695841518534718)) (node (node (lf 88521290481808) (lf 139652204838996) (lf 88521290481808) (lf 88521290481808)) (lf 34638576148527) (lf 942187) (lf 3260721))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 90117) (lf 90117)) (node (lf 303139) (lf 139654620758136) (lf 303139) (lf 303139)) (lf 69823216705567) (lf 1990885)) (node (node (lf 110510650499205) (lf 3424633) (lf 110510650499205) (lf 110510650499205)) (node (lf 8633859947400709554314) (lf 8560081958509419560968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 128106595147973) (lf 7449976939)) (node (node (lf 7600842271574581174406) (lf 139647641436176) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 7231916388498450808846) (lf 105015105904783) (lf 105015105904783)) (lf 696403) (lf 68727597867093)) (node (node (lf 10268893331) (lf 100067235512366) (lf 10268893331) (lf 10268893331)) (node (lf 12148056213) (lf 107762877595716) (lf 12148056213) (lf 12148056213)) (lf 761931) (lf 1148555359906676926))) (node (node (node (lf 1597575) (lf 3539273) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 14966587472) (lf 12148056197) (lf 12148056197)) (lf 1144019321196298414) (lf 7047258181)) (node (node (lf 11476787339) (lf 13087473688) (lf 11476787339) (lf 11476787339)) (node (lf 7315267629) (lf 6493920523659648335884) (lf 7315267629) (lf 7315267629)) (lf 8634004080183119200394) (lf 13429788191944845590572)) (node (node (lf 10035389090457605734408) (lf 10603446300) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1369121227842879504) (lf 87970862989332) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 9003002018649834406036) (lf 1117027414004367540)) (node (node (lf 10805780631) (lf 116560312827956) (lf 10805780631) (lf 10805780631)) (node (lf 9076653868811560468630) (lf 792723699739787300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1826971) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3408215) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 6493884492663606050824) (lf 11879637157) (lf 11879637157)) (lf 112713432342661) (lf 15369543845)) (node (node (lf 112711552868493) (lf 13423108168) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 7010528436916257636364) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 130305886822541) (lf 16040943791)) (node (node (lf 3422724115) (lf 94568603549726) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 9002893894868871446548) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1777863) (lf 9372063017957968363702)) (node (node (lf 12550627475) (lf 113262180548666) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 792726998274670634) (lf 34638576115755) (lf 34638576115755)) (lf 8389369933) (lf 3440925))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 1908873) (lf 1098966279136378888) (lf 1908873) (lf 1908873)) (lf 15503794375) (lf 1621361843598311496)) (node (node (lf 87420906365063) (lf 83572547584016) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637770711055) (lf 1098955282677628940) (lf 34637770711055) (lf 34637770711055)) (lf 131405532684431) (lf 130857723297968)) (node (node (lf 117110136283283) (lf 9371729710346070769708) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187621) (lf 882798996190953514) (lf 3557187621) (lf 3557187621)) (lf 8120967257) (lf 8389615725)) (node (node (lf 105014166282383) (lf 136353133035596) (lf 105014166282383) (lf 105014166282383)) (node (lf 3959791645) (lf 1062946276331094064) (lf 3959791645) (lf 3959791645)) (lf 12986944728738600517712) (lf 3227943)))) (node (node (node (node (lf 155655) (lf 3244349) (lf 155655) (lf 155655)) (node (lf 1368227) (lf 122604673957896) (lf 1368227) (lf 1368227)) (lf 69823216607263) (lf 1990887)) (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 7231979435594699227144) (lf 26941055131685) (lf 26941055131685)) (lf 972888033719779464) (lf 16846266603)) (node (node (lf 26939175854093) (lf 95667712540696) (lf 26939175854093) (lf 26939175854093)) (node (lf 131404458746023) (lf 855761999895183374) (lf 131404458746023) (lf 131404458746023)) (lf 1728659) (lf 112434676557187077582389300)) (node (node (lf 10671546503) (lf 112161863598126) (lf 10671546503) (lf 10671546503)) (node (lf 1098977826827436180) (lf 130852622024784) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 679963) (lf 8523849825))) (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 950356289404665892) (lf 125906229502117) (lf 125906229502117)) (lf 565315) (lf 7852564549)) (node (node (lf 7453250302387237781643) (lf 139651063988252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315234829) (lf 792721504743063564) (lf 7315234829) (lf 7315234829)) (lf 44535388872717) (lf 15906726093)) (node (node (lf 88520417992841) (lf 12214255644) (lf 88520417992841) (lf 88520417992841)) (node (lf 11879702701) (lf 7231862348601457147924) (lf 11879702701) (lf 11879702701)) (lf 778329) (lf 8523817079)) (node (node (lf 10268876937) (lf 139650057355316) (lf 10268876937) (lf 10268876937)) (node (lf 1499289) (lf 9002812838871671652388) (lf 1499289) (lf 1499289)) (lf 2056395) (lf 3457297))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 1450151) (lf 720654014831771656) (lf 1450151) (lf 1450151)) (lf 125908377247941) (lf 7449927719)) (node (node (lf 7527046280383705464964) (lf 13825761358) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060971) (lf 7010555458514021908492) (lf 61026184060971) (lf 61026184060971)) (lf 1062962225558880396) (lf 17114718415)) (node (node (lf 7748434236364146507923) (lf 102265185058846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816485367955) (lf 792723705108496420) (lf 102816485367955) (lf 102816485367955)) (lf 2023635) (lf 16712114409)) (node (node (lf 10478164980977407000588) (lf 12483264570) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911211163) (lf 882798990822244394) (lf 105015911211163) (lf 105015911211163)) (lf 15101305037) (lf 3440927))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532267570048622626) (lf 738665111048454152) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 8486430125394151096454) (lf 1908967)) (node (node (lf 113810124972175) (lf 7527046280379342618640) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524510375) (lf 6493920524759159963662) (lf 97318524510375) (lf 97318524510375)) (lf 1071978770998018190) (lf 15839592624)) (node (node (lf 117110136283269) (lf 102266124582956) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987412517) (lf 801737501433020464) (lf 64324987412517) (lf 64324987412517)) (lf 8120901657) (lf 1024093)) (node (node (lf 8191210140627843104910) (lf 123159127523406) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389042221) (lf 8560172060188781084734) (lf 8389042221) (lf 8389042221)) (lf 1013431976714764448) (lf 3195179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 1004399483322499084) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 105015911243935) (lf 1925283)) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 3020251173) (lf 1044909887320621064) (lf 3020251173) (lf 3020251173)) (lf 1044953874296242312) (lf 16040943819)) (node (node (lf 44533509398543) (lf 109961363914776) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781505959783715651750) (lf 1044913185855504398) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 102762089264516544363790356) (lf 136905641320629)) (node (node (lf 13745439023113) (lf 136351119769646) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 6494019616045590200356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 104576584825608356753915930) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3457359) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 1062965521945559082) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1613893) (lf 16443580645)) (node (node (lf 42334217707533) (lf 13087653934) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125925) (lf 6272631652368769122316) (lf 130303739125925) (lf 130303739125925)) (lf 100344827885064449117683724) (lf 15906480301)) (node (node (lf 97316510998665) (lf 13690830876) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686289) (lf 6494019607249497178132) (lf 11879686289) (lf 11879686289)) (lf 679959) (lf 17114800375)) (node (node (lf 7969714099905612644488) (lf 113261912113206) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2039989) (lf 8560172045895129923620) (lf 2039989) (lf 2039989)) (lf 1810525) (lf 3293461))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 1450149) (lf 639585919246123016) (lf 1450149) (lf 1450149)) (lf 8412670172896167502018) (lf 16040911047)) (node (node (lf 1171471) (lf 15033720928) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 8707655913298387664908) (lf 34637904994319) (lf 34637904994319)) (lf 44535523106831) (lf 140203773452463)) (node (node (lf 46730922074117) (lf 116558836432926) (lf 46730922074117) (lf 46730922074117)) (node (lf 133603213631667) (lf 90170691551268) (lf 133603213631667) (lf 133603213631667)) (lf 2023575) (lf 17114816755)) (node (node (lf 10551960982613777399822) (lf 116561655005256) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 855786745484361882) (lf 8707908131370195288106) (lf 855786745484361882) (lf 855786745484361882)) (lf 778319) (lf 3178789))) (node (node (node (lf 9740205143286557491204) (lf 3244399) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 102816082665643) (lf 747672310303211528) (lf 102816082665643) (lf 102816082665643)) (lf 57729259986953) (lf 15638241481)) (node (node (lf 96217938911367) (lf 102264245534736) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015240155303) (lf 792721504877281294) (lf 105015240155303) (lf 105015240155303)) (lf 44535523155985) (lf 16846332147)) (node (node (lf 7822230218758660702340) (lf 116559775957036) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7852171285) (lf 1062946279820984368) (lf 7852171285) (lf 7852171285)) (lf 14564368537) (lf 8523800687)) (node (node (lf 123705863954585) (lf 123159530176596) (lf 123705863954585) (lf 123705863954585)) (lf 1423205655862738988) (lf 876645) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 1062972117136277518) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200551833775) (lf 8929278100447367282850)) (node (node (lf 9597722763) (lf 3244417) (lf 9597722763) (lf 9597722763)) (node (lf 3288703013) (lf 720654015100207116) (lf 3288703013) (lf 3288703013)) (lf 15772262603) (lf 9224444023324234301610)) (node (node (lf 44533509398537) (lf 123155503644696) (lf 44533509398537) (lf 44533509398537)) (node (lf 1450033) (lf 8781695092272004923406) (lf 1450033) (lf 1450033)) (lf 134704738771093) (lf 136905641074869)) (node (node (lf 10330573011789929414664) (lf 102266661453876) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12282388647) (lf 8707628904894762926116) (lf 12282388647) (lf 12282388647)) (lf 2056413) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 104459175329854) (lf 12282355879) (lf 12282355879)) (lf 97926681115941660810297348) (lf 15906676933)) (node (node (lf 112709673787531) (lf 12215148598) (lf 112709673787531) (lf 112709673787531)) (node (lf 792728653582860428) (lf 8560027917512914272268) (lf 792728653582860428) (lf 792728653582860428)) (lf 112713566560397) (lf 13503584176538450182190)) (node (node (lf 792721505079378060) (lf 16643981340) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1466419) (lf 9002812830075578630164) (lf 1466419) (lf 1466419)) (lf 974871) (lf 16577880247)) (node (node (lf 3959676955) (lf 12214829110) (lf 3959676955) (lf 3959676955)) (node (lf 1531963) (lf 8707908128071660404772) (lf 1531963) (lf 1531963)) (lf 6510321693) (lf 3473689))) (node (node (node (lf 2617368583) (lf 3162467) (lf 2617368583) (lf 2617368583)) (node (lf 1908901) (lf 792721504474628104) (lf 1908901) (lf 1908901)) (lf 8412670172895966150788) (lf 1908841)) (node (node (lf 43433863667727) (lf 1335420) (lf 43433863667727) (lf 43433863667727)) (node (lf 25841409253391) (lf 8707718963693170966540) (lf 25841409253391) (lf 25841409253391)) (lf 100949364644900102929465358) (lf 16040960177)) (node (node (lf 83418980840614172431630340) (lf 139648580960286) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8929043885775664726162) (lf 855775199403425830) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 5973385289) (lf 16846250171)) (node (node (lf 88521357615247) (lf 139651399532616) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126002723126591642) (lf 882802289357127728) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1827023) (lf 3309861))) (node (node (node (lf 110511187370119) (lf 3277173) (lf 110511187370119) (lf 110511187370119)) (node (lf 129205167055019) (lf 8560054936911655288840) (lf 129205167055019) (lf 129205167055019)) (lf 57729796874249) (lf 2040041)) (node (node (lf 6420178585566483398790) (lf 116557896908816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221903) (lf 6272631653468280750094) (lf 131403519221903) (lf 131403519221903)) (lf 53331750395977) (lf 16846315699)) (node (node (lf 2080579607) (lf 139649520484396) (lf 2080579607) (lf 2080579607)) (node (lf 16443154611) (lf 1062947379332612146) (lf 16443154611) (lf 16443154611)) (lf 16711885001) (lf 140204578824383)) (node (node (lf 123156108132504) (lf 136354475212896) (lf 123156108132504) (lf 123156108132504)) (lf 34638576148511) (lf 876611) (lf 3162419))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 155653) (lf 155653)) (node (lf 319523) (lf 17046683772) (lf 319523) (lf 319523)) (lf 34638307647519) (lf 1876163)) (node (node (lf 10268778629) (lf 3449251) (lf 10268778629) (lf 10268778629)) (node (lf 8633913990596238000266) (lf 8707655911099364409352) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 128107668906181) (lf 7315742763)) (node (node (lf 7600842271574514024582) (lf 10200776728) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458746027) (lf 792711605111881742) (lf 131404458746027) (lf 131404458746027)) (lf 1745107) (lf 68727597867061)) (node (node (lf 10671562903) (lf 7822239238048180518958) (lf 10671562903) (lf 10671562903)) (node (lf 16443154597) (lf 1062957274937262148) (lf 16443154597) (lf 16443154597)) (lf 761883) (lf 1148553160883421374))) (node (node (node (lf 1204363) (lf 3375437) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 129756533358700) (lf 15369412773) (lf 15369412773)) (lf 1144019321196298398) (lf 7047258149)) (node (node (lf 13624270987) (lf 1335324) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416781) (lf 666609716033650700) (lf 59926672416781) (lf 59926672416781)) (lf 1679437) (lf 13429720636300764741676)) (node (node (lf 79724190736521) (lf 11543085084) (lf 79724190736521) (lf 79724190736521)) (node (lf 167129056116752) (lf 1062937482922655764) (lf 167129056116752) (lf 167129056116752)) (lf 9002984002601856041108) (lf 9150688575524852891828)) (node (node (lf 10268893321) (lf 123157382692916) (lf 10268893321) (lf 10268893321)) (node (lf 1499317) (lf 8560081973902582349860) (lf 1499317) (lf 1499317)) (lf 1728715) (lf 3244301))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 1368229) (lf 7231754255613330292744) (lf 1368229) (lf 1368229)) (lf 125908377215173) (lf 9003074085041038983332)) (node (node (lf 112711552835717) (lf 13423370312) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 7231889365801174908940) (lf 1433647) (lf 1433647)) (lf 130306960629901) (lf 17114718439)) (node (node (lf 12013707411) (lf 95668115193886) (lf 12013707411) (lf 12013707411)) (node (lf 92487031319406406267060242) (lf 1071938082557263892) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 2023641) (lf 2039929)) (node (node (lf 12550627467) (lf 116560715481146) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276715) (lf 8560081977201117233194) (lf 105015911276715) (lf 105015911276715)) (lf 6241755165) (lf 3522845))) (node (node (node (lf 13355835527) (lf 3228009) (lf 13355835527) (lf 13355835527)) (node (lf 1044931881714614408) (lf 6272631650169745866760) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 13490512007) (lf 1621361843598295112)) (node (node (lf 96216999387271) (lf 9663905808) (lf 96216999387271) (lf 96216999387271)) (node (lf 61027123585063) (lf 8707908114877520871436) (lf 61027123585063) (lf 61027123585063)) (lf 1071978770998051014) (lf 130857723297968)) (node (node (lf 99516071190661) (lf 98967589650476) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187605) (lf 93469226434602) (lf 3557187605) (lf 3557187605)) (lf 6510288921) (lf 8389566573)) (node (node (lf 105014031999119) (lf 13691224140) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389091373) (lf 1071953475720052784) (lf 8389091373) (lf 8389091373)) (lf 123709890961569) (lf 3260711)))) (node (node (node (node (lf 155659) (lf 3277117) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 950349690724188172) (lf 1400995) (lf 1400995)) (lf 105015911309487) (lf 1892547)) (node (node (lf 13490069641) (lf 3416479) (lf 13490069641) (lf 13490069641)) (node (lf 3288703019) (lf 855758701360300040) (lf 3288703019) (lf 3288703019)) (lf 1044945627757707400) (lf 15906726091)) (node (node (lf 44531361898509) (lf 98966247473176) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403384938639) (lf 882783597659455502) (lf 131403384938639) (lf 131403384938639)) (lf 1744981) (lf 112434676543674628493180980)) (node (node (lf 12282224791) (lf 113261375242286) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 134151156957264) (lf 1499191) (lf 1499191)) (lf 1007691) (lf 8523817057))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1004399484933111844) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1614019) (lf 7852564517)) (node (node (lf 1155085) (lf 13087522846) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 882793497290637324) (lf 97318390292621) (lf 97318390292621)) (lf 59928551661581) (lf 15906726061)) (node (node (lf 97316511015049) (lf 12482723868) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702673) (lf 738671708118220820) (lf 11879702673) (lf 11879702673)) (lf 729159) (lf 8121147447)) (node (node (lf 14563877013) (lf 102266795671606) (lf 14563877013) (lf 14563877013)) (node (lf 2039991) (lf 8707718976887310499876) (lf 2039991) (lf 2039991)) (lf 1663131) (lf 3522833))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 15637815463) (lf 6272532570977943535624) (lf 15637815463) (lf 15637815463)) (lf 117111747289221) (lf 16040927463)) (node (node (lf 918828891648401546) (lf 13826023502) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34637904994343) (lf 7231916387398939181068) (lf 34637904994343) (lf 34637904994343)) (lf 1062970472097464460) (lf 17114718383)) (node (node (lf 1220629) (lf 109961766567966) (lf 1220629) (lf 1220629)) (node (lf 133603213615283) (lf 801730904363253796) (lf 133603213615283) (lf 133603213615283)) (lf 1728663) (lf 1121531563521933528)) (node (node (lf 1302559) (lf 139650460008506) (lf 1302559) (lf 1302559)) (node (lf 138001528610987) (lf 8560172049193664806954) (lf 138001528610987) (lf 138001528610987)) (lf 14832804045) (lf 3473695))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8560027915313891016712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1646665) (lf 136904835915977)) (node (node (lf 113811198713999) (lf 95667175669776) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015240155307) (lf 666610815545278478) (lf 105015240155307) (lf 105015240155307)) (lf 8781650092016033906830) (lf 1990771)) (node (node (lf 810731505810817156) (lf 109962706092076) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412501) (lf 855780696961564720) (lf 64324987412501) (lf 64324987412501)) (lf 15101272277) (lf 8389566573)) (node (node (lf 8191210140627843072142) (lf 136353267253326) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389042205) (lf 9002893917958615629886) (lf 8389042205) (lf 8389042205)) (lf 123709958095008) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 10773348927599370608674) (lf 116007872626700) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 140200551866543) (lf 1990851)) (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964965) (lf 1062924286098538504) (lf 59926403964965) (lf 59926403964965)) (lf 1663051) (lf 16040943787)) (node (node (lf 26939175837705) (lf 112160387203096) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781442908838841073806) (lf 1062927584633421838) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 102762974726248130400632852) (lf 134706483601589)) (node (node (lf 1261021641035644936) (lf 11677958190) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512784544503578646) (lf 7010528450110397169700) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1827037) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3539279) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 96762593935408) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 46734412161093) (lf 15638241477)) (node (node (lf 42334217805837) (lf 12080930868) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 6493992581253686394892) (lf 130303739125901) (lf 130303739125901)) (lf 100344827939109294114947084) (lf 1067481769849749676)) (node (node (lf 97317584773261) (lf 13825064988) (lf 97317584773261) (lf 97317584773261)) (node (lf 1450157) (lf 6567833605142233874452) (lf 1450157) (lf 1450157)) (lf 778311) (lf 16712130791)) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (node (lf 16711590041) (lf 8707745998485074772004) (lf 16711590041) (lf 16711590041)) (lf 6510321749) (lf 3375385))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879620745) (lf 8781289765007005958152) (lf 11879620745) (lf 11879620745)) (lf 7822338331541218279556) (lf 16040911015)) (node (node (lf 25840603766799) (lf 15033983072) (lf 25840603766799) (lf 25840603766799)) (node (lf 61027123601455) (lf 8781442889593360089100) (lf 61027123601455) (lf 61027123601455)) (lf 61028197556295) (lf 140203773255855)) (node (node (lf 46732801155093) (lf 123155906297886) (lf 46732801155093) (lf 46732801155093)) (node (lf 133603213598867) (lf 1044925284241702948) (lf 133603213598867) (lf 133603213598867)) (lf 9076798002143725928598) (lf 17114816747)) (node (node (lf 10551960982613777367054) (lf 123158724870216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126004372998078634) (lf 855780691592855600) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1040479) (lf 3195173))) (node (node (node (lf 84122371432583) (lf 3285391) (lf 84122371432583) (lf 84122371432583)) (node (lf 129204361732267) (lf 6494019600652427411464) (lf 129204361732267) (lf 129204361732267)) (lf 57729796874309) (lf 1908965)) (node (node (lf 113810124955783) (lf 109960827043856) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318524477583) (lf 801728704132038670) (lf 97318524477583) (lf 97318524477583)) (lf 53331750412361) (lf 16443662515)) (node (node (lf 954862087049461892) (lf 123156845821996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64324987297813) (lf 1071953479075741744) (lf 64324987297813) (lf 64324987297813)) (lf 15101272265) (lf 8523800639)) (node (node (lf 123705863954577) (lf 136353669906516) (lf 123705863954577) (lf 123705863954577)) (lf 11658900732827557789724) (lf 942181) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 116009483894820) (lf 12148121765) (lf 12148121765)) (lf 140200551833759) (lf 1876069)) (node (node (lf 10403029131) (lf 3277185) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 6493893502061884063756) (lf 26941055082509) (lf 26941055082509)) (lf 13758980235) (lf 1941613)) (node (node (lf 10035389073414974177288) (lf 136349643374616) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 26941189365777) (lf 738678309751390228) (lf 26941189365777) (lf 26941189365777)) (lf 134704470204565) (lf 134705544077493)) (node (node (lf 1261056275853262856) (lf 109963242962996) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12282388631) (lf 6567833613938326896676) (lf 12282388631) (lf 12282388631)) (lf 1810587) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 11745419399) (lf 5239505895649074839560) (lf 11745419399) (lf 11745419399)) (lf 97926681115943859833552900) (lf 15906676901)) (node (node (lf 112711552835723) (lf 13087719478) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062946280693907620) (lf 8707601870102859120652) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 130305886871693) (lf 13503516619794991923246)) (node (node (lf 792721505079378056) (lf 1015836) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 32439284441139) (lf 855765298430066708) (lf 32439284441139) (lf 32439284441139)) (lf 103367511432038938879508502) (lf 17114783975)) (node (node (lf 10671579283) (lf 139650191573046) (lf 10671579283) (lf 10671579283)) (node (lf 4228341811) (lf 792724799251415078) (lf 4228341811) (lf 4228341811)) (lf 6241820749) (lf 3522841))) (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (node (lf 15637717129) (lf 855771899257929736) (lf 15637717129) (lf 15637717129)) (lf 1630279) (lf 1621361843598311524)) (node (node (lf 87420906365067) (lf 1597564) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049810471) (lf 9002866868873060663308) (lf 61026049810471) (lf 61026049810471)) (lf 100949364644900102929432590) (lf 16040927409)) (node (node (lf 83418980840616371454885892) (lf 6641611587432091074604) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8929061900174174208146) (lf 91270203179046) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 8120901717) (lf 1144052310303654074)) (node (node (lf 105014166282395) (lf 113263388508236) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227823600260169882) (lf 8560172052492199690288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2089183) (lf 3326245))) (node (node (node (lf 13490004103) (lf 3252619) (lf 13490004103) (lf 13490004103)) (node (lf 129205167022219) (lf 8707628889501600137224) (lf 129205167022219) (lf 129205167022219)) (lf 99135754527527676485877828) (lf 1908937)) (node (node (lf 7600770206283894702214) (lf 123154966773776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105904807) (lf 8707601871202370748430) (lf 105015105904807) (lf 105015105904807)) (lf 44535388905489) (lf 9224480056519836713138)) (node (node (lf 3691192343) (lf 6862999539014284247086) (lf 3691192343) (lf 3691192343)) (node (lf 99517816152213) (lf 882809991307231294) (lf 99517816152213) (lf 99517816152213)) (lf 14564270233) (lf 140204310388927)) (node (node (lf 123156108132496) (lf 15033401440) (lf 123156108132496) (lf 123156108132496)) (lf 69823216705591) (lf 106994141370981130044981282) (lf 3195187))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 548869) (lf 548869)) (node (lf 352291) (lf 9372063005305799114848) (lf 352291) (lf 352291)) (lf 69823216672815) (lf 1876131)) (node (node (lf 13490004101) (lf 3539321) (lf 13490004101) (lf 13490004101)) (node (lf 8633913991695749628042) (lf 9002803816279254106120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 128106595131529) (lf 7449960491)) (node (node (lf 1187857) (lf 86871619387416) (lf 1187857) (lf 1187857)) (node (lf 131403384971407) (lf 8560081961807954444302) (lf 131403384971407) (lf 131403384971407)) (lf 1728707) (lf 66528305913909)) (node (node (lf 12282175639) (lf 102266258800686) (lf 12282175639) (lf 12282175639)) (node (lf 16443154581) (lf 127554087092304) (lf 16443154581) (lf 16443154581)) (lf 778267) (lf 9408965512754617893054))) (node (node (node (lf 1335435) (lf 3391821) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 129757338665068) (lf 15369281669) (lf 15369281669)) (lf 1144019321196232862) (lf 7315693637)) (node (node (lf 11476885643) (lf 1597468) (lf 11476885643) (lf 11476885643)) (node (lf 3020201997) (lf 738678309214519308) (lf 3020201997) (lf 3020201997)) (lf 42336231399437) (lf 110016824868412175078228012)) (node (node (lf 88520417992845) (lf 11677319196) (lf 88520417992845) (lf 88520417992845)) (node (lf 11879702701) (lf 6493992585651732906004) (lf 11879702701) (lf 11879702701)) (lf 9003002017000365523092) (lf 1103514964915290292)) (node (node (lf 88520954912905) (lf 136351522422836) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282405017) (lf 8707655926492527198244) (lf 12282405017) (lf 12282405017)) (lf 2056403) (lf 3375377))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (node (lf 11208532105) (lf 630578719991365640) (lf 11208532105) (lf 11208532105)) (lf 117111478853765) (lf 7449944167)) (node (node (lf 774698310208405636) (lf 13691543628) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189349415) (lf 8707628891700623392780) (lf 26941189349415) (lf 26941189349415)) (lf 1062970472097464516) (lf 16040911055)) (node (node (lf 12013723795) (lf 98966650126366) (lf 12013723795) (lf 12013723795)) (node (lf 102816619602099) (lf 1098959680724140052) (lf 102816619602099) (lf 102816619602099)) (lf 1777815) (lf 8121131113)) (node (node (lf 15944730714125) (lf 123157785346106) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 8707655929791062081578) (lf 105015911276699) (lf 105015911276699)) (lf 8389369885) (lf 3359007))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 6493992579054663139336) (lf 1400875) (lf 1400875)) (lf 15503843527) (lf 16712016103)) (node (node (lf 113809185431687) (lf 86871082516496) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026049777679) (lf 9003074034455920082956) (lf 61026049777679) (lf 61026049777679)) (lf 999912930287337614) (lf 15973843120)) (node (node (lf 117108257235077) (lf 810742499248603180) (lf 117108257235077) (lf 117108257235077)) (node (lf 7852171315) (lf 1044928582776586282) (lf 7852171315) (lf 7852171315)) (lf 8120901705) (lf 1024117)) (node (node (lf 8191075032088930599054) (lf 139651667968076) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8389091357) (lf 1098975073886928944) (lf 8389091357) (lf 8389091357)) (lf 123709958095064) (lf 3326247)))) (node (node (node (node (lf 548875) (lf 3350935) (lf 548875) (lf 548875)) (node (lf 1466531) (lf 1004392886252634124) (lf 1466531) (lf 1466531)) (lf 105015911309471) (lf 1892515)) (node (node (lf 13490135177) (lf 3359103) (lf 13490135177) (lf 13490135177)) (node (lf 26941055131661) (lf 8560145008904202862600) (lf 26941055131661) (lf 26941055131661)) (lf 8560262138234951729288) (lf 15906726059)) (node (node (lf 26939175854089) (lf 100065759117336) (lf 26939175854089) (lf 26939175854089)) (node (lf 131404458745999) (lf 8560172033800502018062) (lf 131404458745999) (lf 131404458745999)) (lf 64327135043605) (lf 112434676557187076642734132)) (node (node (lf 6715326495144419672198) (lf 116559910174766) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307680295) (lf 1062977066146562152) (lf 34638307680295) (lf 34638307680295)) (lf 614427) (lf 8389599329))) (node (node (node (lf 1089541) (lf 3408207) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1062965521542905892) (lf 1368103) (lf 1368103)) (lf 1630403) (lf 6778560549)) (node (node (lf 24740957921293) (lf 918828892922937388) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577771) (lf 87970326118412) (lf 130304007577771) (lf 130304007577771)) (lf 100344827939109294114947140) (lf 15906676941)) (node (node (lf 97317584773263) (lf 954865381221548060) (lf 97317584773263) (lf 97317584773263)) (node (lf 1450159) (lf 8560027921910960783380) (lf 1450159) (lf 1450159)) (lf 729111) (lf 8523800631)) (node (node (lf 10805780617) (lf 109963377180726) (lf 10805780617) (lf 10805780617)) (node (lf 16711606425) (lf 9002866882067200196644) (lf 16711606425) (lf 16711606425)) (lf 2056347) (lf 3178773))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 1368201) (lf 6493893499862860808200) (lf 1368201) (lf 1368201)) (lf 125907840311429) (lf 15638257831)) (node (node (lf 918828891447050372) (lf 14228414548) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189316623) (lf 792710505600253964) (lf 26941189316623) (lf 26941189316623)) (lf 1062970472097415308) (lf 16040714415)) (node (node (lf 29139004497941) (lf 112160789856286) (lf 29139004497941) (lf 29139004497941)) (node (lf 133602810945683) (lf 855774099891798052) (lf 133602810945683) (lf 133602810945683)) (lf 2023623) (lf 8523849851)) (node (node (lf 10551960965571011592206) (lf 112163608428616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 102816351084699) (lf 1044928579018293290) (lf 102816351084699) (lf 102816351084699)) (lf 123160135106764) (lf 3490079))) (node (node (node (lf 40133852274697) (lf 3342701) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884532266470469812234) (lf 8707601867903835865096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 57729259987013) (lf 15638257865)) (node (node (lf 96217938911371) (lf 98965710602256) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510351) (lf 747685508603494414) (lf 97318524510351) (lf 97318524510351)) (lf 44535523156041) (lf 7852679219)) (node (node (lf 954846693886673028) (lf 112161729380396) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3557072917) (lf 96767761317936) (lf 3557072917) (lf 3557072917)) (lf 14564368585) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 13825441870) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8388976669) (lf 1044939574134571070) (lf 8388976669) (lf 8388976669)) (lf 123709958062240) (lf 3260715)))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 1004392886386851854) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 140200551866527) (lf 1990819)) (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 3020251149) (lf 1071931485487497224) (lf 3020251149) (lf 3020251149)) (lf 5302231115) (lf 16846250155)) (node (node (lf 44531361882121) (lf 113259898847256) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959783715651726) (lf 1098956382189256718) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 102762974708232082422267924) (lf 136905641205973)) (node (node (lf 10330573011789929414664) (lf 139649654702126) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503480342) (lf 765702101975515172) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1810643) (lf 3219847))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 1062965522348212272) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 55531042086981) (lf 15638241445)) (node (node (lf 81000834017453136196747268) (lf 13087703092) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577741) (lf 7010501415318493364236) (lf 130304007577741) (lf 130304007577741)) (lf 100344827939109294114897932) (lf 1957999)) (node (node (lf 97317584773257) (lf 14227767324) (lf 97317584773257) (lf 97317584773257)) (node (lf 11879686289) (lf 9002803822876323872788) (lf 11879686289) (lf 11879686289)) (lf 974919) (lf 16712130743)) (node (node (lf 2080612379) (lf 123157516910646) (lf 2080612379) (lf 2080612379)) (node (lf 2039961) (lf 1044925280483409956) (lf 2039961) (lf 2039961)) (lf 6510321741) (lf 3408153))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (node (lf 15637815461) (lf 666607517010395144) (lf 15637815461) (lf 15637815461)) (lf 8412634141899923931268) (lf 15503777959)) (node (node (lf 43432789811215) (lf 16644333688) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026184060943) (lf 9002803818478277361676) (lf 61026184060943) (lf 61026184060943)) (lf 100949364644900102929465414) (lf 9372022478413690945710)) (node (node (lf 46732801187861) (lf 136350046027806) (lf 46732801187861) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 1062939682751217700) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1777753) (lf 17114816699)) (node (node (lf 86441664369572064459407374) (lf 136352864600136) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126004372998078618) (lf 8707718983484380266544) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 778271) (lf 3227941))) (node (node (node (lf 9731907719) (lf 3482023) (lf 9731907719) (lf 9731907719)) (node (lf 102815948431499) (lf 7231889363602151653384) (lf 102815948431499) (lf 102815948431499)) (lf 44535120437257) (lf 15638241481)) (node (node (lf 113811198697607) (lf 112159850332176) (lf 113811198697607) (lf 113811198697607)) (node (lf 131403519221927) (lf 87970460336142) (lf 131403519221927) (lf 131403519221927)) (lf 44535523123217) (lf 16846348531)) (node (node (lf 954862087250813060) (lf 136350985551916) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148170917) (lf 1098975076840013872) (lf 12148170917) (lf 12148170917)) (lf 16711950553) (lf 8523735103)) (node (node (lf 123705863905425) (lf 14228095060) (lf 123705863905425) (lf 123705863905425)) (lf 1564735) (lf 876647) (lf 3244337)))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1138823) (lf 1138823)) (node (lf 11611185285) (lf 122606553661476) (lf 11611185285) (lf 11611185285)) (lf 140200551768223) (lf 7315726437)) (node (node (lf 11476770955) (lf 13087408144) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416805) (lf 639588118269378572) (lf 59926672416805) (lf 59926672416805)) (lf 15772278987) (lf 59930564993069)) (node (node (lf 10035389090457605750796) (lf 10201563160) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1369121227842879504) (lf 792721505279934484) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 9003002018649834406084) (lf 1117027414004498644)) (node (node (lf 1261056275853246472) (lf 112162266251316) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 16577388723) (lf 7010555471708161441828) (lf 16577388723) (lf 16577388723)) (lf 1827019) (lf 3227913))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 720652915320127496) (lf 15503581351) (lf 15503581351)) (lf 117111747322053) (lf 16443547845)) (node (node (lf 95117487743109) (lf 12483584058) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 9002749775282748817420) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 130306960629957) (lf 17114718443)) (node (node (lf 792721505079361672) (lf 17046683676) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 63225878454323) (lf 9002866873271107174420) (lf 63225878454323) (lf 63225878454323)) (lf 1777875) (lf 17114783927)) (node (node (lf 10671579275) (lf 109963645616186) (lf 10671579275) (lf 10671579275)) (node (lf 4228341803) (lf 7010555475006696325162) (lf 4228341803) (lf 4228341803)) (lf 8389369941) (lf 3375389))) (node (node (node (lf 10134560903) (lf 3228003) (lf 10134560903) (lf 10134560903)) (node (lf 1450121) (lf 87970057682952) (lf 1450121) (lf 1450121)) (lf 5302198343) (lf 1621353597059760200)) (node (node (lf 96216999387275) (lf 17046986878) (lf 96216999387275) (lf 96216999387275)) (node (lf 61027123585067) (lf 882782498147827724) (lf 61027123585067) (lf 61027123585067)) (lf 100949364644899552838074382) (lf 15906709681)) (node (node (lf 99516071190675) (lf 6862972516317008347180) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929061901273685835922) (lf 1071947981517602854) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 5973385241) (lf 1024123)) (node (node (lf 88521357582479) (lf 116561923440716) (lf 88521357582479) (lf 88521357582479)) (node (lf 3959857181) (lf 8707746005082144538672) (lf 3959857181) (lf 3959857181)) (lf 1826975) (lf 3162407))) (node (node (node (lf 84122371432581) (lf 3375481) (lf 84122371432581) (lf 84122371432581)) (node (lf 6862972516324592599178) (lf 7231916385199915925512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 99135164195684672269221896) (lf 16712016073)) (node (node (lf 7600842263877932630150) (lf 136349106503696) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 96218744414351) (lf 765690007347609614) (lf 96218744414351) (lf 96218744414351)) (lf 53331750395921) (lf 2007157)) (node (node (lf 2080563207) (lf 98967723868206) (lf 2080563207) (lf 2080563207)) (node (lf 134702322573477) (lf 104464342712382) (lf 134702322573477) (lf 134702322573477)) (lf 16711884953) (lf 1148555360443678942)) (node (node (lf 1008894837821472912) (lf 139653010145376) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 34638576082975) (lf 1892581) (lf 3227955))))))
set_option maxRecDepth 524288 in
private def p26451 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcfc19e836d14ae013c116863d0c862a54548842b054a29e46198685046617f43f0888b10b90a961b08bf9009e31ac11383bb04120a1404f82a506891a7e635822704121a7c53c86a9151231c61dd8361077e2a341cc835906ae1bd40a28a9906e6295a354c69f14f231ac1e082268d3f087c1448c6b044e0acc1588a95148e0f8434f8a8906ca31c41b3833d14ae2a64122825b18e629cc54986490466187c3f386a90f371e6c437469f98d6089c1dd836104a62a041048c77028a295c1b98a990dea091412d835914e62a4c1c683990d3d31de635822707760d841298a8104120d5c1c6824504b60e645398a930d3f2a3432482cd0d3e0c8263ac8890fbd31ae102824514e522be62d826e84cf132c256896e844f089c13382b3115d23ae11a805b14a522be12d82530dd5099e63a822714f231943f4879304ce094c409cc6b1501089e1138a891026013c1b28a569027089c5448361041208b4320836715311a7e3fb82330cbb1e643f14345841208b43218a910c7a2a541298a81148e132c25688af11d5099e1b0825315020824144834504ce29e21a2c34504b6094c374434586c20a94144824514e631d41138a8904121a541418307060a294c546805b071e08c43ef87e10f261e5c40988610f2a1ff442e8345045a00bc0258053009e291c5488a57012a10ac0a18012868b096c549824514e619241138a890c3a18f43218641152a2a4454c842b0dde19742fe83450e0e1a7c002843c854b0a241298a810412005c04f822d148e18f41528a9498eb094c6388245186531ce25284ad18422a42638c2c504a62a04104824504b629cc16882cf152e294c34a80a318df0a0c15986ea90d706a452f428f885e0194271865308d5089e1b08209044e295c027886b045a180c5fb814506c20a3a634c68504d5319e1cc8a8c90d7089c52b836104a608244358a79048a096c6318a7318662a4c1c68c650c922fdc3f486f50f262a6443086210cba1d1452f81a907711a36345868d0b613196144825318ce2a02631ca790512094c6348a8090d7089c52b8145009e0d84104886b051e0d5a435c289028a013c1298a8104120f1413b8a8d10d618540168057048a096c5398a93059a1924625c23506421f7c44487f290d70514027836104122fdc147c3ab02d9089e1b082531502089c53c828f05120acc1588221152a291c0e483731532091412d86f514e62a4c324861f125a0f1454682cd06421fdc3cc88650f4719743a28720851f0a3c320837315310a3e1048361045a0a3c0258a4703922492147c04b148e094c1508a80844f0d841298a81041221ac1138267851e0a445238a95009618f4116422786c231941c6886b04b62a4c1338253048a30cc5398a8104121e8c301863d0c86089c625835b152a2a4425280250d0a12b41358a470fd2032c3c981070fe60c8a3d1c36118c62a643108649041208b400c802f0096014c1ad8a471522184421587a3094a12b435a8a9498c7082432086f5045a00641ad486b84ce0d8412982890442091412d8a7318662a4c3248c63152a1a1430f826b0fd21e4c430886b0cba2ffc3a2870515321bd43904c638512094c54082b9148e318c636c7e90f2631ae3f9832098cb099c1298a8118ca0a24634c24504b629cc6198a930c9208cc3f087970fd6319e631826b148e1a1415c8a9498cb0d84133825315020824122825b14e630cc549864904661f843cb87eb18c6291c025822d0c7a2a54342829104d5318e04b828f04d1313636d8a9490130b6453c82c505ca0b8c62643f18392025c14b83f104d2316c4044c61885a014c321845698bf14342878a9118bb10b4029864308b1316e44487e898b31f8444587fc899f04d452f44cb899e16642654c57893a13320b9c02108ca05cc2be849098ab1bd41ae4c5390fa1f5a628c6290076086a627c69901520a12457c0a30636196c457822d0c0218f414183070dc91e8e04b87a30f261f7c3f4823304d20e3419e83bb06ae2a223d1c7a3102602dc0ab843c989b294c54b80a30d2a0a0a625c61d0c7a2a54342826b0d4a1fa4444886a91d7291c18d8a530272042c4754c498b9215b42f44c47840e016c16d8234988b1e9c621c8910f8d040e29e87cb110a2112080c101003e040a392c6f506fe1c92620ca6b06de295a61fc0590c9208d261ec0a90b6130ee051868f050d30e632a86890dad30de2ec877f0b5613924afc28d0782257a61ac5390335208643b8820986729cc54082c714f130c62ec85750bd130462ec8c10985f176c6074485813e0ab40634483890a120c2aa4c2d8d2e0a0a615c3db18531d6c3ac861a984f2ff40f78c25837e00b2611c46308ca0902249c649046d1236249854309193086216851d0c7e116a60fc6210e8e198260ec6930d2216c2332c88d1071198e33285f10cc5306e2e085131833072c60bc83b182b22143e14c13892e12c2606c5750bb230342cc85e6982312642734c0f88c213aa606c4610bb2139a605c7570f0530262ec85cb0bcd301e24c84c6980b1a541434c03833a30063e388910f690f563e78859112d0f4e1ea85af07a52ffe34286a297fb06240de81ee861b0c341204581838207a2295c5030a56160428a4bfb83020742050c09d014216c25fcc6130c02013c11642df840e0b7c1df826a97ef05141ad4bf58406085a5f9c0490191) (q (ReplayFast.packedGroup 6 0x18c1af8a530c220b243cc42cd858a182432a8287152e0b2c53c42319502083c5398231058a0b3c61982d1059a294c54b8a8d01461a541e2828684632a0411888890fa6120a2fdc5f51525120e0068a6b04060a6c3cb8a9906f6120c54a8629042a085c620802f007e05143108a908907083c37a85fb06f6003453582031412282c31c869f0426085c620862f0c4a2fdc5488a93073e10b4028851d0906116234fc639001a29ac017803f007600e45488a57148e10b428e869e8f2f080c3168371042908c65398a81046221741b083790f2d204e54a876d17fd1a8e6358a95152e1a0c3514797801a29ac1018a810536295c01d881284631f7c0068a6b04060e343cb82310be2000462587f3042d312e006829b14d52176540820f001a29ac42e835706b61bd454c829b001a29ac31683bb04060dc410a87d710fa202c6254c5f877625f63b683f290bb2a040a2885c92bf12943524865897e116a42ec00d14d60a6c0068a6b14ae00ec1018c411027084c3f9c7d511161fd419047a384060a2c1344799850e29e23cbc00d14d6080c1c6839b046629ca113c097001a29ac5468203044e0efc13442278fa6003453580390406089c10945fb86f60e740a3835a844f089c53987eb0f2e1f843e9800d14d600e454685fb152a1af63148bf48bf70d840068a6b04061af454c863917ea17c4312823315260e3c2fd8a888f2b1b7c54947938ade155235ec00d06e229aa310c51d02e917ee37a85f58e961c821f8c6ad0c35089e11382511525089e3e9800d14d600e4101862504360d84105800d14d631041b1837115122a641cd86f517ed0036122800c828721f44324013838a070c016400d8c42217453c8a7304a630cc12d8a930c92003401b87931025003600683770c42089c4b2885d14f21a1c54b8685152a17ec0068a7304b62a4c32482531866081c15c8a47012e050c1f88a8d061e294c02d8c470fc2319c3cb8141028a1e5400943f1843e00341bb8a7304b62a4c324897d10ba094c6198a79040e089c10483bf18ca318c1f887eb071a295c3cb814517ee1f8430a823500ae00b20a1c00d06ee21741298c33044e25fa006ca7304b62a4c324885d04a630cc53c8207044e2a2400687eb0fda1e5c3cc87e10ffe08d400581430bf20f041a141439512050c10e822110ba094c6198a79040e29cc12d8a930c922a2400687eb0f2e1f8411a800b0fda1e643ff87e90f26218411383c1068617d437687a2828700343f687990ffe21741298c330c42089c35e895d12be0eec0a146bd94e6217453c820704a630cc12d8a930c9200343f587970fc208cc1c78a8d188e294c11a805710e21fa43c987f312fa1884540830f152e0c8c35e810709a2205c07e400d94e6096c549864910ba094c6198a790c42089c1e0820704d609a42fc8009001a08d462c8342806f081c3ef87e9046a00241364013802600dc52b497d98be25f45448c6d004a005c42e8253186629cc53c82070412096c1bb8a93045a19243018233071a0d6a62fc97d151231b4049801710ba094c6198a79040e188410487e10f2e1fac1368685152a18f41bb822c92fb024c42e8253186629e4103862112fa1f843cb87eb078209a24bec09318be31b44be801710ba094c6198a7314f2081c3108227041208cc11a8c47071a0e3c0058a53151a03bc1878a970d0e09b43f587ed0f2e1e6443887ff0d761dbc21283bb0686050c377822d0c822a62636c85d04a630cc6398a8918da217453c820707823192633c21d10ba29e410382090fc21e5c3f58c6698bf31bc539497d92fa317c639c21d004a21741298c3314f2081c1048c7318cf31941dd83bf18ce0d5a639c85d04a630cc636c62118da2a024beca7304b62a4c3248c5f043a0884049802910ba094c6198a79040e1884113820915120f044be8269038a30ac3f487eb0fda182c3c987970f3221843f087ff046a002c1a185f50f471bbc3d18a9898e31a1c54b4c5f94e6317c637c64904b62a4a635c76d1529317e049885d14f2081c31082531866317c1dd82690fd61e5c3f0822712ba29cc6238a5301360e0c52b8a4710ba29e4103822707e1317e42e82531866257e310822712ba217453c825315020ddc4af8a8898971d9c1f948b9948e2a542168a91099612b445c4bf983860f5a43cc6f51531217612d82530dd2096c549824514e61924102862104a62a0442e8a5300b60b3c625485d8d2a096c129820901460c1c637481783c6297a0a1c24514e60814113838507062a6452b86ef02860d0a3fdc19107711ebe10282c5046608d41c7805b151a0c0c529462184a62a04310828904a62a0410482a1148e012c11687af070a2a623d7c28904a62a041518a95051a29e434782090542291c025822d013e0a141dd87bd1522205c113862b048a096c1bb838314e612345448a57040a317c377814306861fec3c987af10f205741f7870c902f00f41c18a568f7b012c26180ce8f3b14342878a910d5310b434fc4c308b512fe25f84b90b61188631e82a315290db63ce87bc868b01942aa433f885a116a19ec81710ea21ea152c88b0fe9089e34f8c6b044e0eec1b08209054a19041168019009e315452b836515110a9612d8a930d3e31ac113820915320cf45448c7106e629e41528a56867b096c5498621048a29cc324869f18d6089c1b082530412) (ReplayFast.packedGroup 6 0x83c1bd86f506b502560a0800f00ce083c0068a6b04061bec1e883c906b629e4546836106f20dec1498a57153200ec316821b0fa622243f482df063d001e0a08067041e00345358a091416001c25284bf02b22a44523862f007e025421d83f308760034535803f0c5e10ac0a0820305d20b9410d850d0fb610f44278818887700341538a6a87e700345358203016e1e9443e87d705d2086a04ac093012e025453c8a53055e1a3c1bac2ef05050b960e48a5714be0de40d48170800f003c1dd806705ca001a174c20f001a29ac1b0837110f20d6a172c2af14f20adc5238097001a29ac01c828904061b7c36d8a93152e0b5434388af0fa5001e0078067041e00345358a0b000e0f143478a8d05ca0a0c04f80a3148e294c15386db152e302c174877712c50b96197806682b731d43e94007801a29ac53c8293000e00bc53c800f0776019c0068a6b04061b7c36d8a93152e0b5434387d311121fa413582dd02b5052630186110d69001e0a4809314f2003c1dd8067041e0034535820305261b7c36d8a93152e1894343864704de1fb443e87d710be0b54003803b0bfa295c376837917ed0b560068a6b0c4a2fd2125c4cf01a1052653c80670292291c26780ca829300345358293001e0eec03382030072025c36f86db15262a5c312868704de1fb443e87d7042d0506012801902920504144800f001a29ac5048a0b054e0a4c1548a4714f22a541e880cf02b312f426285b0828300340a28a57001e0d541a58149028200ac00c802500ce083c62082d5152a0b940ac8a990c7205760068a6b0076080c39087270e961434549815d0c4a1ecc10d884f0fb505660068a6b0076080c316821b0fb221d43d8815d02b21434287824b03222a4434583b90c76116430d857b04c2118c24842e58392297c5238135056e031a16ac145001a3104535820314ae31443eb887d1016003c166c3bb0ed20fca125ca09141614342878a910c762192118c2d902b7092c539400f80ce0034535800f041e0b941ac86f515320d5c0a28a5706ea08c41668745040618b401d821b0fb221d43d8814902820b541dc81c90322291c310815a85cb0e6c5398399151a0e34118800f00ce083c0068a6b0f2e2a6437a8c55004a051452b8c41007610ec2fd800d14d6080c312864904360b9444487d28f2f003c0068a6b06e224a40068a6b06e2266c1f389a88e170514330c04902d90b960068a6b04061f7c3f482330d020b141728a79180a2a5a241c7770d7510ee0068a6b0406180430e863304362a4c3e9864911121f7c21d823305b229e216ac231001e019c107800d14d6080c1ac83570c06185437a80190282051454c8a570c5a00ec1ba821b0faa1f64445887510c61ec40ae81590a1a143c0c88a91077211643a28261049611b45498a730c921982118c00d14d6083c1188066801f019c107800d14d6003c118c2a705260aa45238a79152a027c34782d4801f0034535837b153218b41bc8a5700760d84033820f0406086c3e988890fbe1fa4118800f09060d7c1c6839907362a34539868114f20ab404f82d504fe202434a870185de2a5c529864b0d47016c11c468185b20efc13582690bee002411c4483801a29ac101862d06c200ec10d87d710fa21b4012801914be04d424280c7019229e415b84828c4300ac00c80251412282c286850f15221a043108a788d030ab416a8c4f0c021a5c22d84c10b6118862878a91001a29ac101862d0076086c3eb887d10da188431d88128c43143c548850d005600640068a6b0c5a116c3ce8483894a2a543b686850d4d003e0078a468877083c0068a6b040610ec143802501460d7c529838d00b608da21dc00d14d6080c16282ef11d50c7e36d8a96801f0de452b81c904620034535820306f62a6431683610076086c3ec88750f621f5c43e87a50faa222c43187d31112216c033820f04c2092c1d28a9314e60d7c3248019005605040ae850d0a1e2a4418f86010d02116c22c84a508da02dc330800f0e0217f218fc50f1522143432481c9001a29ac101862d0076086c3eb887d0f4a1f5444588630fa622243ef831f016e129422a846d183d0c7e0068a6b0406024c0048097046a29e4162828685ab0ab4142423180ce0d841bc8a5706f62a64166800d14d6080c316803b04361f5c43e886d04621d1c54942d388ca00b2166c6ed001a29ac101862d0076086c3ec887510f61d9c3854231801a29ac31686dd0dbe1a8a0d6c42b0a1e10ea033ca8104620b3403382c50f2d019e1dd839b041e00345358067035a0904128865515262a5c31282d314f20f14546829b05aa1882169c20f001a29ac101828b05961a1c13587ed10fa1f5c10a821706c200ec5fb8a56835b0eec1cd820f001a29ac00a801f0042018c1ad8a5306c20dec54c84830fa61f543eb8889111621f43f487f5101606b453c82c901321e8a0d6c00d14d60a6c1e28a8d05a6317c18f8a95020e042c52382b5018d019e1dd839b041e2824505860b0c220d5437c86f5069a090454c8015003e01a403380630aaa294c0d68a7905060f141448a8d05a618820d6c00d14d618b410182c90516026413487ed10fa1f5c10a837514ae06b40b642df8d0e0b7a166ca8104620e6c1668797801a29ac14d86218fe6120a166c20f058a0b3400f80250482182c1af42cd858a083c16682410042))) (q (q (ReplayFast.packedGroup 6 0x18a431281738f2a2a520aec5f702e62a5c0ae8c4c82e7000c544800f151a0ef4162800d14d6080c04b8a730bee000c544800f151a0e3c3438a7905de294c02d82390fc2222c3fe85f906c60d0204bc2eb05ee31c453c40938126025c54b82f714e6192436e8a92812f192c3238a73049a2a4a049c093152a057404b8a9682bb003c54682c500062a240068a6b04060bc417b82fb14f229cc5298173071e016c3f6865d0471025e0498a95001e2a34162800315120034535820302ba222c3f5817314f20bbc1758a5314e6016c1c78097047105ce10183c3052a31a20aec00f151a0b14438848281271b7c549869f0125056e09480c6812f1f8c3bb887d10e61aea049c00f151a000c544800d14d6080c1b18093052629e417782eb14a629cc02d838f0926056c10c409380062a240068a6b06c6003c54683bd058a080c10d87d311121f7c3f4826b012e29e453982ef071e1a8c529403784720024138400f80062a240068a6b0406003c53982f305fa0c2c1848a8114f22a5c529828b0d0e024c3f687f110fa203c3eb886f00760d841b4836b14ae2a6401b861d0c5e18945488a930a3a1d2c394403780062a240068a6b00760dac54c836914ae080c10b802f007e1a7c5488a9512be3082007c15d14f2000c544800d14d60d8c149815d14f20034535803b006e1f4c5298889061e003c54b415d80062a240068a6b05da0c145408a970c961ebc3ef88890fa60a6c0018a89001a29ac1b1803b801a29ac1018213042a00bc01f803b007218a43168a9114ae291c54a8a99098630820a0c68f013e0ad414240d1854a1f52066c0a70b6102de066801701a1025e16282eb028229e204ac63f0e41003e343800e81271a1c170809904d900de02d82db0406024c11a85f10bee085404a80368127080c3ef87e11112222c3e987eb042a17cc01b40678a86151461b405790ea203201bc09905b609b2007c2dd0c9600da005c5c90a45001e05183748007000c1cd8a7307322a34007835106a60d1c1c68067041e00345358093016e29e4003828908760aa45238a95013e1a3c1978282800f02dc53c800d1882295c1dd8a6b0406025c3e987d7111221f43ef880b000e2a64005880912ba0bc4380400b855e0ab454a8a470eda07241fa400794ae00345358203000e2a4c3248233046e202402b800b055e0ab413b8a47117200b40e480550c7e057204bc00d14d6295c01d8c410406025a05bc00d14d6295c01d8c4104060a4c11888890fa6025e10d82d50c5a2a4c0038a988127000c1cd8a7307322a341c68067001a29ac101809701260a2415782b714f2291c16c82311112089a049c097001e00345358a09141602dc548817314f20a4c5058a0900ce003c04b80b7152205cc53c8003073629cc1cc8a8d071a00345358203046222243e9809305aa09845494093801a29ac01c8a470986024a0b9c63b079e0f4434784bf0d6902de04b8003073629cc1cc8a8d071a019c0068a6b040600fc05b8a79052605cc3e9888904631f7c3f4868082e70b543ca4141801a29ac149820305be09a454b809905f6294a05bc20f00060e6c5398399012e003c0338a0914160f3c1e880b70876291c0ac8092816f2a34404832f12c1025e001800f06a20d1c0068a6b152a0aa404b8a47016e05041338a90828309bc0068a6b152a0aa428e8a9906e20dea05bc00d14d6083c0078003068e0e741cc8351073629cc54a82310fa622243ef8097148e00e4101838d05521fa4546868114f21f6c42788190c520e7c5048a0b04ee092c1718a53016e14340a08a91085a014428c8345005902de0068a6b0406000c1c682a904621f4c44487e9073629cc1cc8a8d0fbe1a0453c800f04ee083c1a38351012e291c3eb887d0f4a21b417280b7094a12b4548842d00a2116c22a802d0c6a05ca05bc00d14d600e410180b7001208dc0068a6b0c5217dc352424b801a29ac1018003071a2a5415482310fa622243f4839b14e60e6454687df0d0229e40078273068e0d4404b8a470fb6213c40c824b04de2a4426584ad13150ba62fb823884df01440ba424b801a29ac01c8a950c5214340a08a910a3a2a641b8876d130108c60068a6b055218a4001800f06a20d1c1018097148e00e410b4141885612b421e4097809221ac0b640938092092a003c6330be9000e0068a6b000e2a54154800d14d6000c5238039000e2a540a0831f153218b400783bb041e080c174876d04361f5c3ec887d10ea202c43d83f503920b9452b850d06f22fdc376870c8007001c54a800d14d6050418f8a990c5a003c1dd80670406025c1568a7905d21db4342800304361f4c3eb888910fa1fa44368c6904de1a9c1628231012602642528a8d14a604a40648015102e03ea001c007152a019c04b82ad14f21a140a0831f15320ba40068a6b0c5a003c1dd8203000609bc3f6887d0fae085204bc007152a050418f8a99001a29ac04b803b14ae0de4174837b8eda259a04bc14105d2001c54a800d14d6050418f8a990c5a003c1dd820304361f5c43e880b12f9025662d87d2800f00345358141063e2a64316800f0776019c1018095000e07141e781c1078e29e454682e9052608c41bd821b0fa622243f482df04d22a5c04b8099148e294c15b812905f6031c1f9c01501f50dee0068a6b005e00fc01c8a91148e130c15b80ce863f) (ReplayFast.packedGroup 6 0x164a423c84b0b2514f6423853c908b211429e4843908614f2475c18103a3175c0e848b98aca178e2e885e2915f0f14140861104fe00941ae430f8ade173418741738bbe05ca003c20d000d223e1068c3a8e4b190439248898416308a43dc20d185921e62ee8c0a90e70834602422d841208b2229c42d08a5116621684588dfb142437e414b8a16052a120c20b048109fe106827e8bdb17642f645e98bb217a2293c5050a4d148628285208a4b141429244a38862128a22ac42d08a9115e216845689cf176c273446b885e11aa143c20d050d0a061068280850b08341424283841a0a0a274c5db09d113962ed84e489d7176c27544ed8bb613b23c3c5dd0f0d1dfe2ee877e8f0717743c1435d841e0d721afc20f06bd0d6e107835a86af083c1ab4359841e0d62438c20f17ed07b62ef81ec83cf177c0f341e98bbe07a20f5c5df03d51e062ee87808f0b17743c2486f8aea10f2353c40f0d4d0da639c8368828308340a0486d841a313a435c575181121962ef8bfc90bf063420c81ef8bbe07ba40cc819033114662ee851890bb118c2aa485b839e163c26c485982fa084e2b285d1033a0f0c10948418932133241dc6790e9920e620e82dc906705f41cb47cf82aa1f3a416c78f12f1207e2e485f2903b176c2308554901b1e2c4bd42d99286177c16c47c782fa08e2377c17b036e0fb40cc89650f6a0ea444889690f8e1bba28ec97312f219e4406890912f2171c28e817d12d20ea4405451d82a2144e2af857b0a0608e428e86ff0f6e1d34446854f1072122421985128ddf175c3d78bfb12f60fdc377443d8bb210f22f7c5d90af617ba40cc17d12d1205e41c888d0f6e0652409c5c710521da425b48118bb217ba126c45f182611fc1268826901b0ed4405c3ed12c92026133847c8c5b18b43a4480781ba038c016465d8ad6171c32e4803830a133a400c97712f21e3c4ba47ff83e609c210cc5d903e608623fec5d702f607423f7c885103d1fb61e181948f8b20443e2470d883e1c323d6c7ad11d11fae2ec81f50bd91fa62ee86cb0efe1e0c2a7873f084203b427543438bbe11841a140058bbe107400247e58bbe1b2c075877f0a9e13aa3f1c79d10351f6e2ef87da8fbf030401647db81f2303a3ebc5030a251f460bd814f0b821f3e38382388bcf17642f347c182a208e23dcc45f09011ece3ce87a68d47171435147b1815a04e23d7c5d708122fea01dc5dd00751eb64b780b7016213fc557451989f213fc4b8851912dd1e962eb840517f50dd623083748f4720443d6479d912220b216ac041018d067e10682d4832b067c29781948bd717640f985ea8e1b177438647998a0615740ab87070b821452187c505061d1e5e05884f3023d026628280988f2b1104265470d8d9a1e0a380c5dd0ddf1ccc3c046ed81d20802369c55f0a3912b628284ac8da3171405887b9182a072a32ec50302a2197235dc16b02c600b2353c5df031a07040f746a38162072a34fc4990b611a1e2e0815102f608e2340c59b0b3a0f5a32ec7030a2909c62ef82708c97039409e45958bb217aa16ec59d0b2a0b72316c6651101188603f80750059187628184350a2117f644888028bd715e42f545fb8da217d22fcc45f0bef2244420853c8beb1ce439e861a8be717642ba85e68be322542c0c8771065148e0a887030471147e037819c8a3b05440cc45198d96118424c84e4899f177c20b8580895b05a4291428b98520a2a249c5090b610a2e20683d707b20d4c14544838ac214042f1400b8a0a002a22dc8110fa110f62e585e88877221440343f583320f0e42a83bd910a1ee21cec70904710e3e39a87310c350dee29e87b5112221021bac6cb09c90b7e2e881bb0bc62144448817b07fe0b7a170c2e10f8d0dae3aa87530c350da628487530df90d162ee8757082e1e1a1a1c0eb09cd0d0628285cd0a450c7e2828522861f10fc28f42fd8a0a147a17dcc0103310bde2ee841f0d9a1e12119c67104650bd636886d30c350bce38987190c350bb61a383d285d30d1c1eb42e58d7e0b8e362861a85c3224442842df8f8e074216ec18d03d10b660df80dd03cd08e62af850304710b563478282856f224444742a58cf21baa14ac10903950a2e13d861a84e3103c0c6858084df19e4374403b882200ea135c461092109a6058806f147d099e41c824d911a2072125c885107508e628a8199046f20e444687b684671ccc2ee86670c361d5435f877e846321643e74227911a1f0210dc7c711221efa10cc1850b01085e2ec8c48842715942f14173837e07a20aec03f042d02662e6843f0a4100ee3ab80058e7e1e02001c00d14d60014540829b000a2a0416280030fe600ea04bc6290d49024e13a861a8007000c544800d06c629aa01bc09f018d00462a8848a801f2a3400183bd151100160078a8d00062a241de80031512024c54c86ef001a29ac316836b058a080c0ae8a79006e29cc17b82f5012e2a5c529809904e21fb443e87d70ffe217c1a180050022086c2fe82950c8e05ca01bc15d14f2000c544809315321bbc0068a6b06d6003c54682c504060e3c1a0880110ea1f943f7821314a60bec54b86870c9600da109c09900b60ba4138415d80062a240498a990dde0034535836b001e2a34162820305de0bac1788a5314e62a5c1c7805b0c960d0462c823881270034535815d0126)) (q (ReplayFast.packedGroup 6 0x25e428c851d0436085c4b9421b924a242410d88e90a3a220c4b6806f12ea25dc5fd817d02f625a44a183e712d525d628c851d184d220e28c851d0fdb15d440847ad844e072a28cc97512f22a54484892512ea159428c898110aa0ef43f6892512ea147410d890911061eb24b7c0b112dd31de20e81e898e710cc2584c7188061ff2637c04d08ad146610d851911d125ae138896a98db05ec06b819718d70ef43f44a97952e1452634c5bf02aa1c2428a4c6788660534290419d833a11fa632c41718c71d5c3c04c5f8f021dfc1fb86b703aa136c626c5810f9929ae0aa8238948f011c02084ca92f7131c026845892df171411388270396163c25848698092031a1a4c73b06921bf228ecc4d043623a44848979124a07e4535896f016e02c45fb897302a2291c28e89770f1221a44bd4a4792e625bc10d88e9121225b403784fd086a291c5528adf00861152434c5c70aea17cc434859b12e600140a887030f8e25a262dc61b18b3127c36084e494d7249410d88e91212172c62489770f12179c2f9897b0ada25b44b9806f17f605f44b483e714d531562818491091a117421988430cca1442628c1c103dd313e305871e84cf099c28847e98f9620c43f44c4d843608020cec5390339312e2fa877e983b10cc26544e1983a1384251480d88c2139a28cc50112da14644064971893a1322445c17d03391ec622f84d88ddf011c22a43f5893616c216cc55109cd086e626896f07ea1bbc484821b042e25cc4bc83390f6225b42778971184e25dc492865d106e310c445813d027601b40408bfb019e05e40bd82d88f630ce4046867d027e04f4246804d0136033a377c339043607d44a18925036e24240bd8979189617244b986ef0f6225da377c21b124a24240fa894312f2312c2e4897302a2157c2cd85d90ddd313610d85cb0bda086c2e581f5128624944bc8c4b843631244bb8339036e24240bd85e70ada25cc3d8c65d17f630dc41b806d18861ec40e74c498aee179a620c5430bcd30de2e3815118321972445c0d301d6250c400c17b036e073a10dc21b10010c964288c43039d086e4bc83f512ea24242dc8c49043601b4046896d09ea13ec4b8896f0932310449285651116034c075894302f606dc0cb8c01039d086e1fa83390cf6242409f813d015a034c1928971186e03ac4b6894309f605ec4b78925110606dc0e5821b039d19fe046867e989325d42dc832512e20fd433d8c3712da13ec4b7849903f603ac445467f8af619fc1354c41924a220e0a889730b9a220a61dc6c70dd130de046857b04d50c96484856507ea13d4278896d12de02344b18961086625cc19287d7107e0db43f64325811a25841924c358be2135a619c4350fae30b62578c23905620f2404c5bd086a20243eb495d831200b2394c49909c90fd661183f512ba085c6138b2312ee25cc4bc8703171a0e1c391c7290c061c8a613c5771021308e1fa895d042e0c964b9890902a22492068cbf501a20c92610c49709b1307e2c784d892bb20044ae8974983706240a54c1584ce11fa607c5f7106d302e32a8240980b10644164a578b8a054452b4bff8e7e1e025fec67d09192fee2b581510cba2a5e11b8196905b08ec18c43f592f2249448483f512ee2a5c4b9882d17ef17242b685e68f63034c3d84a978b8e054432e87030cca08e4429817b1302250c0fa8974952b1e3c4bb482d92ea0fd44164a9380a6190c1164a898cd60992416c82d12ed29ce24b84d6930316ec45c495d924a257448485bb0aca22e442a83bd0fd9206617e831f02d6115a3f6c909075a20621fac9090fda25d42b283f48fdb22343f643f5921226041fa4a3f80a2115a1fac9250fda242451f88b907ea2576484814f12b928fe2b885bb10d225d24bec49909cd258621f8962910715c40a6814f11060c7a3f6c97d124a24244b981510b82157c3f6896f12c202344b684350fae20f441f882106da30d423f47ed947e25f4492890912e605442e087ed117125f64b9806d12fa25844b74a57886a1f5c41f836d0da52586492890902a217042af8a570fae20dc41f866518861f1442985e312ea07d44a181b702f607440e781cb01a602b409c832d12c2101420583ff12d225ec535c03b12d5295e219843512c625b24bec97d147f25d4505c577181125f64be8972941305f4369497d921225f44c0c17d075a25a24bec9251212259e2e088b910aa25961de86d292c719fc246495f8d3a1b8a4aec3b312c9227631a845291231184244488d8ae221a2445c4e90d962032442c59909cd220e38d896490fb010c023852080c301842aa487788960bf243ac6390c761d342a7848890d317242f3485b895e135c3ce88248fd3174c42d47e58fca1fa23dec2b90f79213e2ef8c268907140c60d42df8aca0b7a21cc5d109050576317815c861b07cc49141d38bae074a136c20b061908d61028234840f081c136442b885610e228bc5030a2d0856101821489b3174c26c45158a061452288c5030a21075e2eb81d6839f175c0e741d58bae07523bcc5d50ef1137e2e984de89bb174c26e44d78ba6135a26dc5d309b51e7e43e879e902b222c40a47d591161f52415c87710551eae43b87aa908b2214422484d910a220a423c88d108d209e446882690932244424480f901e21a23d0c84f0f41212e43a889c8b2721342c948499092) (ReplayFast.packedGroup 6 0x35fe3c589ee99bf280c35c89ec944f027c66f4a1f944e0aa450f4c3f841e08341ed4205840a30fa6bec3470851284e09782f90201283e6be8a130536283a6bec2a7054228b23fec1bb0ff922ae3c588aa9af71e2c4fd4d7991ba1e2c46a4d7792a610d44a64d599ab2256a6bac403135935ce3f787b89ae30ddc1eb4d6f8c9e19543744d6d9296102c4e64d6b92061e2c47e4d69931a035c4764d678812260a6b2c9970f12264a6b1c9910f16265a1eac3d50ef1357e2ee85d91abe27fc4fe83b30f1227ea6afc5dd1abe28142ee8d5f07661e3c5014d5f8f16357a6b0c56113a5357e3c683b3140135764ad878b12a9356e20483fd129535661fd89cc9aaf01740824683874a10a204bc683012d355608380c89aa710044a24d5187fe265a02dc05b0c9208d26a7c0a310e532c62ac8cb09a9b197c1c9c80f0fcd0e461c9853b0721352e034806309cd33f634782af000d191e323862519fa352601c8bf49a8f0c1c141443d8af207dc21e4d4581f21a9a68ec041024a34726a1c6c708ce13926a0c5cd09321abc22584c6890f121c31a804708b1326e2798c9a982f145460b86a2910f156c4434d3f85020a1c04f82c29a7b011c31a848708ad34ee158804b019d34e617882829a6f006c01380c6978b2ea41538ad687e7027c1f980c8974b2e94146829b17312e965d28293178934d634a8cc095a334d4568829b157534d615382a1174934ce6998297054e2e6a699cac705262af2698c017004a05ba5cfcbbf05262e7a5ebcbd705360a8c5d64bd7973e0aa45eb48e98ab223a2697c0b1024534b65548293154d34ae4ba81ce9a531a541404d27804a05d2692c0a10092031a316c7070c5909b632a826c9a47136c2c185e29a4319f413545898b12211207ac0f501e200b268fc04d1a3b026c0644d1b813e0322027c04f00a6148268cc7cd0b021f2c2eb80d708be211468bc58909b11eb63d687c89a2b15b42e48d130dea21c468a47218dea18e43904d158e4218fc2904d13863e0bf40a2805102d934462cd859d07b1343e36687850f06151439e859b0a420c7c31f836a9a1b00540644d0b894200b2684c5ad03dd02662b78098986b15bc2484c2585061a5434786e696bf0b3c5af40498092013429048078d72117c24b8c350ef1062e677880719de07b40f5818b1849341e2fa87849a0b037c072802c8103020403b802c99c7012c6714d03813603fa2fdc7810bf61e0a238c50108e1340636586e899ff1db425a4cfd8cbe203c3ee4cfb8b56131a5a6c1c103d5039e23480e709cd2c860468bfc91032c841b2888096432c841b78b4c99f30b8445c4cef837a06240f44c1b837a306a433c14f19dd1e8631280d080e3197c03887a110cd33de0de85b099eb027c02080c899e7125c26d487f82aa21fa678c27307a533be2e0823892bb062c4ae4ced8586223c15d45f98ba617e2675c6cd0dc533a63f7874708f9332e2e585ec992302342ba84908c5b157431685148f8317040be87c098db06dc3fe4bc98ad601bc445439d82aa0e7258ecccb03ad221e2de8435192122061b18b1c90ff16fc11c452b88be31b228bc51705360a4c1538ac08a2f145c55a82971725145e14682a1156511ce56b8297179111be02786410459066e281846f106e20fc33285f706da22040cd84730e910bee0bd82fb0ff911c6037821288df140c295851708e2066c3da836d0bee221c237447188e211e42fb887f0e9131b60378c6c99cf05ec17d4ce5904e12d2671c63d057208b20ccc17d0331338621a87d6930b10242058984873b16fc1ce4c8f886a323a66fc2b5033d337613983d899b709e430d4cbb99761222352c79b0d493366366878499af053c0cc49798d961ca20bbc17b19ae25e20b8c177003205c266bc9650f9533562bd867909110e760be839c8f8b005c048429582f606dc2af81510b822a5c28a8837107e310c3e28295039d30ce2ad8c329803282460087ae99a7012c0634cd1814600b2667c0f909d9333636786e89997313426e4cc989ca331e2cc85e6998b19f43754cc382aa0662660c09f050532fe36784e8997b0b943bf4cbb808e0cfa65cc4310b6132de06d81ce996b1b3443c446f88de1d22659c0ad08661322658c5b50bc532be36584e4995b310c42884389957150c2724ca98aa607ba653c40501aa0752652c36b0efd328e0dd8ca187fe074a33bc04b045919be33786770c35327e31c86890c3532763ab83d68a33035c28c84da9937035c08e4c7181ae073a4bcc1bb18e1086e10d8978993318ec22b4c978e5a1d2264ac43502ae120a649c579181132363bf87810d6e0fdc64684dc8f5f06dc3d7453388b614cc0e741d1836e0742648c511184612da647c5bd1826308c2884c8d906a116c0e948839106073a56fc43515bd249631f8452901719f4248421b843624941d8880a9917026c0634c898eae1e1a643c54f0921321623084e49907125c4244c81809a115263fc5ad099931f6026863f08b129ce22f8a7298f7039c0164c7988b218ec2664a9583de03be07780f3005909b6031826c92ef049c273497585c2178a4b9c7330efd25ae2ef854f0a9225aa4b6c3530df925ae3c381dd0b6125a6321833e928713fc2f148578b02215a474c8e90a2924263eb88e98cca214c2f148838a721362247c433091d14761fd81bb11d514662c781ce8437)))) (q (q (ReplayFast.packedGroup 6 0x310c28c4d238f9a348c2c0852d09b921de38b857110ed364e0fa8d92814b16b405248758af621d22dac5590b6925b639d896c99c3156c6704dcb8d32372a0cdc5690335305e2e08c169a4b14146924d1989ee3462403c4ef100d295e2af8a56992b156c64a4a978abe2a5a126c4ef049914de29b87788d37126c34d4e6186fe1c9e37a87269cbf0f5c1ed83030851386606b8e1909b539763ab89729ca713e4729466d8cda118c24448e982aa23a2644c57b0cf2383c3a64415882a322272dc6cd12e539661398329057d2a7e54f8115160937be36a8dee9caf1e2c48f4d05866234126c1cd831405341668281389cab008c014842f01f6139a729c79d1886035c60fc1d503a614e460f4e5182f60752727c6350dc91d0e328874298f7012c63d4e4d87fe26b2725c49d015532e62838cb89c931acc2664e4784ba1baa6f7c0ed1bdd16d62da85109c8b1adc3744def893213a2441c5050bb612646a18dee8d3f176c34f458d8f3a310c2c8858d1105390e24c8da29c83176c24c8d43180e1abc35584929c7f126465f451981ae146429c84dc994306ec6504e3d8932321271dc4150bf5215e2ed8d43092516163bf87810d6e0fdc69181d30b0a163c2f1885709b538e627c85b70bc62144621879d1c69250e2db89429bdf35046f744418932350c2ed846118b2124c3578441180d124e30d8c29092538de2c285e29c6b125c719c0d7110538c632d8c969a471f34621858110a2348a650c0d5194138be24c82029c5b119c27548eb86a2052a325c3e3138d0cb6196864a830710140db88ea82bf060c0af81b29c57054428a44a7894e11f26cbcd970f0138a624c80e69c4f18ec19f42158c520852712c54309cd013e2be8167009d0e8e107820b074537fe1a38dfe9c47083c10683d29c430e843c04e1f81da1b3c27543338d660cca70ec5db093235046a18c290b62039c009447f88be13bc23f42e58efe36641724e1b8c7618e417e4e19906a116c0e74e17843a0cce19982c29c2b166c709c7810efe1b342104e11843a09cc15e4e0f8a9e15146ebc67d1bad383620589889c1713c406d8cf298e7125c6394e098302075a226c44d0991300e0bd8c03039d381e0588435090538160db84829c0711a46084c7998f21322622cc4503a5380620a8cf09bff10346784dd5811a04fa43ec06301f5111e21a8dd514e5012602480c8809f111c43e8049009e0152033c0670d9616642cd84e50a9e1dfa539c4ef14e5366e2e58d9b0e5137f600985b090ff098c5c3431f82f621fa04ac521012a0c7a247c45d091d37ee1398d109beb13c461044118d9610426bac4091ae937566ea8df49bf310d46fa4df78f4620fa6f6c4971bd937d62ae85bd0a21128e25185b09a43023c690485d8e82217263dc2b118f5104639f8411191137ce31d8452987b08ec13244a38eae30f41ec8699094537c62798c129bdf30a42d84ded89e61362299c82f106a14cc4234deb8a961dfa65ac4151969002e2b6800a9bd315d4230848a85a710bc1694de789fa048a08fc7a7023d32ee2308575197636ca6f2c63b0c62122220dc73f083633626f1c32f0d9e1b92622cc45023d019e36580670bcd378639f877e9bbf19f43724ddd8d9a0c526edc49708f9376611e82649afb0f6c6be83d89baf02342484dd58b0220f2306c60d0c2a1d0c6d54dd38136374602e80fa92d3014c4b44dcf813603ea6e6c6f90e85372e05482868b071a3c14244b78412083415d44b38966160c25b4dc9828a0de41ad4dc78e7e1e122a0c5410b61371635c80d919e5370e34782809b8316646424dbf8c7a08b263dc09f019503860708c7a9b7b18e438f4c4b8d96312a6ddc6cf01da13a23c9c5db08c21e4a625c2031a0216ac24f867318951ff61ff87fc9b731b5c3744c3d8bba1d5c61e83d89b6f21f40d94db5802a005c07d4db38aea09aa6d8c49701ae073c62684d89b5f19ac33a836a96032e9c1498bc68e0b2c04382870313452c064d4870713ed2bf657e8293160136b61428601045936ae21785070aa92f7e05c80bf00592a8e56b850f15452e865d082a917bd36a6248848b1b4f18d419f4da58afa023c0d9447d8a0616f442342678ace170c21a870304ce11f26d1c6cf190936862098b4c9b3f1cfc39c835a83d707b40f585470b3a17a26cec18d083207b26cdc5430bd1364e2f485430a8e139c2d681e699c316f4670487f8e1221fa66bc17d19ad02962cc80a49013156c40448758c6221d264bc56b192d359e2058d6691d316d44744ca78302329a445c56b111534ee2ee8d929a731a5469c4c77813e34ea634c18d18ed0dd62af8c68840717741ba415d84060572484c5590b6a24226a3c56d1a8d11be1c4846e9b330d341b445238b8e148a685c4eb09d211a46854d978e7a1ce41b582e50f051e4e282879289c316c4052c0a509c1216e24b885a9b2b23743c788d89b27141c217857f0e6615526c8c0d7162d363e2b685c905f9084610882a91a6536361e585b0910f13f44434cd59a7e0af2657c431085e32ba39bc42d085e33520c3c57f0a0e10bc39b81870aa9362e20b81fa9b13232421a88d08943038425084e69b0f1adc32d86e29a8f17242904a39882a318a518c0a30d2a351a516ca2d05360aa451c4a2d945a0a8c51846a9809a18ec3544d858d921b0c30d4d838f1628026c0c3ef13f9) (q (ReplayFast.packedGroup 6 0x328e06d8ca29dff172c3f54efd83ea085a740cd4708de363a71cc41d1d01307e20e8005031a38d229dc85102d90ade15b853b0ef11f9e2b084f5192d084610d82110fcd14a62db849709f2174c0dd80d7183e38e4294884683a325d40e84ecd83e63b3277dc8a707ce2372768c825106e12bc767c7650a213b362e585949a7702c45564cb9830a34ea0b6c4f11da100ae216801d0056351c0b68d8e831f00ec632818e82d31c6c0b445738bbe070465c43879a8e0e1c6c741698ae605a26d5c5d90aee36aa730cecd1d9d16862d385a10aa92ca606b87a70f2d281e5948d83140d0fc635883f09a1b19047304d038ba6125c4248d188fc7026c6868d0288ff117c21a849708fe1f8c26c482b905612c277cc1b90ad210d40588ef782a2120a77ac6b30dcd3bce19c8ef18cf61baa71fc0f91c7d3bbe2d684c69ddb25a4132416982d2149270cc71b0015326e2798c9a9a33209425a4c158b8215a460a8eb0908b1d3c403c72f080e201a2c5cd19108a162c63845318b8a06dc2ea849709e636c46388e190a621f243b888469d3706dc74d86a29b8f10746e34c6b8bee20dc6fc451f81ae13dc22f817b18d6147a773c5c3092e13cc0b080b1104a3b9a775c3f71cd13ba62a7873118b537de0a8806f19c237dc6974ee78ed212d267bc50b19ed0e0637a8380993f1bac64f86e89ce3026c5f94ce98b6e39c264bc5bb036e25d43d245e399d220c2297c65b0dfe325a0b6c71b02d9063e011802b031e36aa0eac40503a9073e0e788510a5e178a772c1f5184d3b8e21a824c9dc306ec17d4edf80a2115276ec1f7184d39a60db855f1cd1220e2e688828c5b055c2e0862c9db7102c76b4b1d836e2c7276cc81516193b5e0db82fa8a7b174c29e4cb18d723aba1e1c4f502aa32c41e181989da316dc2f14e779cee04026a6ceb51351311e27386d68727192432f8393188d189e14c8ed0840b192423c86271a9a0812768ced11692094c1518b609dab0244769c01f018d3b4634e8ecc82b7026c0ad4ecf96920a645ab4ecd85520a4c5b44ecb808e3262764c54f0e993b1e14b82a716913b161468aa89d870a2405b4ec181de213a75fc1f504e13af60b4800a85770c9c15d4ebb8aea331c6424c1f905e1f2460f4eaf9d5e3382634cc690b5e001275cc06f09ee047275bc45f09ee137275ac78b13553ace20982189d6305443eb4eaf906e1e745394ead8e66318a52bc17b14ad20662e4856d0e36363c58d88189c5717047154c9b816205843d38c9a9d570104048876d803e0322259c76d0965072e2e0815103953aa635c87789d4f17140588df09d4b1ccc6324ea383ee0cf2750c46d086a13f45578c811705323e2b38703191d3a7e06a8e9c895b1c6c2564e9d8816074a74dc1610f7d3a6665084ff12e936860aa82fa979703a46d04b1b8c6a1d324b2c9650f852c4e2a7848a962315ec2484b0d83821d5c20b83d894a7294c5894a5596362c4423c8a5494a7294c23c8b0c94f32f2c23c8a789d2f173421f84c68b131f342c087cb0bae117c06d858909bd3a5628b82bb04353a4e436868f019a0a12748c20f041a0f72747c18503cd3a36308835e8e0b1c1450089f50e12269a745c20b041a0c52744c987128a0fec4c14e878d9625ca742c55f036e055c17d41bf837e079a741c6c119092c7622f84f701ae2c72699c1f1100532a62bf8733030a177c0f985950b2e166c2ce855512e60a3c0f34a1383e60cf20d8c1e31425068e0d881a30aa914f622f856b0a7a0db428f4043808605d25d5c7c90f9a211c2c0853109bd075e2eb8831106a211422d81d687eb0fd430d483983e615e441c85e896eb08cc3a9897296bf32a43c3454d8a9a142c2d281ef098e133402680ee96b315dc399874c96771abc30d46ed83d21bb40f7462b8e661e120d6c62b03591c3e31a8458867b15e440841ad8a1e06b419e870e96631acc2654b2993fe1e3c5024af99b2a23524c8c99513221e3c4c942d785ae2dd45af8af885af2ca416b82e716b12ca657982d115dd2ace559836f06e20d8c59d4ab395660d941b98baa95672ca41b38b308fe3043455547e79a660aac14c8ab2840f1bc437c838a80131f9c3f882350012081a68fcd1f1a3a122a740c18d1ca638d62d781ee83ab036c0c081d48a3f15a428f49718b6e13fc45c4871908e224c3bc41bd837a079a08fc0d70a32047a40bc155102e0dd20b0c79d188606dc71a404f811615f42e6843f0132013c245816105a602ec4b84381870221c273fc021004a03fa73ec6b719e536de05182869a5706dc2b185bb1a55205620b81c118c621e42a98a3103dd1f86051827e82cf15cc0b38db68857188c102842b102a1f8255ec05d0122005c07f4ab5957a2ad2251c41703821d5c2ee84a29cf7138465447498e061d2273cc1f50fd912b62b984ac8d2f1a5c1424e7789ca13a423480fa957b0a6c15482a715a52ad655e82a305562ad255ecba705422af273ac697050139ce24b84f301b2136c3d987969ce313fc4ba8ca689ab14c426a88469ca71cfc3c34d9381d6364c0fa85990b3a139c2a881e683af162c0eb459183aa074c29c853b0b1e164426f85f10ef138de27c8e531a46214471b4e6f8eae1dfa736c3c510e539ae34c82829cd3054417d4e678f1626ea732c9f70f1627e2731c9d90f16276a71bc1d503a614bc71b45198f3a) (ReplayFast.packedGroup 6 0x3c141468ba2974f2e9c149829b16c12e9e5a5828d16912e6e217843109ca00aa5c9c21b16032c045c9828d05462e6a5c9cba705322e4a580c29b05522c023c6c78d04353d1e1a683b897f30d2c5fc4f458cd61ba27a1c6c90cd21ba25b4c09f16d13d0604f82849e7f3cf42724ec98a863b2279eca310d9e02a42734f3b8cd6186a79cc20d1b0a34a230ec5bd0c393cde373864d0dd53cd621784e700553616367802b1b0925960db817b12ca072a6edc5d31bb52b2627d81d088e711cc150828d15912b1e09c8b1d0dcd1e363c6828d05460a845634175804200540ba4b698082033a313c62716d13cce07584e89e63009400c80c69a4f005c69346418c8219da484c43509f624221acc35906ae184401282848e1f01343874f2f8636046c0878a9e971f2e3c5c284751711313e2ff8c4e9e5b09cc10d4f2b82f615940e8444988921232794c7331e4f3c4c3c04f25869a1bf2744c59b0efd39ee3328e2a9c9b1d5c6cb4a078d662cc40618333057e31746e58a068da3054436886d28b6b10cc2da432592e205ec1924d8f850602a414081c50b6128fe7448a3f07f210144a54a3f9c9a25222a5c54b1cf520ee2bd873310751fbe6c78a3f001506762b487ef077a0672492c4171249296e05180fe9497296c089811b1495296e52d811115e53c8e5b78a5f022a2aba790c6dd09210d3e1a786fc9a0f16ac2cd8cab0bd11d563a9875505ea341a171c7530eaa0b8a170c2e11e153c7e1d789989e3b055c0a789189e33246c3c7891c9e2b1e3c4fa4f139e2a3c4c1f38f189e372fdc4d14f199e263c543ab83ed13353c5e2b88f0f0e2e1d3278ac9291e261d5c1f0c3e1125905560aa89369e2724f44d487571e230f7c4e54f0f8c6a18cc17e42d985b207ba786c54f0f093c2e2dd843892bf0c6c4af42e385c6341a04ac56d0129194e329846a9e0306140f981e89df7145c10d4eb197ee05c24bdc49912f62102713c2c5064119561d2835e85670acc10d430b8caa0c2c1204deb8b4e37aa6bdc22b0435327610e821a845308a410d4bc78a9214fc2484ad3808e389a560c6250c92197a0d8c1b105f100d623c803494671b6c3bf4a29946628bc14c8a2894670aa41498a328a8314fc2a04a078b9a13323c6c78d05560a64560478d95a60a5c5e341b18e8a281c3c681b08c3b156c30e42f9940635ec50041a3825e078c0fc81a305f106c63c489fc8347078c09781b10bb607f464e85790bce16642cd877d0efe138c0d142e185c2328256fc4fd15bd1df62a7877d09c93a0e39e873907e139b62cc84e481f7028c07d4a9189fa2a4217cc1e305f20eac2144e6b93ea39564fb878913f138ee4f2878913cd37e64ec843513ed36364f189e10f1e279264ec597025e078c0fc81fd0af2179a58dc3cd1b192b360a2816e95472a8c56649258382327229ac453124a2c6a0d6c7031bf100f601e81ac89ab1d5c71d442b8a6a135201ac03508551d262ae8748833315ac0cc452b8ad214aa6a4c55f1d610a7614e8d489c6f035c71b4dd3824a374a715c55f1c55127e24f8e829c230c1473645a588623842052c5a5014902a60548e6a90ef173443b4caf995e00aa18ec31d04350b963ab82e49b6313cc6d84c338b7a30ca199c0c30665384672a802a865b01dc1964d95835e09920e8c5bb03a1353e0208c8a92db1d644b64c99956a31ae161821a986b013435484c3186a326258ec3071a9d18364ac89530e06255a1a2c4cf0aa60d120e3c3271c2100ae01587451b2a237401581c7114e183446a8bf711462344466c7030d0d183646a88cd038e229c2bc8ea311ba227c7738c09119115ce2ae85030ba6117c635452b89ee14aa134c57903f1071e77d81c711aa00ac456860d0ae62c72014c01d0046024401480c911462324453889f04d223126d5c55318c915ce0bc88a311ba229c29188d10b9215cc3ab87fe963b22b40148023163a105c2678c5103ea03fc43c830716192c76780802a8fff1e24470460d915a177c0158745030a3bec58e8dab0af21ffc3064dab838e235258ec8ad1df6071c20b821911a922ae396817d0bed148617e83890a41149e1be837f0a4d164e6788dfb07021482258c06d0239071e01587451b29063e539882f104e171424b85d3086a3abc23e81c7096100ae01588ad11b222ac2bb85d9119a3bec2c988e10e663ab47378dab031e0fdc35b873702f23b7445388c5163a227a2c9c8ab1e1a172446885030b66229c0db88cd0ba623743a785cb1192125c2c9824b11b21cdc78588c51dba36242ad8eb111453c3646c8c4911553c2e466889f1156236450588c91dce229a784c1b703a50f56204872f07aa1eba556c62716e500ae78488d9115610b400e80290046282c39b80c9113e232446288a701622ab40f988a3005602440378d8914892ab644f88c9016210b410b8d89155922ae45588d49e1322ac46c8ee511a914ee2b08a730f3a14ea455c8d911563bee77d88c09d3b036c74e48ab915632dc783c733147122ae65b88ab1e0e1784283842f0bba1ccc0d181fa915700a47838023020a233439b88ab115a2bdc06d88b29157233427a88c4915322ac4544f079d4a32de46e878b11c114660bd81b7196d073e2dd81b709f2035c6918519039d25d627a89749e0b2f0c14d8b969663030c5984f03866e086a74bc6b31d2d3c06470878911b9))) (q (q (ReplayFast.packedGroup 6 0x2fd65fb8968958324f449d8789127d1e3615f878c90fb24e449e878b127d218e0f181fe90c3240447f880f8f1e23f2352cd631329115e23684568d2f0bfc43e4625841a30a434b42f185e21a541568cc080131a1416386a5001108d60d78200800318943248ac110c2218c63a87d5046a00045fa465f858e192432f880f0011198e31d8c6e8287050c3314e0d929a38344ed4faf8cca18723c1c41f0d9a1e0a065c28901953eb6496893f07fa24aa7d5c0d912693ea6496892707f224aa646c185191936ee6dd80ed0d9e13ac620c599188135a67d48d6901aa036c47c4fa991ce254406c89449f4f1a3c6e580cd050d3e964968403127d3e8e493892d080224fa7d0c93b0e0624da7cfc497108d3e762e285c713c935de6bb894e9c6727144e487031395211e2eb88470f9220bc7194f9b91ce02c44a74ed580823b527ccc99f086a26727c0c0af016a23da16ec40b1d0907b66148f8082cf10640c282dd02ce07b260ec0ad18393e5e06c87b0843b087419a82648443088410d45898ace16227aeccb503610cae1958f5c9f2b00ac0758f349c9b0a2476c4d25816e17346924c61802e39322f1c4470bc629ca1a0c34118c13e4e19b80c3027d3e4624c86d69f1f17042e289de9f1b0ec40fc4449810611227c5c6651dbf10cc2cf46ef8dde3b7c7ad423f847e3d2a7c4c1f51b553806700821a95bf02c456f4e4d893a31e219dc417067639327c3c33b04353e160a6806d1eb5323664685ea83db06140f64f839e761f320f6c41903d931ce6398d469f03336c1ec4e9b89e63a6a6d8c1b71b613a662db8e989a172e6c6854c578176315a792c339198905862798160999f10bc66743dd8eae0f726a7c7591e4935260928d4e8b3f17046a4429d8c4a0a72052c59f01493dfe36286bf0d9600ac30d4ee98d9621e47998ea18b561f922a6c5970a99164e6ff85929b43143475047358e6a3ba2647c55f1b4122ae2b588aa831f13bc0c74c5b89de323a024c5c90ada0b0c15e809f00911d063a08c5a85a70b4c2484c5b8a9e1cec62d41c5838a12742494f3b8b021ec20ebc1d70f613ade39c8e129a1f107c2fd40ef883e1b3468780ef0f05048e03784f702453a461a58c1a8f671ecc75c4e838d723ada6b8c6cb1cde3a0c37347b1892e1ec2667c6050c2a333a3aac41f0d9a03a43c144ed9d2235c433a8f3a81df05ac0b180ee886310bc21884ec8bf71d542fd4f7d8e6619c438d87110e663c4c65e4e5b9e26396a7acc1f9042d0fd600983f499bb33740098f588e2f07dc10b46718ae21c5c338874c8f6313bc3d84cc79b320bd617a8414997f03e46638cbe9ebf39fc432487783e6085a1fac50510ee173461483f49c931acc10d41e781d21fac0fa859d1022151c0f34b31991a17a223fc55b09de11fa437cb3110de3d7a6fbc5cb1c91348627e8df69907174c6414495892a131a2bec57d1a413dee35584ca9ef31cd439883f09cb31acc72c4ccf9b0a10c4667802a9eef0cd410d4f759662086a701c6790af622426b9c197022e072a4bdc5cb12f5337607b8e02857735cc3d44273843a09cc15d47af8382104c66e41038e5e17543d7818102051bb60e084130dd9308622f84ef0f3a3082703c55b1c0d3dce0f988029013117c27788089ee307d46344f278b96210219dc33506751b4e20e873f074a3c9a11bc5c10da608dc6a44f6f90ca0d6a78ac005077138d61008daa90f3105c43c4785883e0c623c1c7850f06154c71a4f0198ca105c2a98c5087bb105c0e083dc9a3313cc68c4b93857a2e4a776c3391bae2c8404688891dd91b5606d84f50b090bd636a802b05e939ce7898004864f0c9c10d4c8d8b3a079a4bec0eb12f914e624b80db191a14e462f4c039bb61f22297c41f072b17ac2ce8f0086771ac433a86ea863b3dbc4fa898f063a254c7b18e551e2a24640bd81b70ad6019c01d89e9136a146406d84050e5a1f2c17d8c03109a10ec0a6815500da0e5c1ca89a3045e0cec297821b1cd70fbc4fb452f866a0874132852f07150c7678a8e6b1ede263c4fa88d1119e246403389e91ec6105c6d5803b10f2318c72681f5136a1adc2a288fb181203644ef8d171ce6274c18d8f6b0639345e2e9856b179213dc22f87b50f3a345c4554f6f9cd632d47b1cf6313893c5678a89f29d6f036475b4bcb83ea2f2a68dcd1b05793db623186d69ed71ac433986ea8edb00543b64d198162171424b81611a313da62d585ad07ad365e06b845f09ee3232387c6eb098e1c3c26642e385c6365a0f6ccef01de07b27b3c59b0b561322243c6b31662121c3754f65883a0b8c0024f6387ce27da7b0cf1312e532b66568e9e96771aac59d44ed89da00aa7afcc5d06653d7635986e29cb3030c72c47df81761f7a6b8cd7104c93c5678a89f69b5736ac267454b8eae07042ef841718ca152c43c448f9bda123c6094abb9eba0aa41558aba9ebb2b941538bba8a4331842904f5b8af207cc0c281b29eb3172c34f4f1d917e236c1f388a49c5b1b1c71641559e3a05544824f579ea63d561f483eb12793d4e4cd89a907ce24a27a8cf350672020409e4e579242395c48d4f4f9cca27ca7a4c7c112792f162ce83da97532ea414d8bc497532ea41508abe9e0b2c9c1b98ba880e33c141498f4880b3016432480709e9b0a4c53a4f3588623cd201ec74700793d2e6c283129e93) (ReplayFast.packedGroup 6 0xfd2138c173066a09c41dc433586f60c3c0b9827119aa17846b583a3077a21541f48f0b12e2086c7d88d630cf21acc19a42718bc20c3c100817304e20fe21bdc5e1061e08040b9837b07eb36ac1fc437b82e63532187c173061e3c4c78a8173061e1ccc63283f8861f11440b985df0b76178472b81b1196e373c1fc856509ba35fc1bd8e6507460ef442a88b902da13d46b1830f1f610e8e2b28d4d0746335c733437b8bc2395c6a683f50a06178472b8d4d03621e2c1bd89bb08be1f047d886ff191113760b98d4d0bc2395c1fc845109ba358c2a585650bc206c42dd878b1376335c1de8855117219fc27d8fb089bb07046e78cb70bc2220c4be8f4f08ba140c1bd83f5940a0e744de437b8aca17443c589bb02fa335c397837a861f2584187843f00f2020c388866d07e911460b985e1031a335422886ed0d4e09c406980eb025604bc2f081b10d4a35346bf84dd1f6219e415286e90d122c4226ec4f508be2604428879d09ba1ae42a5c3ed140911460b983f99ea60fb478843a39356335c4de42138e5e101c7544173999e05cc2f082011dea31a46d583b30b762be44308ffd1e3a173c76c85630f1e05f44e584710372400c1d1831d01de26441fc80611b1a250c27f8851042617f4036867d1e1a20ca030c6b3061e3a5c38a871d0b56372c7bf8060874705f42f08a090da21edc6c686b310e50cd619a86ea82e7333c77a8caf066e1d541d183b31c2e3ba47fd85e11b1a152c18e8173083a1f1a0b9ccaf0776105c4928b0d18ca3c046d5827707ba0d2c2a980e3024e04ac17181730d7608ac22880548f8f17847e5898110a21e742fe8991169a3c748018ffd05c60fdc2e7878f10663fdc4f745cf93920f9c50043a3831a00ec39f8b4d0745152e2f08e171b1a3ba43aa8337195e16ec28681510b9e152c5a68f1d1eca3ff40be87c70ece259c27889ee9c2f1acc0618e16a00726fc1f389d8a00327941f389c09fff1e2c4de4ffd935a0f9c4dd4dcf9b9e237a7fdcffb123a1e3c48f4ffb99aa3a9476cc91107ce247a667cef51db2333a77ac5e11ae30ecc0d84cd58bc2395a667c21b183b0fbc1f189ca969b180411586b119a92c4e3b387c090e7199411381cb183a167a1a2c345169a2c32415c5c71055178e27785e2860b0c14439485b866e3bd214fc4ef10b5025e14f80968cdb15ec336430985fe2c4a0dec7310379018e18480628cc7130c331448f89e6123a0e2c0270389153619b8d708a0f141c2a640ef999e03ba503c337140d36862528da090df085c4374487866e121a04ac5c901293fe628b858315693fde3d882e70a753fd61d389bc9fcf04bc3734d6189f22772198c3310dce1ba43338b3a998f15646b042f58e660bd43898cc687bb083c10683dd117d1df624c877c82e7213c01680dd040205ca20ec56f08393c36117821c883b02346eb867d111208721d1c41d07463d923bec6cb1e1a1df47374f0d8d963c344bc4d978b36365a610c9d912023f9c48f45e3886a156c22f85e290b710d42de885a8f5710d42778b8282430364279888b0f6a1eec2fe879d0f5620cc67982d1024120f6610882490571d447fa458f907a163c4154ff5837221227f9c3b503f13dbe3538f6e9fe322746f986ea895f125c22f84ef0bee20942574ee38ab63b8a7f7cc270aee19e40d7826a9fdb2fdc4fa4fc78a1a05447e3485b88be216a6f3c06f1bcd3a765fb8fe0989b3a0c6268e9c8fd306ec496458b88be159c2eb81810e5a162c3f44feb8f122482535c17d14d5250618e89409fd3248448e8789123d3f9e4f7851f12b1219e0be8866982b117c03784f718293f96495853d82fa1cb429e4fe3800a26ea6fbc5bf1fc5356e6418836832f157c0a88196895b17242564ae3836e252a26bc45d09ad2a665718a99022a2f9a6a9c4031aa50c7e47388fb11c623bc18f89009ab3356c6ac89bc9aeb256420489ba9ab735d46ad4b4d94622d326adcd5b129120ce3968832817b127405e8df69dc716f47714a4982322922531cb8d16ee046c5314fe38b86277a51ec113023228f254ec11715393f8618e89369fbf23fc4eb84fd13c5337e66f89929c431cfc7104fdd83622be41714fdb8c7a0ae435a40b7857202da7e5cfcb09f613c44e84fd983ba07ea7ebc4f309fe27aa16dc5090ea621cc3c0403585b600d27eac25902713f4e12c813e90e717743bd8872828f051c1ab4dcf8f16236a0dec5710e221d320c4c18903791f163188dce803f007c3e24fd191a6235c3c788da9f97275427789ea9b9f17d47e54063824e018c0f18dce9da700547694fcf84c61baa7e6c09f0562334a564c56115913f2e6d7877e90e716c458d80a710e51a6e1db820080c31dfc34d85f480bf017c0304d2b830234aa063c289018d3bbe2ce8eee9f9315c42bd8c5c9f8f05544864c7f8b3a31fa7b6c18503dd2c462bd8b1104d63db27e2c1fd1cc12c4e0318a5a85831514589421185820842603c5cb180d3f0e7d084469f833e8449e4fbf89de24d27decccb04d23022140c28905013eee0d481fe9f7327f44db89a5073a27ca6bfcd7f13e135ae6b589008def194436b45a18dee16827dbc9010f1223fa623cb1d0d2a372c6234fb58e523ece2a18c08994b150c2a2865919491a5e0518696991b07cc6464fb19cc627526b1c9e513ce1e2c4f04cc1927624e4637c78f1279)) (q (ReplayFast.packedGroup 6 0xde144803683db07b410d4c2999e2086a15ec2bd04353096676821a89bb137410d4c199c2e086a138c27104350cd619a821a868b0a241a2406180c2086a60bc2891da9216e42d821a883b107410d42d585120b5205ec0bd04352da61448b6897ff0a2469b4bdf85123b4a434c28910d11896144862497a70a24692421d843a086a5e0cf9304350cae195821a84e709cc10d40498092086a19dc33b043515362a6821a91ab235410d47af8f5e086a437c86f04352efe72c821a833f0a240cf4bbb9ed6086a243c48704352e761448f3c97370a2479c4b9985123cfa5bac2891d011906144864096db0a246694b578512363a5a6c2891a91281e503821a96770a24798435985120d62599c2891d25160e14485828b27164c10d43f187e2086a0adc28902b52a4e1448a928cef0a2433b481585122052580c2891ce91f8614487e081530a2405443338666086a57dcdfb0435071e0e3821a95f337fc10d4ae7851236fa572c2891b85229e453821a958b0a246d64ab9851234d2556c2891a5128c61448a30954f0a246454aa385123092237c28908dd22be14488ae800f0a24003486d851221b243dc28910f50ae615c821a843f087c10d422d851208b2158c2b104350ad615a821a818b031410d42af855e086a156c2ad043509d613a821a84f309e410d427f851209fa356c6ad04350ca6194821a8d6b0a2435a40cf8512033a142c28905090a0e14482828d631ac410d40b98172086a05fc0bf043509de13b821a954333fc71540c38186086a049c0930435064e27784350b7a140c7718c13104a20a42fc824b0326338254ac1611a32035c3d382a30f2d06fe0df802c95232b9c3a38ae4951f0d945ce4a4195560a8c558480990120a841468a409013290c14b8a748a1f11cc404850f15450dfe34a861a803b00741bf4943803a250a0f6c01d03d9024e00e809281eb007407a43a3803a0e8a198c01d0661018600e80608f8b00743e24979803a3292312c01d0c49059e00e81668e8300743a0495d803a343a0e2c01d03890cee00e833a89db0074276454d803a1532470c01d1ef9237600e8cdc91b3007476048d5803a3de23efc01d0fbd234600e8b3a871f00741c748c9803a2a52171c01d05c517ee00e85fa87e300741f84735803a1cd2462c01d193d038600e80e0918300744ae44d5803a135245ec01d16e919be00e866e916f007472048b5803a3412220c01d0881124e00e849290af007442b4883803a220a172c01d05c922ce00e8cbc915b007462548a9803a36ba453c01d17bd004e00e8012831700740c542f3803a0bca310c01d0c411aee00e86ba851700741454233803a08ca2fac01d0be90dae00e836a91470074614484f803a213a44fc01d1855186e00e861a805b00740164863803a17342828e1c8d43125c30e84350d4230b23ffccab10211cde39b8bbb05262f4a39bc2a905322e6225bc4b705520aac55c4619851a299230ac21b042234e455a46059aa635444ad45fd8c721c9a2d2c3ed120112de5dc82a715c110c646d88b507da2292217c173114910b61068209096e3bea015c59b19f5008e00e820d19a1007646e80230056019c00e87ff11b105a61fb8bff147d007600e8caf1e6a3e5406980231dba282c5fb88c91146238445688a711ba23442ea81b710021d3c014c4a70f91008e6bc8caf11c1007601488d5113e05a400e80230e6e02442d2842d14162fdc46288c91b1217f2014ccb70bc205a439b802b0c2a1864217860512f23dfc218862b10c600a22d2c16911450bd623a8a8e82d305a42d288dd184e0d8401588d50f1623840c3cf131d0d05a62d2802b0bb6061c216842f113e22f445388b711ba05a44688c2711aa15643c588e105ea25e446442f582e622b430c860507ce33a446082f5116516962d28cb903e622a446a45a58b4a00ac3678b9a915305cc454497d884a35645b64971824e026c4348cd307151a3624d868d098d259e6b6898692c305f46614943841a336a439c927127e102c491486185322bea42ac85505520a9c5584855954e0aac5ab450f851a2a842878ac490130a8414b8b330a1e2f02313caad051a189a040c12b1e6a02023e3c7c705360aa45b947c796960a8c5ab47ad852e2efa3aacaab05362a9a38ec0a9079e1502388c0a3015221ec2d8470f9526132c37586750ced0dfe28285cd018237f201bcab5006e2c02161c37f05851c1e7638d2c894f199411381cb094e167a37cc1b70f5a31b2376c1b71c111ace2c58c6c8cff17043cc8157183119b62ae870702ae305a2fec06f15210ade03782b683db30a4009802d07ae0d540f645d18e9e1de215bc5c102a238ac54b82b7106d162e0bd87cb077a065a2a5c0d3191914960be872d0e0615ca15ec0270036082410684b701921acc15e44dd90d61acc2e5870f0dce3cdc3498f9087eb035c2c543a38bea318a1bec6f91b910d062b28ed685870df41a08524857f1c546cc422b898e289c264409385860afc115809286f705443e487cb044e0ef46b9435b881639a2187c7670d0d05ce0b9810706f60fd420b803b196a319443c87390d963d7c187835b124905ce1d181730bc20dec1fa8d3310c111464e4878f13950fd62f081b107470edc0b9437b861e0fe219bceaf1b0e202219ac33705490c3e1d8817284e3346c161417384e21784187820102e6) (ReplayFast.packedGroup 6 0x9a42f646fd85e6353a086c10d149d196610f8c6a8c9b119c001810d0c9a293a000c6cf00022e6a243cc3d07710d5e1ab8be288cf121c3c2444188820a8c1548a6688832a1414d8a6e86af0aa45d1431f89321abc42b42ff85362eca13dc29b14d103de14d8bb080a709ec1508754800303b417780530002045c34786cf01ee18c4666427b8eaa0a9c5a54117956a00dc761804d180d03de7da86b50dcd020634786310d69000607c80ed0002309c1db81f880331694472400184ea014c17780f905fe03b4367820d00020204233866b1a8619642cc854504f617a2000cf2d01f203dc02982ef05fe0c0c07686cf0c06006408b80671ab20b147c6821712fa2dfc5ad8b4f063e378c1328cbb17023b2c000847516f90c7e33e8263113a29745be811b08ee23d208bc6031c92366c71e897b03f21c5475e4019863e3ed430180671ab2028c2208d07042e1c8c37e83570032032419f81168883019c6ac81f90afa2fdc3738ff10e46050408bc705022d0c7e2a2854f199109ee6ca81f881ef03e407680f70756150c0fc8810822f2b745ec8baf17da259c5f840f78d9e0bbc1d28f2d01f203b4272859901ee045c0a086e6822f2fdc2f387230af2098c13d8705063e2b5c543811717cd09ee3918705063e2a6408d8a4881ef0bbc666408187e2186c33a86e480a70bbc05186cf00a61b9c2c182b280a71b3c177808101da03dc0518f2d04f6110402986b50d9e0bbc373472995c20a8c56740818c7a0202029c20d0e52172c79384990a92119c31e84c90c4a014c46e4441841a012c63d80130b96220c2208c5d116d2e6e2758c4109d12c6e5ed84c3159d2a7e00983da947b1934797800c8ecb24ec0b989fa8d331a644368765015119367978a3c86ff19341bf4345882e0d1254ec9b702e624aa47ec8fd02e62392521caaf054e2d4a51cc9490076252a296cc4310a21f342c0816d0a5a37d20a3c18d028d1d7637d875c92f319ec1dc496b8bea39ba3c3c36b0f0d259e08c80390c5e0342432c9bb1ffe26da431cd5d12b10436089810d1485121e08884868f0b2a7c08d8a9c8bbb17740d8477b91e6240c20088ec8c0b18144b347658bea28e21cdc39b07320c4a387c3b7036119de33b83168d272dbc557810b15ed10562fa84148d23174c5d5467787420c52101c2030b563a1a14fca73053e20bc3b28fae8c973c1c01d897f194e266231bceb50eae3ab44b98e8707ee1adc71b89a08b4f169c4d345db82e624a219ac4f909ea13c4477899d133e392419a4337892e30cc34e83368b4f1e3c4d445279db22412243cf2f153e0424567446b8d2a0a121a7c63704ae19dc3c643439f72246a124c64b127104a60948938848f30742d34129938e0f9c4fe40ab871e1d32035c0ab00d63c0c72480c31c8e04e2035c3391dfe01ac11140818c6e1b92035c08100d61b9c040806b015602ec35f86cd05062c34375825d0cf604f40fa8c1d198101ae06080bb015608242ef863d098a12f403586c51efe0b8c1b58509068616c401081dd1ea101ae10488c1025201ac45486e880d702ac1048343004201dc035896b1ea104a612486e8810302ac09c80810d9a091c3c24081815604e42ef808102520d3c265808d18b90d3e40a8ae4825302a428285cd099a1aac572875716ad020610480ab027604e412e80450f1a18f43558ae70bea091c046807701020774725802d08d604a42d584b9069e1aec2938c1a869f1e3431e8209069d11ae104878d0c7a1aac2fa859b0b9a0d3e1c4834f03b33dfc3744129841200b463c834308d61dec4bc408180ee2194427808103b2392a055c2090156172c094863d1c92121c0f182e30445121e09480ab098a0ce47e94129815617342438129024e04bc265878d18ba28c46ef41298156173409484c118ba168619c8dd48253121c26581290dce28c43134487815617347ba8f2518b911362438bc0844721f40b98d80815702ac19c86e701ba038c104822301560ce479b80ab089a1684110833901d603a410486d70dd60b8c12e81e31781168619c870e889b037407186930d220d0a055c339015611347e483b30b41169e49683e51279168607480dd1c92067c6718ae70992011454b85ad027e078c1ec8f56889b392431e8339041216846718ae7008a11322d0c0dd01c60824111c2230b41113609f81f503c63f72055c25901550e261c48d0d183502ae0718209015603740748e490d560a0c19c85a7068616b425e844c8b4f082405580dd01d23924355828306721674262844d827e078c1ec844d005a088c7ab444d9c9218f400c838304590d0e2ef8cf7041200b43ef886281570ce4355863d041216ac0558343011a2c8433e8dd70986118c09c836b01d236e2055ca970b560ce410480ab0db209743358f33089a230405d80dd027102ae54b8339041202ac46080bb01ba3f52055ce490c7a2a5c116820901560dac2268d931ae102ae54b85af0b56169c2cd83390bbe182c2ed80bb01ba02ac0f78b1b17361ba254bc5ab0b36012c431c0530991176e104822d0b430e0c016446b84121aec1618c1a87070e0c1bb8c1a889b234423585a081cf05ec54b401d8b9a350424c80e71a86176c4518863003a1132144c2891e811856144861482930a240a44971851225c2388c2890e21250e1448ff88e3b0a2438e421b9286086a387c2890e1d))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc0ed81e3051603c454b815987b2091a078c2f703b6078c14582ef0036041c00b80f1002a03fc197830911a2142435586af1416003c76685cb0bb2145c5a684bd02b2124c3ae86f312e2121c36c825106250c263c68b6d17250bbe0788107002e005407f801b047f182c2ff832f047d0a2e27682f703b603c40838017002a03fc177830900362fdc2e585d90516110c62e8047089e2ad44a186ab09721f12283c93509ee24c224dc935120a24ac49d853d12610a2e17b81db03c613b426586af0516172c264886d1ed20d3424d801b0c3603c40838017002a03fc1778a311e8913b614582f703b6078c0788107002e005407f82ef0612006c2e585d9169a2db402687f10a0e131c015868d10da3da41a684ec8fe31abc35584bd02821f16544849285170bdc0ed80f1020e005c00a80ff05de28c417b8ecd0036005c37486e70cd619d42c1828b12f116261f783e9135103c65fb82f701e238fc08385cb0b12006c3e2804d116e091a3e2c4990b962104264819f0886317428b86db1f69162624c85cb154e21ac63c44d99926136213dc27b14fd13660078a0b1fd112567d98c1085ef041c7de400f801e282c49d800f0b96282c2c48c090a8a09a463285ce801f003c17b8c090b1215142e5826918ca307217bc7f10f8a282c604857917ee003c18e85890a8a172c2f980671c9209a417b8c65092a27644f78995182a03642198d1700563f8a24ac3e70cba261c4e189bf106e036427b8c1508be1e74219849509b11fc6604800f0b1215142e58269120231941f388f28f8b30242bc800f0b1215142e5826918ca3b623c9c3ef123d003e6048579120a16246658c090af215145fb85cb0be6019c505826911ca3f84498893505ee3194037850309ee24b43c981e3157a003a3c9cc1f1fc91d0e3e286e88b1330242bc854517ee172c2f987eb0a6a1cd43a18905127a24c4491817b0b120f94496458980ce24d465a8e6f0076249c35b892b03aa1cb42c4474397ee282c60485791fc2172c2f985350fd615141f7891f12b2091c7758c628e6b2fdc50585cb0be614d4349ca0107de24ea29acf7518ba0cca115c22b14560a8c517422b85360aa451b41a78b9602a411581a7013e0ada1f9c09f0b9602a411582b7809a031a0d3c0a90b9613340cf8c090aea15b463041a180162fdc03381a1184e15dc5058c4903e616642ce8171034e15442a784610a6a09e40aa83f309d207bc35b83f70d260adc00c4693968216943168df9086a19fe1f689368c5b24cc1f689e48b4b24c41f689d8856f12cc3168709056e0fb449842b789fa24cc4f389150e9e0ada1f9c46103c6138c1f985a5003118b64ef84fd13a5169625983ed126613f449844b393ca13f44ec43f3967a2d143bb8a0507da24fa13cc171125223bc4d1899f133a3e647e384fd1681069e00581a1184e31242cc85970aee17641068b9909ce077c2aa8f870e6906860058bf700ce284c7f0872312fa045c0d08a0107da24ea0d0c20d0e561e2449e891f07be0fa43fd89cb0c5a09e44b68f771f0e196c61d861a822f26a43c489a681f70aa455f407b89ca13ac0f18f6880173ef403384b300162fdc72a400b8966012400589e3111a277a024c93b111a24da005c049022e1a4c259800b0002019c7f68bf7075e263c4a989f911f6274c214898501aa02c41f9400b8af20004033820d1b663fbc44881a1034e01ec4fa800b01f611143c98c2f0e821bc43a144b38d26045c02489670cfe1fc408b84b313c624cc1f683b5133d12ce33f811700ce12cc4ad893f1206280c4ed81b7016232541da89aa896719fc08b84b311ca23fc2d283b511dd12ce33f850d022e000403384b3124625144ab8f9b129a35dc27e83af085225242038a48896719fc28681170002019c2598993124e262405884fd086a0ebc2148d6714932fa46408ad88967143433f87f1022e000403380d5081612cc49d893109fa10d41d7842916162fa46da84548967102c06a81b701623c243e48227104e199435181570966275c51ec3b5133912ce27e8435096618723f8c1170002019c4ac8a01127a28144f28901132a3fbc05880d508160ebc4ec842907e713f458583f315b119fe08b87f112b224f44f28901036e02c433f83b11351259e0d78db28fe3143408b8579009200040338df70f12265c4ad893f13ce0fb44d587f1106e310c0c18ff48fe31c0c2ae87450a2206b4219889112cd1c5602e80228d270cf408bc00100ce07e461382171fc2045c5008a0311fe255c4f1893b132624746fb840b0162054437c4117822e07e461382170092000403386930e291a5e2cc8e248d273ddc34980a30d2e374410e87230e0a298a349c75519ea046634987f11536046457947f182261fc23aaca4b16de2bdc0878a5e8e2b240c3c48900822f07e400080a9173202062a188108093000402486dd173609a405185991ced0126000825b010201240518db504e21b643aa404980921c54273404984b60204000811704e231ac026804900ce150c2308b9b0d6e20440fc867b07620eac3918705085225f451e895913ca37e46b38bec947b1e243a7895712760f544dc497d940a24fc1f689aa92f70e9c1d789a692cf275c46ec78913b5045e36c8b9a8103020408b489d92020fbc47247859fe6309a086c467001a28f408647559cee1c562cc82698bce) (q (ReplayFast.packedGroup 6 0x9e65b0829705262aac6718b4a84070a6c5ca41178216269418f810b134a353413c890d022e0c444bf83090406214462187fd0c96266a101c10b134a045c4d485b904f2243418484391172267427c8203134109e64d4810b134a24a40b98947022e0c243c589ab0c6e0bda085c11706220c240838929066a26840338c27034231244d4827903e60f9c085899a84f30c24006899f020e045c19a89a106aa267427e8bf7134624a40588eb11f8e09e46408aa486ab2fdc2bb800d181a19e4230826b1c06347c12f896915a6326219ac00d133e0c2449480b1022e0c444bf810709a213cc06c83350bde2fdc4d489a30a060cac4a381f302e23f1c57687e315490cd6188897f06120364006899f125202c44ce87b1105e20d441387a31d4e10cc7cc89a3042e351c0a68eb91d3624340f98946822f24a419a89470612045c4d085a7134a00344cf81611d36326c412814d00da3a9c2198d4713462ff47cc43358b4e26944d389a90f1226ac7398335191a0ee219ac11706120c444d389a90f1226ac0838e7f1ea624946cf8c64822f169c4d28067022e26aa18fc5db128d0c4618f89a5125205cc4a3831113510c7e4948309020e00344cf831f00ce03c436789ab17ee251c1348ebb1352268c0db8599133a140c2ad8e071f8e139422e878902063c7c4d3431f93420c7c006899f061224a42f9859b0b9226a44d185030656251c1f787af1ea50cae2e281b71a321d8c089431f934200344cf8929133a0c7c19589471d663d4a195c45f061236c40c083ab13310c7e4ce89a112520c24006899f016224340378ee31e350c4618484310b723ad43c7875f196a1b3420d89a71336266445e83e50a3a0fec193832b1886267c428852908722684456899c86130c244a388ef125205cc4d2800d1dfa364c7728ea31cf2267c4d189a10e461c140b88fc7133a13bc5a3430992520c244d28d4d06220c244d28f131cb6061c7b0870112fe16244d086b707ee036c19a8d231e110c4618485a713490c26184890d17ee268c494830f13510c2675188ee805306dc0148c6c85ef3c4c3a2873312f6384a16dc0a3033d08ee11d88a28587041c7614291801a3b0a145c6170df9064e2b48192847f13dc1fa423d9a7e2e4a11dc60f047d0786106869883bb157c4b041c5824e39c20d3c20d06fd05be1cf837c8237083c37a861a822b174c257411389e63e7a004c2910011043e39c82da817b13cc21a80bd022a043c41e8c1281e303e4078410b9a220ebc21440f18d9e2e6a062cf831ca102f623f810b1dc5024e193823b047e3d2c1f88221172502461f88327012500f62cd8bc4801f085c4fb400d801a282c01e88ff001e1e2401e800d120100f600784d90322172c50587350ad6024401e893d017a2fdc7f0815102ee1f444e589a91db626ec1a3817b132a10344b282371ed232ca05ec19118023a72048c5cb007a1fac4ac403d801e1e2439a400f801e282c048803d140502460078a04807b13640c8800d001e282c01e893f120621bc0fa895b02f6148c74e403d801e0fbc49f400d801a332a01ac9db004327643c489d6801b03c4006849510d60bdc505800f1eee2fdc7668fe10a06091c353849b07de121c4f78a0113b214f448f400d90d60bdc766800d004200d42218e3f1e5a00f414580030a0e400c1f384f7138500f64f789d909ee0a2c0014035801a39247e74021801a39245c9810705ee0af405e80c501e2282c7668443118200840ee884f047a0c42010c85f193a0ee2006c0f105ee091c0e0800d082613740f7400d820e069c0f082f714163b34078886b048e070400686af018a041c2338091004200d45fb8458806b145c12385cb09922dd42d5816f07b61c94239850f063a3f02006c1e10d561abc17b8ecd10d6091c06281070b96176460b80c7038a19ac3468a0b05ee003c76680f110d6091c0f086ab0b9617643578107018a031c0e2866b03822ffc18f8663182e289c0568ae716ea0d846988c4f0dd2129461c800d022600f40888b1b17862f8401a8bbc807b2c1c5848aeb160a2c0c3b3847b0079044e087811b051a2bfa006c00d05860a340898a4c8587293c53f8a75150629c431184750725078617b800f10d6091c0e080c5020e172c2ec849d006e1334263820918ba3f345ef8643152614142b68bd30586220c451875b07a619ac0f086e30ca60d52062c1070b96005c06284ed0926127418483f30999124e08382f71d9a21ac06284ed0a4e03c412381c10036005c2e585d90d5e1aac0cf8467009612f4249866b0d1b35bc13246599e9a299a233c4671011149e00b8c17148e01140cf8516818b392406244ed81e20bdc123841318a213762a38c0889733eac493449d893a02a41844487937a26e43c489ba85df0c7449740f181e23ddc17784439812003c2b684dc86ab1bdc2aa42ef81e239247bb86e70dd60c1c12d8b92818b031432c428b8a4e01bc079d003126103c608382f701e22a9c0ed81e317ee172c2ec80f3065e179c435853f18f21c442d5815881e7041c17b80f1154e077c0f18bf7085a0a2c01b8517014628c40cf858301e60bbc46c431386960d441dc42ef885a172c43586e918f219ac7b4835511a10a2e08382f701e22a9c21681df03b6078c5fb8ecd0b96091c2f3886b18f231742d58f6909960f6438e8acd15ce03cc74888d881e3) (ReplayFast.packedGroup 6 0x32641cf8211065e0e6424e84af030a0ec41d588af06b23144003860109b2084232cc3531e8d194e1ce89ae8ca327f4480850113b10e661d984bc86bf0e641e2835f0c220a12325c17b0f9d073e0e78956835306a410042c795e60b1c5784637865e33aa315c4a508ad188e3288dcc80d707ec035820087471a541d14619835e0ee21f0c3e11e2224f2307c545190d0b764ac8a0513ee265449e82dd123d0c9e51886e6812b15b42e48f2d185234541a983511a2602543908661064d17e66a7861a8bdf0cbc1fb8c63147d0ff67d68173153a27fc1fe89c68b7317bc2dc87330c56336475685f91eee0a2a2fcc20905c635ec79445f782e624f22f7c7010ea618ac75685b91e3a176e36283f08b733ab412345a78e320b8a17ac2f5151a2fa423c8bee85eb0bd4545847b17d50bd623b82f489af0d2c016438b871610c214bc4d705420a5c5b044d79d8a2aaa21cc43916e60a845584439855629021bfc37f08710f3e2d785a30b5216741e78b328927011457342c7858e2bba200c13f1aae04ea1bdc9df06ea27920eec6b709ad05d61d5870a823b04740dc8ae2823b1fa4491400f93fa159449e85bb140a25640bd81b7001e2654656840b1d3e03540d889d91e560dec19284f913ee27944f7843f1c05003e502895902f624f40db800f065e0fdc20489bb023a26044288c4318e220044f780d30d9e20b208ec4ff0a0213e44f289d91c8627ba007c93d18da1f24113800f13fa124c795400f927a06dc0ee893d0162072c00740fd935224f40248a0117ee27dc391870502ae04744f783df1396169c4808401168e05c469381751ee6256407e8d908b4f24f44d483df13960124751803b0ff6247a200c4f303bb00344f2411d80ce24f44d483df139607740db89591b2614a4509811c83bb00344f28745135224f40ee891f023a1f443fd810b1d7e25620eecea30cda042a08ec9a9020e077408e8f1083bb2fdc4fb891f12b207e43e88c271401047648f81dd17ee05c44d4814f08021c8c38287fb167e00ec6a2800d0239100650585da83bb2fdc4fb855f0a0626a41fb8e8512b2103c20b89bb140a1cbc0ee886702fa17543da87050bee15dc613845d0bce078c442411d940a3e744f280b1132a169c48f89a9029e16e44ac83f7080e10044dd89cb0d4e034c3bb85db13de13cc679882f106a25bc3d184331d7204744ec806d17f9176e4f28107034234445fb85f313ee276425985828b73102c37c45a7932a279450283b11352284c4ac81b70816035478487c9044e1a8c0ab8bf713ed0c46279831088df242c488840112410c9e108878d08de0c9a2c7c32f0dcd160e05885c51c0e338421a858e857715a403782bb024514f6611859e8a730fdc7298a3e8a5708241068b928a3b1f04343894886af0d5c151829b1771006600c88ef101e0ecc47f45178216012447f872d0302172447d851d0a2e23d2294c10b0a5223ec47e88e5009223fc48084951ee6238c32e883f06da00ec50488f08a532fdc47e452781ea203224ac49511c9147638188e50d0e238c2ba855d0e5a16fc0c085d7011e19f462a4517809223fc48087030b9623dc2b9806711f10c462e280b11d3605840a6882518e504460888293035e3982149c31105520a4c53e450f9fae2782283c9f1120613cc4f340b39f022394059893289ef0ea408b44ed9aea281226ec00d09e6278a26cc20d1fb913362d58d4306d5131e14881b0897b3d5408b435586aa0aac1548ab6895f07f442a449d8402215224dc7570361124e28084f909fe3ec46bf8e431ac5042e0858902828f07bc7b7814687e70fcc15082a714550a2e11e82338d2a1a245c940498e6615dc14587571cba1b1435f823305163ab41fb8ea50092124c08b83ed12b224040db8ea317ee247c64789f6851701241fc804909260ea4145849591e60f9c480428b8e660a2a024c04912790a2e7728e151891012624a8ea51e0e3ab401d8e5d07ee1b1435f804884670a2c2f3859d187e0bcc1198b588093124c00680670e8a239449588a5126a24cc49389231d46036c4828049018a0e74498892905e620ea24ac4930e6615dc4728ee50bce166c70983a90929124e24e84931d4a0ecc24a4493820e1e140338f610d6e045c24e849b001a124c1f68935126624dc14f8930893b126c00680670e6612742578e5b1e262564259893d13de27944ca81b70a7112be24e849b0926019c1da895913ee24f44f789d9123e0544295449d8936124c0068ea51952247c4e589f7127a276477c89e48937041c41d85f30bde207c37f859b12e61b1435f83b703f23a94002849b092a247c4dd8f4913ed126e78e82f2892b045c1f0c3ed07c1124e00687330b923c5c40c87ef08622382085c76f1ad63edc48088e507da0ecc08544878b863b4208ac55b0a06170c2fc8115106e3b3a239c25b04b22f1a233c1f9192207ea1bfc37f0f59110e34486b488730dfc56543f5902a2b942c180a30f050fce508829b14190e4e32c829b07250e7e1c58ab3022d0e4e30c8a6686ff0a841468ac286fb28941548a1c86ab2eb41538ada866b2d941498b52863f2d4c1548b8886132bf4154830885330c7c14c82a9172d0c7e5e8829317710c46532829914dd0c264308afc829305246de42f78d1e18f435a40cd81522c04066827e84f3189c13c82a105360a345a48ce31551))) (q (q (ReplayFast.packedGroup 6 0x309c01a416386ca24c2079c367139e27640b182c51262073411389d3072603cc1b981578bae31b40ab8028872705442af85d70b8e060c20287c9005219943b0851486cf003419841578f921d8473d402182ae276c01083b306cd089e5fb833082af055c4a683311262089c4898f732005089e498822713a60d96198804913ae276432e883f0b4a0db44ce83a5141226ba113c331001a019c0ab894d126214142e484a32005055e198893102ae274c1138367095a275c1b289db001a019c4e7831113a10dce4d7803b1c190d9e2d2899c844f055c4e98331039a041c7ac415782c6035449881571226157c400815119cd055e49881b702c60cc41b389d70092276c74f87c9044e00344e786a302ae28f21b3c36513b60cc449889d9001a019c4e78ee713a10d963c489d882c726244ec893102c6276c65a83e7137d058e1b3894d12620d944ec878913ae400c0498331001a244c49888c3082607041d489af1626274c70c881902d6058c2a988c886cb0d9c4a689d9066214bc4ed878906ca275a1b3c37311ea2764198836713ae01244ed874f0aee24c42eb80931d4630244898bf7139e274c0148409080626bc4df83ef15f10dce198836713ae0734083878501250d9e4ec88dd126232d480143318662275c4ea878f13b10cc64988373135e0cc44a689d5072626240c187cb077a0d9c489856519ae26741d189d886cf0d9c7d8437386e63ec21d1c9d50f1e0ecc4eb439393aa03cc65a8e6286e700ec0794367876a061a1b2c3b501250d460bd84f919f231c21a3c5c7104a20dc550434382a2160a1a0c3470d010a262ce81c1166508ee0fd805280e301c45d2847b072506f60938ba6829f32641448b9282872fdc0aa4093897a19ec19786e901260cbc33d814f01663cb474a8431076e1ac416281170e8a36140de81710d5208ec0a18f05164e17f4547414382aa0c845958b2f165a1fdc23a814284770d8c1b7837104760c843fb8c5302ba2ce43938b4284772cdc2fe8b34829f024c1978b93097a053a049c093065e3bc20a7cf2d0165024e0498577097a0acc21888d5016619ec3a68bf70bce343401e4093897a0acc15c86b11c920edc33d8187022e10c443e8d631cae02cc1f6814f047627f40fd8959001e05ec08585a10b4a24245648f4f07ee13b40de80928477104c796823b0f5d061e1b38733030e19ec3a64187822e10c4470839d1e52396c0c383730e6601240598ea507460edc0b8835111020d040808d6915ea0d94574434186a212f40598117089a25a45908341198e0d0a1d1c3c51a1a17f45c9437386e60e7601d80b28717143c27f8d6086e71ccc02481171eee0ce47ab83eb12023a943ab8e6f13fa25642f78e870d6e38dc4f743678af615fc2b885570e66012408b80b300763a943ab8f071d0e0d061a1834113a62764329891286830d043ab836713d2263c36a895286cf0fb44828709073a23a427a89b28683247c4fe89f713de0f0c4dd42a186820a821afc135143d0d7643c841707462c321acc4ab03921f5a1aac9fd123e3cac4ac43519b1602ca1a0c2ab0e510a865f182a115c10cc64ea817312610cb60fd8706864f070420983d8861304d473041b38af206ca172c20f07150a663a98eb68527042c48084950a52239c03388f911ca003447b8cb5007623b46b488f10a2e101437685f30f9a3cec47a42818eda302a13ec6cd0b1d09864ee88f7129e273c28f89148193026c06487e300960c1c5c9415b8096056a11ac633023508b620a8284815f003417b40998b120ec405781cd03f2026403387ed07de3082057c0af1c9a07e2057c345015d02661008345013202be1f7895881331e4c44e80af045a0fbc4fe8565007632d44dd8995192e1014674834112ca19444f2814d01323f82116c0af045a39ac2e081510df20fdc2dc422d8e660fbc2c488db0e3619c4172420389ba27b20f7c00d1eaa045c123842d09aa088c0d881a905e61c4c3648330835307f4029415991b60fbc4524111973e0a3410140fb83fe2e9a059c3e11ea50286025822d0c0209e404f8283158a338c32080a10c06082407d832d005a045c1b3837316d602cc58f40fb809608b43008279013e0a0c5628ce30c820284301820905460cb4016811706ce0dcc5bd8b2501670d446e440a197220a8c5bb4007800e3b0c00680fb1f8a0e642638b0d048d00ae0038ec3001a03ec7e28201030a177c5148b3b0056013426080c7154e027405081ef02220e7c1e480b28223001c761800d035100ae07d80071d8600345c9802b1dde05640d18309053208045c9823504c20444149848d04fa1cda0acc15901f7001c761800d1676027c43480c7073e01341af80fb065e3bbc14087c704020c9c7b6428183fa1f1a07dc00715721b9c0038ab904c21b82059c39f0df619541ae4007800e003464c839904c202cc3498abb0e8e03ec548427f9aca2652003c21119320cbc1cc800706aa0a04556827f0fc22c0405381b116be14e2140c211073206c440a84ae800f3264108832f000e09fc1cc84af082e06c213ec47b11e9001e64c832f04220e64051800704fa2ab42578e39036109f6003821101461a9c2574007804a3264197821106b209f464c832f04220a040038399036224947dd885484fb084464c832f0146029c003827d084212740d48e8e86b30f147468280800f) (ReplayFast.packedGroup 6 0x51c07c89ed01b2125c08f8035103e27d450083e7068e27243ce8e7d10f1047e008899301f227b406c8147023e26e400689e31406337c203872f19e6160444a85d1140103e604a81f3123a03e408f8095024624ea0a3c11f012a24ec00689e3020e13cc7ef89ed0247019c2ba85f31d7630342cb81e303be207431186810b9d047e04a81f3123a235c0c6800501f215d42f98597023e080c230849f103a1cec3a0866f1bca36cc12f86ea823f03e45fb89f50be6165c5008575127600344f180b1020e235c08f8461181a207468f87411bca1da4570411f927602c4008899313da337c06c849719e6042e3ce834681f324ec00689e3020e00847ef83431fd9032606c87b31f2d02f60e0840f05d1001601a85f30b36001204ac93b042e27d466587ed13c600840588da0802324ec2e78f5d002224ec00689e30b8a03244ab80f113da2f2c47f80f90be6008405e89f50ada02c42098219123a15a4037824d08660bf450083ef0b26025207cc0c912ae166c34987ae819324ec00689e3196a280c0e680c911fe2fdc1348a0113ea1664773850313da1b3c0058da309ca3444010845d081a156c08189b8819324ec0db800d13c632d45018ea317ee24746dd89f501f227b40a88261004217cc500874f02ae0fb41ea83f7134e0d044dc4011927632d450180c9028e3d74197800d13c60044085811f12ae2dbc5f281f7123a03e62ea87770ee22fdc01489f4802324ec7ae800d13c60cbc0648cb51406041c0588011173627b40d6895708260c5c7968ec315aa1ddc565401192763d7400689e301620cbc0a380c9196a280c069801112ae06dc622877717c90046069893b1eba00344f1832f028e32d45018413043203e448e89ed0022125c3ce84db0eee2f52008c0b10f4e209409187971a5e3a9c01080d300da10cc2ba801118a106b60b08b28828f32d40d88227127632d45018a010e9e03242ea84a5028e255c0db8bf713ea140c0d68ea31b7624744f6817b0052129c2af87750f92210c2698800835b23fc1348fdf1b82080a0a3c4a501922f2c2948fdf09e61f6c4f640c98d261adc49d86cf13da03240068bbf0eca27ec0e788fe819324ec36789ed1e5a1adc65a8a0313c6032408f8957028e13c427789fb004228043a783d51372103468885f2828f24ec08f8957036e125c2e2832f196a280c2ea814715f226e43978409140228d43a78870828f24ec4d383ed1401047e5e58764819324ec4f186cf13da1b241978f2d0d6e235c47f80b109e6047c4ab81c108260c9c614875911460fc45c9878d019235ec0a3417997ee019c0068267009200d4010817903660a4c0fc81ad036e0d9c4f689dd13d219b41b9c3b1022d0d9e149800d1f1e01241b389f5047e0eac4da436785260034024837313c608fc4d881c9807640020d6c067001a01240d641b380ce00341338049006a0084751831d0a0606cc4ab894f12a235dc48385d308be07242cf81b9106e22ac51c41b39d46003402481b7036607244f18915119a27920e4cea3009209840a8891d123e072462d4261886a13bc2ad8483066e02d478141b380ce00344ee8a57122d05e6033800d04ce012401a802102f23a8c408831d0a8a17b42cd877f0f021adc1fb81b304c227744f78157122d0986751800d04c2245418789e484c320442a285ed0b361dfc35b8ea300920d9c7578151123906ce4ab894f12a21834223417980ce00341338049006a00840bc81ad92ae253c7cd895112a6316c4ac41798526019c0068267009200840bc89ed13ba27a405884fd086a27bc0d6824b102505e61498267001a3e3c024802102f227d41b989e282f3008422f8267052606dc0068f8f006a08fc28f8261193636c474d837300da05e40a681b3123109861498067001a008413089b10b2a1cfc6cb43738162058421a88251be1099e0248035004224ec0068067126624d45fb893704ce0d9e40885e30a8a17b435b8e8884cf00344998bf7126e16f4033893509de117c024893b06ce24f47e082670d42111c32d8f031c890d9e49a892311ca07e411f83ab125500d61b3836500ce00340248021006a28044f289ef0ace174c22f8bf713ee37e42f186b71b8e26ec3968373123e07cc646852f1d461bbc3f18d3b0a510dce281817d181e167a01ac03507ce0d9e1b28067001a0124010893d127624cc49a836712560dcc2e48efd0bd614a4482806f11161ed43ce87b101a61e0c25c437392761cb47d089370c3a15cc41b817d0f3a24142a587b086cf0d940338935001a24cc024893b127a008441c8dc717ee1adc7e18fe086cb00d41dd80b3006a0eec094817307663302198c8d11d8503ce0b98cc0806b00d4079852913963e240cd40f3806a00844e580f31ee6066e2fb89fc81e7041c71a80f30076019c78080d3123e26ec68b89ee81e73a945004035804200d4079819b11e6271c02489c9125a0cc4488806f125a012400680671382270c0588ee31d390cc601081f3001a019c4e089c3042e02c462d89c4844f00344f140f381e6066e20b8e2302c7393419d40f3806a00844e38d931386174c4968049139207d477e8ea318d23f847198911135a05440be872d033500d60b9892d02e617847528cc08043008447a8331006a3a8c4894035804223d419880f3129a07d401a821713a500d6198802111ea03cc4a681f502c6)) (q (ReplayFast.packedGroup 6 0x73c0f0c25f0dd1073e31c863d039906a6347828305b6005c0128d0a825b06a431e86390d6207345cd812d0dd1073636d8e9515a22ea45ce87471d9200420e0c00d0d6a0aca0d4cbf7001a364c7518dbb00da019c0e0812b026e2e6c716842d0d121ad40d488d50aee1d34179811705ba073440b867e839b0fb448241c19b263a8c6dd8bf700ce309c0d4c0111fc209fc0ac81a9140a24fc490817b17f506a63c4840b127a1acc48f415992b61e244ac40a7814e04d6092813110221a5c2f640a7814e03360d7833c814f2fdc0068cbb1d5502762ff86010dae2fdc00686750c8a013422a84610aea303468e8da880d73ddc6624051801a04d42ce85a90b4616bc0ac81cd00d6130c31d86ab039e3a540538289079e2ccc5ab81c3035208ec31088b500a207bc1cf406b839a053c006809d19322a4c0d88c99076a01ac21c409d826a07840e681cf013a053c0068219024e0334006870e819b2e4c2d185a90b3a07ec7ec81c117ae03342358c0507f908660e781cd0f8d078609a809d056d073e0a7800d03c1073609a81cf009a02740e641cf839e31fc09a41cf865e053c09a800d09861aac0e781e19ae22a4a0e7c5a30b5216bc2ce8b57043206c20a7c1e1041208340a781cf0421053e0f0814f026a16bc00686db12e63f420f0c14f026a16bc0f0863b0d5617d451941e1826a31fc0e7c135013a01340a781cd8672031a0a7c14f0a56130c216414f829e1afc35586e6829f04d42d785a30b5216740e686af0c8618fc31a844f029e2e4c003801316ae01dc6ec41cd848e04d42d785f50efe3dfc0e681cf026a16bc2fa877f1efe0b8c1e38369039a130c74a83851525073e3758b93069e19f415f8c5c839b16bc2d185a90b3a2d5c05386cd045904d60f081cd026a2a4c0e78d5f097d04d60f081cd026a003411386db073208aa0e6c3990399078609a827906721e3411181cf0c8608240068ef31e4a1b9c62e81b10b9a078418282e284f3088c13c83b3152509e6006824704cf06c404c8cc0844704d40068c99067212bc1118e4d048d08ae2ee84bf1bd606c2113ca0f19320fcc25f4219844612f41da832c839b003424d8246826b073409a84c3001a0ce410c86010c8618fc225814f17260f4424d839f076e0ecc0b84219839a0ce426084c318ae04d410c8b930c4a089c43d42198986073409a800d15260ce41d986eb0a5608620e6c135001a07341048a930c8608ac1b58d708457130c0e682531e6d089e36486e6843322a40d841cd8986013401b84c3009a12140e6843f001a3f141b28222839b130c0268135090a001c379863f001a1c7c34d8e60826b130c25d804d098215040e685490a1614140e78a29026a083404f8007005a31f403e880a826b073409a81cf8a0a11cc62e4135898608ac09a837c839b130c25d84c10d3e16c46af8a93145a0d7c6af8a93145a0cbc2ef81011ad2286c1548a16814309e43e38439014231ea0a3c42f11a501c60388123891a008207cc6070412185c38f82e480230044500893b074a0fb44d3404f8cca376c3b08e2a8023280407c88ff1372013c0e6801112ae07d466589e3028e013c50089b9039a03e447f80111cf2255a008ca011372073448e812313da00444c9893b01b610140e789e3072603144fa8203903e00820e7c9b9140200340e6c91d024627b407c88ff0022264c49d89fb0eca15944ab8c9707da13c44d389e307de3062027c9b91402048c4f680f911fe00444c9893b11ae07340fb81f113f6255c06d81830f9214b433289e30fce008402789f507de1d9c2da8f74839b26e4500812313da03e447f8011132624ec46b81cd13f61d944ab80db030614b44f181cf13ea013c3f38020839f14341f7844c839b26e450080f911fe10f44f187ed028f048c4f68011132600840bc88451405048e07c88ff028e048c49d81b312ae06dc2eb8ea3123a07344f181cf0f92129c3af8a00839f24ec0088993030631b43fe89b90816272401d8a02839b172c24c8ccb1812150c27380d3024e20042648f8b0f91051e09181cd0366255c0088993127627ec2ac8c971372080c0d841238366255c09181470041048e4fa81cd0366255c07c88ff0022264c49d8123123a1c5c4fd8561192e26e40e782038076173a0e7c0f911fe048c48e871705f1048e0e681b312ae00444c9893b0246280c2058f2b17ee27ea091c569039a06cc4ab8011132624ec5fb89fb0b760b7c09141cd839a06cc4ab80f911fe00444c9893b1d462fdc48e89f502a2157c2e080671406102c0068c6d0df2278c3e4866506b107360e68021127627ec27d89e30b9e1df40d841cd8366051c4ab41b381f223fc6c98764828f051c4fd8bf70022264c0a389fb00ce280c2058a010e9e00344f185d701f223fc49d89f500523a8c48e4147927603e447f88d71b0628041f78f03115903e607c89fb0366051c27f850113c6073c01041478022264c07c876512ae24ec0db89fb0b760734010856105c232b464b8146839b06cc07c89fb039a278c0e7ce2f1b05073649d80f90eca255c0db89fb0022264c06a81b3064a15f448e41b38022264c07c876512ae035408381fd13f627b408084f915ed048e64b8122828f280c091c9c9007626e208fc86b004103e607c8107012a24ec50081f907da0ec44d340f9927600344f180b1012a00444c981f3123a) (ReplayFast.packedGroup 6 0x30c43378db70cb201ea053c0af012a2fdc62480b7001617ac7f080110526019c00680f8812b02bc05b800b03420a4c5fb820d00ce00342cc84e509d232142a18469014600840538c27012a046c0aacfe101f303e4097c93d13ca086448f411b9eb6057c0b2802c81f33f843c480e1927e248410c89e6814f16646428021015e02dc005829317ee018c02a8067001a07cc37086e70636029c33d8fe101e20382053c0a7096603d625b8f7681e31e2400840e1927e248469089e6816f015405b859909d23f9c05b85990ffd02de02a80af0002018c05b80a91e061b9a066c0110f1224fc49089e702ae256a05bc4e509d2150c2f4812f024e3262057c06300aa08445c9800d014e0c2478140a79d863dda031c25300c5029612a86ea80c7015412d86ea80ab02bc03186d91736029c07682930002029402a81e3001a3aec5fb86df0d3a019c05b80cd0b32166c2ce8d4303f20af41f880e107b60eac21240e19d2a02b4010839b084a0d340498011022e1c144be862d0f12221c4fb40cd80c61b645cd80a5014e03b402a81e304d102de12d8062815f018c36c8b9b014e03b400080a500aa078c31886df00ce003435a868b18b2150c2f3859d1d863a5412384bd081a0ddc72f40a780aa018c36c80a51736078c03384290756018c36c80a500aa019c5cd81e3014e02bc5fb811700220b743c4897c815f015403186d9014a2e6c0f180670d05029e02a80630db202945cd81e300ce10a42138c490b32166c2ce8c3f014e03846be40a78cce12f43a5896d07e1015607a80f1015e02dc03186d90b3213942348d430b3a166c0068ebb17ee37cc0528b9b0c621b7c033867b01f2096c0538001019a06a4051888f00aa07b2053c021001a0f6474a8127014e0a4a07ac3b1015e166c2ce8ea3016e03c47ad800b07b202ca070c0630db213942a78d43173618c4000868f05e60382078c0630dbe003436c8b9b014a071421680af0b3213942a78d430b3a166c318806701e2364c75180ed1d6203d41ec8e950c0a0dfc64e40f1801a018c36c8b9b014a0714057859d0b361b7c08d8a1300160f6407880b28237018c36f800d0db22e6c05281c5085a02bc2cc84e50a9e350c2f2859d0b362fdc31881f902e232fc07880f58d1e36dc070811b0d0103c61ec8e95048e3272070c68f1b6e06a46a7821a816f098c03140af80c6098c2f38543015e03c470f8268815f018c36c85e70a8613942d685ab18b215e4624800d1d762fdc6f98b9b0c6202bc71183d907ae289c0e08313016e018c31885e70a8631640e08c490af22fdc1898a270db2003475d8df31736364c07a81a106f2015205bc26901c201541bc8eb0815f018c36c85e70a8613942d5853f014a2e6c36f80670bb23e9c0578d93024e181474a837f193a02ca057c0630bce1b642bc8c491d762fdc033829300420034053cac1063a400410c8ed880c7019c00680a71b6600845fb8df303c2018c18d86db173633f4052812f03460a4c17a80af0bce312413485430af2076c27285ab07b23e8c18e81e908dd02be5fb8d110c0a3e8c50990011ec6348476c40a5902217b42a18e6c80c7029c37480a500c6166405782651a960e8418540af80c616742cd80a703c207bc05286e90d8e1a240068bf700ce18f40e08fdb0c361ad40578427084602cc6c9834904520e2414980f5021902be03381cf113e284c6c98293021a078c613865880c7029c0f081ef014a0fdc37486891b6600345fb8df300ce179c2a185570af202bc3018063038202dc134842708521d644b681cf070a06d42d681c3022e139c070821f02aa0fa448282fb124502de03185ed014a029c0068d9303c60a4c05b810c80c7029c0068db317ee37cc37485e70a8607840f780af0af214fc2f680a50d8e008403385d904ca018c5138c4707960f3427081390365018e033800d1d2a018c27385ab0b5a08241d084228413073c3538d93050107be105820904c902be36386890445029637486c70d1200340538db317ee37cc01082f5014a02bc2f38c490a8615e40f78e2304470fc430d8b9d0c7a01c20f7c1e1014e36cc010800d17ee019c3028fa31b260c74237877b03d3086480040af814a1ba436380af1e3a073612383f0815f16742cd80a50dd21b1c0f08c3f1a220fc44628a27015e0732052c00d014e36cc5fb8df300420bd4374868903c2019c30180a503d218146888681144e002c0e08353027209b413241e98b3a166c2848bf70042019c00685d91426364c14981ef051e077c0f485e50aaa1cc439d862307ae088a0efc54703be20420f7c59d0b320b62052c00d014e36cc5fb8df300420bd4374868903c217b42f385430a8e15e40f780a51a12139a052cd930526185c3018067001a02940ed885704473e8c8008ed91ec6086627e834283df179c2bc8543189217b428486170c0600340538db317ee37cc01082f50dd21b1c0f080670bb209a430288a303de16b40e184e701c2049c10c865907a5086630186890382099402a826d074a3ac20f7c4e107b2289c09c41e1865e33320e7c3db07b20d4c214412d869a2a7a066c001144d029e06680a700820034358829102622044067854309410336006812d039e1ac45fb8ad31976008412c80cd1eee06ce74a8bf70526019c00681a100160ecc0d98fe115822b7c71d41cf839e003422181e0839f)))) (q (q (q (ReplayFast.packedGroup 6 0x354695401f8762097c009801f0d9a00dc01280fb0032096474a80c100fa296c08c40c180322af408c401f802600dc0a3826304be0964371842d1d2a030400f8037004a004c00e80fb04be096474a824f028e264403e8a5b05ad051e197810f84c61ba207dc26304be3402060c68f050e067c358896a804b0e940ff8037003201b400e801304c6097c12c842d19323a541fa868f06761ac4724895d05c626446e5828707ee005c012801f0a4e1ba42ed810f0b6636341c580c1028e03ec4db891b024227aa0a3c91f029627f2060c01d140203ec4fd403784c6097c12c824f0182051c1d88201003a004c01b8cb51b5626446e982d70d9635a41638a270dd500de00980370c6e0a2c3714037806e392400c806d003a363409484ff01f616dc48f814b90b226ea07dc76b0f1e26e442c891c806f004c01b80fb02822e9a07dccb5068a289c07d4147818200741dc8619011e008408b801d002602cc65a880313220044660856707da25644fe89bb0ca2325a060c01300760e9405940bb8f1e2552031c32f1bb9007603180139ae2003c08b89fd07da21f2007c1b110fa05cc009801902aa003c1d98116801f21f40d883ed001e0edc72b40138362004c010867902960ce4152826f0d12023458840139b9e052c0d8846d02a613ec28084f51ac6006419c8d7f093238a46a1801d00a212f41238147018202ec3ef801315460d2c01e88b6803b14d400e8a06828f014425e824709963dec357814682ab21f40b981fc82a715840a586a5036221f40b98863192e0eb4432414f9af61ac45c9414b81ea06c2096c61b114604b20a3c2f3071e17e209ac67d004104ce008855d00f61e2439589ef123e064c4f240f58766024a067c2331d2a2e4c35680cf0dd209440de8314819f2e4c74a86110c26182419886ac806f32645c980370882027c09a82d4806f2e4c64c809f0266013401b80f5019d04ce036813317fa008423b8356826b04c43e3413397420a8c5d0829b176904ae246802114a611ec23a8a5082370bd409140f980a23d9a07ac0510665039e16482cb14a902de5ed847917c102be0068bf4815304ec08c801880b316fc381817b0472054c396855d03aa10143e487cb0cca21341de843b0a221d244458397086e0162053c15101cd025643589e5127a256403c81070622025204ec189037d025600c83bb1ec602c405983b112ca3b62045c07d0041021e230802080330a4c00c8900810b15d401040818be60082030c03b00c201e449e89ef139627f40cd80870102008427d83f912b21d141d3841b13220ffc1aa4079800227ba030c0611ee2066a030c93d139606e420d899512b20ffc03c89e5001a27f42b185bb00c202144ba802080f3256449e874500f23a8c5fb891f1cd2250203cc93d0b8a27f42b18078810f27940438def13dd021e00689fd127a272c03083e3140d02164e58ca3132902063658c8508223a8203cc16d10a2214c4ca879d09e2036c7058df50b1a10aa030c7450bc233042f0878f11b601e40fd841b0076091c1fc8061089901e6045803b048e3c0c72480c3158e1e32005c00b0069015600885630f1e015436589ef02da27945908f25029e392202ace0f1cdd002e73c800b082e01544968173138d015673c800b00aa24e403c83df022d01e6046867d1cf224e420f8a9d082e0fdc1d8891b0766004403c8805106608bc124821c80f339e41d88b21086619942cf831d083a0f940cd405582e6015449d80638766061a02ace790f1e066a005c0551cf2234c17180551cf224e4469800b002226dc3398063089227cc0c581f1123605f4291819a80c715bc222848d091201e40418551031604ac427405582e617840a3800b18de0042005c1870b4e20ea003c03704e1000602a80630016001c14980011e0604d464c4001800e0a4c02a806300160214000800d16d202a464c8b99026e0202042cb9302660842003cbf7010a00842ba8461020e002c0318055001a19f40438489197618fc00380a6810b11b408380850322002c0318055001a02747558f7719310216083800b00c601540068095013a0214053cf7704e10276005806300aa0a4412f8c98812b11b40838eab122a326427e80f480cf0eec11e400b812a00845fb806300aa019c006800b0a86155c2bb8579014e00447f08c99015a03341498d9300f61e244ac893d13ca247c6fc81b71ded01ee49f892113ce256c0a884351c09002e04a807b17ee02bc0318055001a002c17886dd1eee008430a8abb096e005c23d847508aa29a41538a44801702bc000807b00aa018c64c86c1047a027c04e84e30aa2025401086c717ee0834033800d0bce166c2ce85b3016e0a4c0d0800b17e63d6c6288e11073e0bcc066c155002102de02a86eb015e000403d806319322ae4360823d015a11a42a88bf7041a019c0068d93114e3a8c05b8bf906960fdc214814b075205347f080cd12b224f437c891e816f3ac44758978813b018c02a80a7193202742f388110b3225da04ec05500c6029c64c800d015e0004033807b0d8e311c5ce827717e6002c0d086c10bb2179c40886eb0b2e166427381df03c615543408207046a02740d340a780f602bc5ce8f76812b01ec5fb806300aa003423085751bd236a4790804d193101ee0578001041a02dc0058095189217ac0538021093e11842ba826b185e) (ReplayFast.packedGroup 6 0x8e34782db0146008c1818bf905090256000800a80fb29e423a847b14ed01ce5e78bcd08ee29ea018c48d004200c403980b7150101ce23a847b14fd00c624680730041000e2468021000600c403e847715060a6c536407d85fe2f72001c48d0042000c13d847b01ee02da001c47508f2000a039cbe1150611dc5ee406b85362d4201acb5505362dc2018cbb705362f82015cb5305362dba007c00d0015001e0078035140a24f446d800b0aee00044f7802b1dca00c44ca832f0126001c4fb806b00421fb433c83a903e61bac37489bb123e1f0443a86c30dfe02aa035c93d001e002c01a802b1dca281400089ef006226541978093000e27dc00689e5003213cc05883371dc63e140974007801a15dc2e48e190e3617cc0b587ef0a42386c0034031801a2794772801909e602c406c8dc5105e20d441387a31d4e10cc01880211bf217242f58eb9123d00c62588962805700d4005806b00620064751802b17ee0b744d44031927a01ac4ca8959036e003c3a2800b0bc200d43c8889b0f3e00344f2800113de281474d8c9b0a623134018817f02f601ca035c959001e1d1400585e1127a1e4442587f9001a279400089ef058a024c0158019035a2a54190402b927a25640058035001e28147518bf7123e27dc1d48c011375003e01a8a05127a236c008800f13fa000400689ef13ca00ac19c8ea3123e2fdc4fb815100d625640db81770fa209844e58117004201f42f980ad016a16745dd80951e863cb4048834d113d0256015893d001e27f401a800113de2fdc4fb8a051d46247c0a8806b12b20d6c4ca406b97ee27dc00689e503ce39e44ca8cb1004100ae00c802b127a003c4fe8035001a2794058800113de00445028959036e058464d83110f7e209441b806d13ee072c75387990a06157448f84331bf2045c2bc83a7091626ec22e8102805724f400789fd006a00344f2800113de006427980b1092e3e7450280950b3617244fb809900421fb40f9891f017610cc06084b50d3a00ac3e18831039637140dc899513960cbc3d78ec3054100ae1258e2b0dfe19f4035802b014a1232060c93d13ee05440088829077a092c0cc8e2b13760e9438240bb816214f46f84099927a003c4fe800d13ca00044f784f301623b8c0978f850b05025649e800f13fa00d400689e5000227bc00c84f301623e740088a050bd617cc48f80210ad601bc10c824d13ee10cc6a3814d011e0aec3dc831b1036208c3ce836d1d0629cc3d88199132a1adc0698c051375023e2b6806f09e6125c32d801310621ea44148a73096a379c35b895e801f00d42f0800e806b002c01a817880fb24f44ac891f17ee25944fb4035806a006449e88db067200347518e79103e279448f895913ee259473480b507ee2eec171403582f2023c01a8cb500f9023e0bc8079132a15d449e8095137600d44ac81830f9a16043e4882701aa041c00687ed0cfa3e744f281f90162023c2474095806a05e401d807d812a272a01ac035000a26ea01aca13127a247c0be8049002200d42ba810701fa236c43589e500fa27dc2818a090da21f0411b87b50b0e06e437f84331156272c22e809918ca0d741608d7b1bca098c322407d903e00d2030c1f70031015600c81f7001500962f0800a803f0a641f8401d84ea033a009c3bd033a319c0ca400b804a27f4012801d0026015465a899100761d5c0058019003e018450089bb01aa158c6748d8d0efa27bc11f84f90042161433e860e804b0074012878f002100960128061802601541dd807d07ba058a012c01d0026015465a8991007601844db840503021cb43b3800b0032007c65387cb109a10ec1cb822f1982099c1f683730049018600e801080ab04a400e80f3003a015422889c680ab01f40058019003a004c0dd80bb00aa05ec0088cc1025201842b583e70b76264423883511d3200844f78e2f1b1902ee1d880b280fb00744ac80bb12ad0186009841b065e006400e801119823c7409485631ffa1e3c4e5895907f606040e8865109f222b44f74055803a3c6448f403788be075a012c9b700c20ee2005c01f003a004c0088cc1004a002c01b8cb51322015446989b712aa27f43968181080a1d9c1f683ef022e15344f580db0dda1f2c426843b072e08bc1d88061843a38c448d4055803a004c01b8cb5132200940058cc100221e3c2b18959137606dc3d28c971886214402a802109f61f9c6c6877d13dd00de00980250016007466080111e3a04a41238ffd053200dc3c7856312b227bc4e5818107f6074427884f51b1a008442d80c31c921e547bf4025803a0044009803b00c1007e00e8013003e009401d801100c304a43c78060806f0ce43658d010fca1b9c31884cc804b007403e801f0672004c01280370182098c12c83b11a020ce474a842d001608ec0fd86b105c6108413b84008183007c19c803704b2326201bc01f06723f3c009801f003a00dc36286cb0d7e1adc0988041004a01f419c8a2701820964046807700422e9c3588e49025a3634469853b11950306009801f001600dc362807d04b2050419c8299147e10840888f1d07e101f600f80130d9a00de19c810e804b02241dc401f8026007c0128cb50165009600f801d00262644012839d0771009600f81170032007400981ab035e069405980111982200c01d83ed1b4a25644fe89bb0ca2)) (q (ReplayFast.packedGroup 6 0x32c046402b801e00ac0358ba70f8e1a3c35a8675006901ae007802b027e10e4050806b0096089422b413f801e00ac087863d052e012c22b828d16c611d423b8b6704ba2962015c02b05460a345c4810f16c901ae1518b8f170a097423b8a60806b18ec01a847500d503de613800a81cb1da400340df8eaa04e206ccccb001501e603c800a8177011c08140b7810a17a203fc12f01d2367203ccbf70002270c00689c100f213cc24b80d9139a01fc4e2892d0052086405d80b1130e0214219832f000e0d1c3ce80b701e603da05bc6e903ba03f203cc001138600344e0849701b2273406785d500fe04a449685c517ee2714281815100f20214408812f000e252c08e817b07da11f4641899b0f6e20dc0cb865d00da02dc00840d997ee036406f812f00fe064402482ef0022003400080051382270c40889ad000e149404240df80fe064402482ef0022252c0038703125a1a1c03f40d98092004403f8191125a036400380df05de197441f836d14121b4c4d640df8ada172445f892d0052261c06c841f0bf63c3c70d863681b324b4024807f0322252c09e821700fe06441778e33052901fe03f8987005224b203fc911001600044e180df139a012400888bf00fe106c366832f0a5e26b414c894b047e09f437480d90399037e005800d1382037c488800b00fe13cc00089c281bf270406f876f027e10946ac8a3b0016000406780e5138504fe48881139426002a06fc911001624b40148987001a000406789c11386037c4e2850301ca10641ca40e5922224b42e2807f1296047408940df9222002c4968029130e22fc03f8311129607cc0b340b7801624b445f80b7138a00a44c38e1901be001c2e3814d048e04dc024807f1222085c052812f015a252c37c83a91ab1037e06f80e50d7502de123892d0052261c09b807f122205442e08503001601244e685d5001a00040678c271382270c097849700f2047442480f3106e3b7c091407f816e002a03ac07500fe0614074809c820f309c00840fb8042369c07d40c7820e031a065c107019503fe08380fe827b041c0fc4101820e040200cc13f003104ee09d8018827304f400c408381060062046c08d003104de1948018824f049c00c4131826e0062076c0ed003103a60748018825f07d400c412d9e06006203bc07700310496092801881c7038c00c40e581ca0062075c0eb0031037606e8018817302e400c40bf817e0062095c131003101d603a801880ff01fc00c40df81be0062094c3390031045621a81148177171405d411994a6048a088c65b0255043e17b82b2821b11b4229410b88da1162081c46d08a90086248802081fb122401040fb89160082041c083004103ce33c8020811b023401040d98cd20082064c4650041030e231802080f313bc19b403d869600f2014c00b0052030c1f380788053000406480c31386030c003802901b200ec4f840d981b200a206ac01101aa27c206cc7890752004206ac789000d032600080c313420fb400340c38016030c0798011000e03ec3c480d51d462fdc18e89210cba032441b8021188639e428c895a81ab001c00c80fd0042036406a40fd81e6004407d800701863b9c0ac80b10f12032462d8feb10ee27e206cc0c301e603ec2ba8007002212942ec84d10052006406c80b109e61e2407e8a1907ce2734353832b12b503f646f8029058a040473f87e3031a285442e83e707de273420780bd05da228c52d82770ce6005402e82d281f700a40028179018603ec00c84f301620b1426881011ad2001c2e280290076047450c87690ebe340a07dc00701e6030c24b85c500520b1407e803b1d4617cc5fb80fb023a166c18e81691bc2074c0ab86b70d221d4448840fd8052001c06d80fb871a0f9c51c40f380520ea4078c00701ab0fb408b40c3800e003406189e700520eb407840c3801a072401440c1819e03042f88212805300a400383ed06e502260448018816f3a8c00c4029801602dc00080c301aa27c44d9817d080e03cc010802917ee27a2014c00b019e1754000800d13ba0864014801912a23b9407bc0f1000d03ce0058001001a27742e2800717ee1e244f4801102a219e428940d58186002c05b800d01aa26c44f3872f080e033c35c87791126225444b86650b0208c428c894f000e1e240088ee5076600644cf8e8304060dea06ac0c3001602dc000800d0b8a125c06a89bd019200842ba800717ee27e41c9895b1cf2006428380b101b202ec1a384330f3a19f4244845d1bd9032627780c900320ce45fb89f902a20cda064c0b10191035600580cf0d7203540798021031e2fdc4da40f381aa125c061800b000e2fdc4da830f129239e400c80b109e6042c06040d58016033c00682c5100e084c01088950aea16040038bf7018203c400c86791dd9030e00580b7000200344878921122a245c067880701860082067c74f000d030e00089170d72003448a80070e9e0f541098907112a39e42c08019018313cc6e240b78016030445081790fda001c05b81f907ce058c48840b7801605e43f6800700920b140fa80b68183002c0248011000205e440f8007063a197441b883f18860db405a83e7117626cc4d6851902c6252205bc67d011a119c1f78889043a0ee205ac19114123f82055c10d014b04e400c4099842e002a038cbf70015000e0018a2700e1) (ReplayFast.packedGroup 6 0x10603c83e7000d00f600780291316002c01680611216006c52b8944805f002c0168061005e000448b4033801a2772017c02f012a00d406a402f801600b403080490022001c017817b00e2148c18e402f8016006c0008950805b006c0058029042e03647c7802d128a263c003802f00da002c0148c2700221c0c0538089121500be014801b005a03644c580070016085c4c780f7002200bc05683ef017202fc0008129006604e462d8105010a019407d402f82520062016c02d005e001c1f781370272036407680ad0016085c00d80f7067a20442f6831d0a8a02142cd8133083632d4709402d811200bc02080ad000e002c10b80d900720f9c05c8079005a02dc2f485570aee0c7403b803d041e135a01ec011003638043c4807a805b00e400383e700f23cb401780b90082166c2ce803d187e01dc016402f807204dc00c808d026e0064036813b01a600bc06c800b042e006c02180890016085c02289df13d213bc0014045808a012c2c58800809724543d58916808b254423f894e808702ec08180bf0031006e005801b025e332c00d804300ae00e405f80ad00960114005812f0252309c2958011000e230402d80e9013a01dc09c405b80160004014898b0066316c02940578016006c0978043007204a409d878d1932006411483830e29014e0428810809700e4005812f01ba02e4094813a8087006c0228043000d0116005812f042e00e4014898f119e04dc0748139008a01d42bb831c8087006c005812f0086041a022c12f02762cc405c80bf1181010e00d80430072002c0978029008a33bc0f580d301d203ac07180dd1162262c019802d017e04a400c806d08fe020a022c01b02521e2400d800b025e00a402580450271012e3c4801b001604bc014804b0276011607481e5132e133c022404b8016006c0978125031200e415a80bf017200a403b802d041622c403188de8087002c0978cca804f104c614401b82260ecc0088027001600347ce80070086014c197801b009603bc7f5404b8016010c025800d065e006c00380ef0f1226f2025c00b001a0cbc00d8f9d000e00043c480ef13e2012c4f340538016003400080291216262c4c18033009702c4279856b001617240408bc900de117c3dd8821011e1202013c011008600a418e80271216260c0be8523000d009e0038039008a0cbc00584131e5a2bec0a7808100160034197801b12ba002c00680cc8037009c00d8d550859011e197800b01e607bc00440438752010a01fc03907ce00fa021c043001601fc00883a70836000400680071f3a1e2449089f113ce15ac058804701020384037831d049a10cc1c34047800e166c05e804587ce01e2021c00b0052001413f403f95f201e201cc3ef000d00d607a80328013024c197857701e61bac37486890d920bcc3a68ec900120e3a019c029131900ae07b802a805f04dc076813a8057000c008800b0bda003400088110b36151404280070f12008c014802b0efe1b344c584ef131900ae4f384ef13e1008e7df8932801318ec07e400380062d4c0158b8300460cd4004815d0faa1fd474a80ad172639245b7862f007e002c1908217067a309c40880d11fc200a40428da1126500ae011800300122e4c74a80990d5100260118003066a3dda001c25300462d945b780030442087c12c802b14be0ae45c4868504b609145c38b5d0c3e197c3248479001218ac5c14023804600bc01a832f16de02a40158003060e00ca01ac02f065e00bc0118a4316a60b145578b6f00561fcc14e887e805f008c557802f15ee02a4094810914be0954011802f0152290c15780e5171100be0118aaf005e2dbc67e8b8905563dda017c0a300460c6c015805d006a00bc011831b0056096418d8003155e2d4c64c80390db21e845c3403580460c6c0158003171600cc5a98c99006a2e0c0ae87d50fea010c19182d1008d010e18d80230056028c02e802e80670acc12e86e48047027c021804516de000c0198015017e008c017c09501fd008e0228b6f00060ad45c482b116a600cc01786bd0faa1fd40114033809601145b78003056a2e241588b530c52010c04f8d1d1aaa297c01980d080a3262c0148932809701145b78003056a2e241588b530086129402582150fb21f7402b879b012e2e2c1668b1c80970d841b8836306de2e345bc8b2302ea0e02022c043055a33f40ad831e80872bdc02180450095010e04f820d1442288c5b780df00a6000c020836105622d4c1b8836306de2e345bc8b23028a05bc01680430a36017a025c2ad0096090c1758a27063d012e156809f16ba012c1978a2680972e2418f825704aa012c5c38a5f040a2e0c09480510195014e0298af716de037c00182b1056a2d4c5c482150fa631d41278b5d00b621fa029caf7008a2dbc06f82cf008f093c5ae4045858a289c15682f1063e2e2c12182e716b900d60158b53155e000c31d80471c9234f422b8647170d00ae79180188047389c001c0030046014c02287c68047000c015803500460a5c022c4c50bda002a011c13500a2048c04580450926023403580a901f2008a035c09f018d00d601584390c4e012c04f80351462037c063808c806b04d437240038056000c01a843918ee189a01ac02b0006043c14b81350586023406f812301361ef2001cba700a61f1c04f868f0d6a04d431d80030082))) (q (q (ReplayFast.packedGroup 6 0x147c009801f01a61e0a004c00b0002000c004800d00ad00260078029008200d40058001007e000c00b802f0032016c00483af004e030401c4019801e005c0178113003e00a40058001007e00d424b800300ca1ec441a801908b600cc02d84ad0126009c02786b90b21005e0078029008200d40058001007e000c009808517ee001c02d803301e6002400b8027105e0304332803906ea13da009c00f0016000401f8035092e000c03287b100de20c400c80330ada172400940198f3a10d42ad8487000d005e007800309e6125c6f684db08ba1adc01080fd15a61b82001c02b004a000c097803c8007007c00b800b0022016c0078003000e01840178035000200fc03f803b004e00e45fb80db080a00cc0628058802f005c01e8061005d005e00b800b001e00040248035004e013c014803f019e1ae424b80db0b221f3422d8581113214dc26f4017801e05ec001808b000e002c0008bf7006a0104014803f0066002408a8773053d000e04b800b00c204bc5fb80030002001c01387510031000e005812f0006005c00d40198032003c0284019805e007c04e803f0066300c3fe4017802e19ec02d40178836027a001c003049e02540078129008a3654001801d0d6e001c3a88017001604bc5fb8df7006a009c01f802f003e027424b87fd01b61a42001c12900061ba4366800d81ea016a001c00f008a0064308860b0c0604a41328067005a289c09380bf008e0034091803100460efc013811b05920e8408c807b0d96000a006c00f0c22180c61a84570192021c0068c0b0ea63882023c00f0252019c513826503de013461a84570aa2032412083ab075a0e941d08011022e01d442780470015013609481230062008c0738026808b32740464019801e04a40f7801b006a009c00c83f10dca026c035805f0062008c3c682c9024e04640888b1909522c3a00cc12900323cda016c08f0149006600d8129005a0114026806b0572046c00c807c809b04a4346402d8bfe04a40f781d8803b04a4374401b8252005c00d8097003a07bc0168d85029e35ec1808264805b00b400b8129003a1b8c0078097009a048c09481ef0d3a1ab41f88007014a02b47ed82b504ca008c01a8677045e195c1df83c10b8600e42758391007e000c402849719c900b60078017025200740f780970036034c07680e9024e02443648007009a1d440918035003e027401f85c30bae125c29987b0803b006c04b8129003a049c216866b01210076094801d0a561b64745401d8cf60074366805a803b005c04b8129003a193c18c831500ee1b9a00ec097025200b200dc117097a015400d801d03f6024c0088bf7001e001c6fb8033005e192c00f401d803a026437d8072803701e40318055022e12f4050843103f6006c023c02f003e011c2b581431dc101e6049801080e703a400e807300f1028630585ff0862028439e8f1311650286049805a802f03d402d86cd028d005600a8016808f0eec023405f8776017a04fc3bb053102761dd811c81370eec14540799ede01e204cc7af00f1025e1dd8246811f0eec612404b8776012a022c3bb008902361dd80b281173c1c03c4089961a01e2041cc6500f101fe65a807880fb0eec213407b8776108a039c41300f1005e00b80fe803302940f1801880e33c0403c404d865e01cc37480710016013419f810b023d0136035804d19323924086813480ef0ad4181864d014901d62fa878680e718ec7274047808e007a02ec0a300ba03fa035c0af0015019601a84f3007d018e097800a80bf0ac458e80aa8047048c03e80728007000c011405b80062b0202bc0030971014e0018fc0809f000c439404b80063ea2023c0031f4901160018fa28087000c18640418006229201fc003126900f600189388073000c4954035800624ca019c003126d00be00189048053000c49f40278006249a00fc003124500760138078801b030c6dc400381e2002c00680028037106c65a801f04f9000e014801d0036002c1d8813d122a00040018916805b0fc43734029803a00a400d8191027a002c000802d006a000e2798002805b00a4005801d0036064409e80010162000c01684f3036e2542016c0110322002c10b831d186e001a014c01d0036064409e800b00a6007400d800b001a00a428f894e8053002c0008032803b002c5fb8007001600b4030801d063a0044007801b0e0600a44a78687122900a601f8029001600b4030801d063a140c008800f1f1e00e401785d30036125c020865d106e20fc415836d00f202d457c89bd129206dc01e4041807e0074008800b005a01847f5403f805232d40204029801600b4030801d063a004400d8029128a242c4668006807700ec03c403d8a0619743a78d5a803b003c005802d00c2006c0148049000e00744a2890b1316263c4cb81570752359a00ec01d008e01b4007802f001600b4030801b000e00f4021831d00221c0c005802d00c2006c01f83e700f21e2428e8cb51241010e00d802d00160184017800f00da001c01e8131025610b400e8008807b00a44a2890b1316263c0db817b009e1edc0cb401d807200f400e81c7008100760968c9d007a00740168043015a003c017800b00c2006c07a800b17ee0c7400884d1000e04cc62d88c70d9a1d0a01ec00b17ee00a401e898e8087002c0148043007a2fdc4c7404384e6) (ReplayFast.packedGroup 3 0x4401a8001007e000c0138013005e04f4002803914d6045c00a804b02420f940368f77026a0874374802100d2302a00ac00f00e20224041801500ba153c07d4013801e000c005800100ae00345fb80330a06021440880090092014c04085b30b36001c01f8035092e010403281130086040458b87690ebe313c58a884702920fc404e86f10076317c0c08038801b003c005800900920044000803f006a000c0068057004e1ec40098835005e116c089801f047e328401d8038801b003c0058009009200442b38035000200fc001807f083600e4396800d005e14bc00f80d703020fec01b400d80160024000803f0006)) (q (ReplayFast.packedGroup 1 0xd424b8009001a02045fb80070b3616cc0198503000a01fc3868751013a211c00f4005801e002c0068085102200240248bf700a600cc04085b3000e) (ReplayFast.packedGroup 0 0xf0006002c0008065007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26451 : (runProg 6 (evenMask 217) (s26451,get4 s26451 0) p26451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h84 h92 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26451 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R (R Z5786 u32 32) u96 96) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,Z1587,(R u113 Z2507 113)⟩,⟨⟨(R u84 Z179 84),Z3859,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1090,(R Z6823 u104 104),Z1090,Z1090⟩,Z1862,Z2681⟩,⟨⟨Z350,(R (R (R Z4866 u32 32) u96 96) u126 126),Z350,Z350⟩,⟨Z1187,Z7103,Z1187,Z1187⟩,Z2067,Z2949⟩,⟨⟨(R u43 Z531 43),(R Z5519 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1343,(R Z7372 u16 16),Z1343,Z1343⟩,(R u45 Z2297 45),(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z922 84),(R (R Z6270 u16 16) u104 104),(R u84 Z922 84),(R u84 Z922 84)⟩,(R Z1619 u96 96),(R u49 Z2524 49)⟩,⟨⟨(R u65 Z227 65),(R (R Z4082 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1109 30),Z6904,(R u30 Z1109 30),(R u30 Z1109 30)⟩,(R u109 Z1931 109),Z2754⟩,⟨⟨(R Z378 u16 16),(R (R Z5020 u32 32) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),(R Z7177 u16 16),(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,Z2203,(R Z2994 u126 126)⟩,⟨⟨Z596,(R (R Z5610 u32 32) u96 96),Z596,Z596⟩,⟨(R u92 Z1391 92),Z7427,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u109 Z2320 109),Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,Z6718,Z988,Z988⟩,Z1769,(R u113 Z2557 113)⟩,⟨⟨Z286,(R (R Z4516 u32 32) u96 96),Z286,Z286⟩,⟨(R Z1146 u94 94),Z6959,(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z1987,(R u120 Z2816 120)⟩,⟨⟨Z406,(R (R Z5181 u78 78) u126 126),Z406,Z406⟩,⟨Z1276,(R Z7272 u104 104),Z1276,Z1276⟩,(R u107 Z2227 107),(R u107 Z3045 107)⟩,⟨⟨(R u109 Z660 109),(R (R Z5709 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1471 30),Z7571,(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u45 Z2336 45),Z3452⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R Z6775 u16 16),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,(R u107 Z1815 107),(R Z2652 u20 20)⟩,⟨⟨Z330,(R (R Z4588 u32 32) u96 96),Z330,Z330⟩,⟨Z1164,(R Z7023 u104 104),Z1164,Z1164⟩,Z2038,(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩,⟨⟨Z489,(R (R Z5421 u32 32) u96 96),Z489,Z489⟩,⟨Z1307,(R Z7320 u16 16),Z1307,Z1307⟩,(R u43 Z2247 43),(R u30 Z3165 30)⟩,⟨⟨Z756,(R (R Z5763 u32 32) u96 96),Z756,Z756⟩,⟨(R u30 Z1526 30),(R Z7673 u104 104),(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2435,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3598,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z6006 u104 104),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1591,(R u113 Z2511 113)⟩,⟨⟨(R u84 Z184 84),Z3866,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1095,(R Z6833 u104 104),Z1095,Z1095⟩,(R Z1884 u104 104),(R u113 Z2708 113)⟩,⟨⟨Z354,(R (R Z4956 u32 32) u96 96),Z354,Z354⟩,⟨Z1191,Z7116,Z1191,Z1191⟩,(R u109 (R u107 Z2140 107) 109),Z2965⟩,⟨⟨(R u107 Z551 107),(R (R Z5542 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1353,(R (R Z7384 u16 16) u104 104),Z1353,Z1353⟩,(R u45 Z2306 45),(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3674,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,Z6298,Z926,Z926⟩,(R Z1623 u96 96),(R u49 Z2529 49)⟩,⟨⟨(R u65 Z239 65),(R (R Z4184 u78 78) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1113 30),(R Z6919 u16 16),(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z1955,(R Z2760 u56 56)⟩,⟨⟨Z382,(R (R (R Z5117 u32 32) u78 78) u96 96),Z382,Z382⟩,⟨Z1230,Z7191,Z1230,Z1230⟩,(R u43 Z2210 43),(R Z2998 u126 126)⟩,⟨⟨(R u92 Z603 92),(R (R (R Z5615 u32 32) u96 96) u126 126),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1443 92),Z7432,(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u109 Z2324 109),Z3394⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1019 84),Z6729,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1773,(R u49 Z2579 49)⟩,⟨⟨(R Z295 u78 78),(R (R Z4560 u32 32) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1151,Z6969,Z1151,Z1151⟩,(R Z1991 u104 104),(R u120 Z2820 120)⟩,⟨⟨(R u65 Z449 65),(R (R Z5248 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1284,(R Z7294 u16 16),Z1284,Z1284⟩,(R u107 Z2232 107),(R Z3076 u28 28)⟩,⟨⟨(R u30 Z688 30),(R (R Z5714 u32 32) u96 96),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1505,Z7576,Z1505,Z1505⟩,(R u109 Z2356 109),Z3462⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1063,Z6786,Z1063,Z1063⟩,(R u107 Z1828 107),(R u120 Z2660 120)⟩,⟨⟨Z334,(R (R Z4803 u32 32) u96 96),Z334,Z334⟩,⟨Z1168,(R Z7037 u16 16),Z1168,Z1168⟩,(R Z2046 u104 104),(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩,⟨⟨Z501,(R (R Z5444 u32 32) u96 96),Z501,Z501⟩,⟨Z1315,(R Z7328 u16 16),Z1315,Z1315⟩,(R u43 Z2251 43),(R u64 (R u30 Z3173 30) 64)⟩,⟨⟨Z773,(R (R Z5768 u32 32) u96 96),Z773,Z773⟩,⟨(R u30 Z1536 30),(R Z7797 u104 104),(R u30 Z1536 30),(R u30 Z1536 30)⟩,(R Z2483 u104 104),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z883,Z6054,Z883,Z883⟩,Z1611,(R u113 Z2515 113)⟩,⟨⟨Z189,Z3881,Z189,Z189⟩,⟨Z1099,(R Z6863 u104 104),Z1099,Z1099⟩,(R Z1888 u104 104),(R u113 Z2718 113)⟩,⟨⟨Z360,(R (R Z5002 u32 32) u96 96),Z360,Z360⟩,⟨Z1195,Z7155,Z1195,Z1195⟩,Z2176,Z2975⟩,⟨⟨Z565,(R (R Z5546 u32 32) u96 96),Z565,Z565⟩,⟨(R Z1381 u28 28),(R Z7393 u16 16),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u45 Z2311 45),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z957 u20 20),Z6336,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2549 113)⟩,⟨⟨Z262,(R (R Z4382 u32 32) u96 96),Z262,Z262⟩,⟨Z1127,(R Z6928 u16 16),Z1127,Z1127⟩,Z1965,(R u120 Z2773 120)⟩,⟨⟨Z390,(R (R (R Z5148 u32 32) u78 78) u96 96),Z390,Z390⟩,⟨(R u120 Z1237 120),Z7200,(R u120 Z1237 120),(R u120 Z1237 120)⟩,(R u43 Z2216 43),(R u107 Z3028 107)⟩,⟨⟨(R u92 Z610 92),(R (R Z5664 u32 32) u96 96),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 (R u84 Z1453 84) 92),(R Z7468 u104 104),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,(R u109 Z2328 109),Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),Z6741,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,Z1777,(R u113 Z2612 113)⟩,⟨⟨(R Z299 u78 78),(R (R Z4568 u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1155,Z6977,Z1155,Z1155⟩,Z1996,Z2828⟩,⟨⟨Z472,(R (R Z5270 u32 32) u96 96),Z472,Z472⟩,⟨Z1292,(R Z7300 u16 16),Z1292,Z1292⟩,(R u107 Z2239 107),(R u45 Z3115 45)⟩,⟨⟨(R Z747 u16 16),(R (R Z5754 u32 32) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1510,(R Z7619 u104 104),Z1510,Z1510⟩,(R u45 (R u43 Z2383 43) 45),Z3467⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3820,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1068,Z6794,Z1068,Z1068⟩,Z1841,(R u120 Z2665 120)⟩,⟨⟨Z341,(R (R Z4839 u32 32) u96 96),Z341,Z341⟩,⟨Z1178,(R Z7055 u16 16),Z1178,Z1178⟩,Z2051,(R u113 Z2921 113)⟩,⟨⟨(R Z508 u78 78),(R (R Z5466 u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1325 30),(R Z7338 u16 16),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u107 Z2271 107),(R u64 Z3213 64)⟩,⟨⟨Z808,(R (R Z5773 u32 32) u96 96),Z808,Z808⟩,⟨(R (R u30 Z1540 30) u32 32),(R Z7806 u104 104),(R (R u30 Z1540 30) u32 32),(R (R u30 Z1540 30) u32 32)⟩,(R u49 Z2490 49),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z907 u20 20),(R Z6145 u104 104),(R Z907 u20 20),(R Z907 u20 20)⟩,Z1615,(R u113 Z2520 113)⟩,⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1104 30),(R Z6872 u104 104),(R u30 Z1104 30),(R u30 Z1104 30)⟩,(R u109 Z1918 109),(R u113 Z2726 113)⟩,⟨⟨Z369,(R (R Z5015 u32 32) u96 96),Z369,Z369⟩,⟨Z1199,Z7163,Z1199,Z1199⟩,Z2196,Z2987⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5588 u32 32) u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1387 92),Z7418,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u109 Z2315 109),Z3322⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z962,Z6480,Z962,Z962⟩,Z1754,(R u113 Z2553 113)⟩,⟨⟨Z276,Z4440,Z276,Z276⟩,⟨Z1140,(R Z6940 u104 104),Z1140,Z1140⟩,Z1975,Z2807⟩,⟨⟨(R Z402 u104 104),(R (R (R Z5152 u32 32) u78 78) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u120 (R u84 Z1246 84) 120),Z7241,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,(R u43 Z2223 43),(R u107 Z3037 107)⟩,⟨⟨(R u45 Z628 45),(R (R Z5669 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R u92 Z1462 92) u96 96),(R Z7475 u104 104),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,(R u45 Z2332 45),Z3434⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R Z6766 u16 16),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,Z1781,Z2626⟩,⟨⟨Z310,(R (R Z4580 u32 32) u96 96),Z310,Z310⟩,⟨Z1159,(R Z7010 u104 104),Z1159,Z1159⟩,Z2018,(R u120 Z2867 120)⟩,⟨⟨Z480,(R (R (R Z5275 u32 32) u96 96) u126 126),Z480,Z480⟩,⟨Z1302,(R Z7308 u16 16),Z1302,Z1302⟩,(R u43 Z2243 43),(R u109 Z3150 109)⟩,⟨⟨Z751,(R (R (R Z5759 u32 32) u96 96) u126 126),Z751,Z751⟩,⟨(R Z1516 u94 94),Z7665,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 (R u107 Z2409 107) 109),Z3493⟩⟩,⟨⟨⟨Z174,Z3842,Z174,Z174⟩,⟨Z1077,(R Z6812 u104 104),Z1077,Z1077⟩,Z1853,(R u120 Z2671 120)⟩,⟨⟨Z346,(R (R Z4861 u32 32) u96 96),Z346,Z346⟩,⟨Z1182,(R Z7065 u16 16),Z1182,Z1182⟩,Z2058,(R u113 Z2934 113)⟩,⟨⟨Z512,(R (R (R Z5471 u32 32) u96 96) u126 126),Z512,Z512⟩,⟨(R u92 Z1336 92),(R (R Z7347 u16 16) u104 104),(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u107 Z2275 107),Z3237⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R (R Z5778 u32 32) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,Z1583,(R u49 Z2499 49),Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5787 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1588,(R u113 Z2508 113)⟩,⟨⟨Z180,Z3860,Z180,Z180⟩,⟨Z1091,Z6824,Z1091,Z1091⟩,Z1866,(R u49 Z2682 49)⟩,⟨⟨Z351,(R (R Z4867 u32 32) u96 96),Z351,Z351⟩,⟨Z1188,Z7111,Z1188,Z1188⟩,(R u45 (R u43 Z2103 43) 45),Z2958⟩,⟨⟨(R u107 Z542 107),(R (R Z5522 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1347 92),(R (R Z7377 u16 16) u104 104),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u45 Z2299 45),(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3660,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z923 84),(R (R Z6272 u16 16) u104 104),(R u84 Z923 84),(R u84 Z923 84)⟩,(R Z1620 u96 96),(R u49 Z2525 49)⟩,⟨⟨(R u65 Z232 65),(R (R Z4084 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1110 30),Z6905,(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z1939,(R Z2756 u56 56)⟩,⟨⟨(R Z379 u16 16),(R (R (R Z5063 u32 32) u78 78) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z7182 u16 16) u104 104),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,Z2204,(R Z2995 u126 126)⟩,⟨⟨(R u92 Z597 92),(R (R Z5611 u32 32) u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1412,(R Z7428 u104 104),Z1412,Z1412⟩,(R u109 Z2321 109),Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1016 84),Z6719,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1770,(R u113 Z2558 113)⟩,⟨⟨Z289,(R (R Z4554 u32 32) u96 96),Z289,Z289⟩,⟨(R Z1147 u94 94),Z6963,(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z1988,(R u120 Z2817 120)⟩,⟨⟨(R u1 Z414 1),(R (R Z5212 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1279,Z7276,Z1279,Z1279⟩,(R u107 Z2228 107),Z3047⟩,⟨⟨(R u109 Z663 109),(R (R Z5710 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,(R Z7572 u104 104),Z1477,Z1477⟩,(R u45 Z2337 45),Z3454⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R Z6777 u16 16),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,(R u107 Z1818 107),(R (R Z2653 u20 20) u56 56)⟩,⟨⟨Z331,(R (R Z4741 u32 32) u96 96),Z331,Z331⟩,⟨Z1165,(R Z7025 u104 104),Z1165,Z1165⟩,Z2041,(R (R u120 Z2888 120) u128 128)⟩,⟨⟨Z495,Z5430,Z495,Z495⟩,⟨(R u30 Z1312 30),(R Z7325 u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u43 Z2248 43),(R u30 Z3167 30)⟩,⟨⟨Z758,(R (R Z5765 u32 32) u96 96),Z758,Z758⟩,⟨(R u30 Z1527 30),(R Z7674 u104 104),(R u30 Z1527 30),(R u30 Z1527 30)⟩,(R Z2457 u16 16),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3601,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z6008 u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1592,(R u113 Z2512 113)⟩,⟨⟨Z185,Z3868,Z185,Z185⟩,⟨Z1096,Z6856,Z1096,Z1096⟩,(R Z1885 u104 104),(R u113 Z2712 113)⟩,⟨⟨Z356,(R (R Z4969 u32 32) u96 96),Z356,Z356⟩,⟨Z1192,(R Z7146 u104 104),Z1192,Z1192⟩,(R u109 (R u107 Z2141 107) 109),Z2968⟩,⟨⟨(R u107 Z556 107),(R (R Z5543 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1358 u94 94),(R (R Z7385 u16 16) u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u45 Z2308 45),(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,Z6302,Z927,Z927⟩,(R u49 (R u1 Z1688 1) 49),(R u49 Z2530 49)⟩,⟨⟨Z244,(R Z4188 u78 78),Z244,Z244⟩,⟨(R u30 Z1115 30),(R Z6920 u16 16),(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z1956,(R u120 Z2763 120)⟩,⟨⟨Z384,(R (R (R Z5128 u32 32) u78 78) u96 96),Z384,Z384⟩,⟨(R u120 Z1231 120),Z7195,(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R u43 Z2211 43),(R u43 Z3005 43)⟩,⟨⟨(R u92 Z605 92),(R (R Z5616 u32 32) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 (R u84 Z1447 84) 92),Z7442,(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,(R u109 Z2325 109),Z3395⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R Z6732 u16 16),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,Z1774,(R u49 Z2588 49)⟩,⟨⟨Z296,(R (R Z4562 u32 32) u96 96),Z296,Z296⟩,⟨Z1152,Z6974,Z1152,Z1152⟩,(R Z1992 u104 104),(R u120 Z2821 120)⟩,⟨⟨Z455,(R (R Z5258 u32 32) u96 96),Z455,Z455⟩,⟨Z1286,(R Z7295 u16 16),Z1286,Z1286⟩,(R u107 Z2233 107),(R u92 Z3093 92)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5715 u32 32) u96 96) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1506,(R Z7612 u104 104),Z1506,Z1506⟩,(R u109 Z2357 109),Z3463⟩⟩,⟨⟨⟨Z139,Z3810,Z139,Z139⟩,⟨Z1064,(R Z6787 u104 104),Z1064,Z1064⟩,Z1833,(R u120 (R u84 Z2661 84) 120)⟩,⟨⟨Z335,Z4805,Z335,Z335⟩,⟨Z1175,Z7041,Z1175,Z1175⟩,(R Z2047 u104 104),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩,⟨⟨Z505,(R (R Z5454 u32 32) u96 96),Z505,Z505⟩,⟨Z1316,(R Z7332 u16 16),Z1316,Z1316⟩,(R u43 Z2252 43),(R u64 (R u30 Z3174 30) 64)⟩,⟨⟨Z774,(R (R Z5769 u32 32) u96 96),Z774,Z774⟩,⟨(R u30 Z1537 30),Z7798,(R u30 Z1537 30),(R u30 Z1537 30)⟩,(R Z2484 u128 128),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z904 u20 20),Z6056,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1612,(R u113 Z2517 113)⟩,⟨⟨Z194,Z3882,Z194,Z194⟩,⟨(R u30 Z1100 30),(R Z6869 u104 104),(R u30 Z1100 30),(R u30 Z1100 30)⟩,(R Z1889 u104 104),(R u113 Z2719 113)⟩,⟨⟨Z363,(R (R Z5012 u32 32) u96 96),Z363,Z363⟩,⟨Z1196,(R Z7158 u104 104),Z1196,Z1196⟩,Z2177,Z2976⟩,⟨⟨Z567,(R (R Z5548 u32 32) u96 96),Z567,Z567⟩,⟨(R Z1382 u28 28),Z7411,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u45 Z2312 45),Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z958 u20 20),Z6434,(R Z958 u20 20),(R Z958 u20 20)⟩,Z1731,(R u113 Z2550 113)⟩,⟨⟨Z263,(R (R Z4384 u32 32) u96 96),Z263,Z263⟩,⟨Z1128,Z6933,Z1128,Z1128⟩,Z1966,(R u120 Z2776 120)⟩,⟨⟨Z391,(R (R (R Z5149 u32 32) u78 78) u96 96),Z391,Z391⟩,⟨(R u84 Z1239 84),Z7215,(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u43 Z2218 43),(R u107 Z3031 107)⟩,⟨⟨Z613,(R (R Z5665 u32 32) u96 96),Z613,Z613⟩,⟨(R u92 (R u84 Z1454 84) 92),Z7469,(R u92 (R u84 Z1454 84) 92),(R u92 (R u84 Z1454 84) 92)⟩,Z2329,Z3418⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R Z6742 u104 104),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,Z1778,(R u113 Z2613 113)⟩,⟨⟨Z300,(R (R Z4570 u32 32) u96 96),Z300,Z300⟩,⟨Z1156,Z6978,Z1156,Z1156⟩,Z2003,Z2831⟩,⟨⟨Z474,(R (R Z5271 u32 32) u96 96),Z474,Z474⟩,⟨Z1293,(R (R Z7301 u16 16) u104 104),Z1293,Z1293⟩,(R u107 Z2240 107),(R u109 Z3143 109)⟩,⟨⟨(R Z748 u16 16),(R (R Z5755 u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1513 u94 94),Z7623,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3488⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3821,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1070,(R Z6800 u104 104),Z1070,Z1070⟩,Z1847,(R u120 Z2666 120)⟩,⟨⟨Z343,(R (R Z4849 u32 32) u96 96),Z343,Z343⟩,⟨Z1179,(R Z7056 u16 16),Z1179,Z1179⟩,Z2053,(R u113 Z2924 113)⟩,⟨⟨Z509,(R (R Z5467 u32 32) u96 96),Z509,Z509⟩,⟨(R u30 Z1326 30),(R Z7339 u16 16),(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u107 Z2272 107),(R u64 Z3216 64)⟩,⟨⟨Z810,(R (R Z5774 u32 32) u96 96),Z810,Z810⟩,(R (R u30 Z1541 30) u32 32),(R u49 Z2491 49),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,Z6156,Z908,Z908⟩,Z1616,(R u113 Z2521 113)⟩,⟨⟨(R u65 Z221 65),Z3889,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1106 30),(R Z6885 u16 16),(R u30 Z1106 30),(R u30 Z1106 30)⟩,(R u109 Z1924 109),Z2731⟩,⟨⟨Z372,(R (R Z5016 u32 32) u96 96),Z372,Z372⟩,⟨Z1201,Z7164,Z1201,Z1201⟩,Z2197,Z2988⟩,⟨⟨(R Z589 u28 28),(R (R Z5598 u32 32) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1388 92),Z7419,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u109 Z2316 109),Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z967 84),(R Z6605 u104 104),(R u84 Z967 84),(R u84 Z967 84)⟩,Z1755,(R u113 Z2554 113)⟩,⟨⟨Z277,(R (R Z4474 u32 32) u96 96),Z277,Z277⟩,⟨(R Z1142 u94 94),Z6941,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1976,(R Z2809 u56 56)⟩,⟨⟨(R Z403 u104 104),(R (R (R Z5154 u32 32) u78 78) u96 96),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1254,Z7246,Z1254,Z1254⟩,(R u43 Z2224 43),(R u107 Z3041 107)⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5670 u32 32) u96 96) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1466,Z7479,Z1466,Z1466⟩,(R u45 Z2333 45),Z3436⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R Z6767 u16 16),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,Z1782,Z2628⟩,⟨⟨Z320,(R (R (R Z4582 u32 32) u96 96) u126 126),Z320,Z320⟩,⟨Z1160,Z7012,Z1160,Z1160⟩,Z2020,(R u120 Z2870 120)⟩,⟨⟨Z483,(R (R Z5276 u32 32) u96 96),Z483,Z483⟩,⟨Z1304,(R Z7312 u16 16),Z1304,Z1304⟩,(R u43 Z2244 43),(R u109 Z3151 109)⟩,⟨⟨Z752,(R (R Z5760 u32 32) u96 96),Z752,Z752⟩,⟨(R Z1517 u94 94),(R Z7667 u104 104),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 (R u107 Z2419 107) 109),Z3495⟩⟩,⟨⟨⟨Z176,Z3847,Z176,Z176⟩,⟨Z1083,Z6813,Z1083,Z1083⟩,Z1856,(R u120 (R u84 Z2672 84) 120)⟩,⟨⟨Z347,(R (R Z4862 u32 32) u96 96),Z347,Z347⟩,⟨Z1184,Z7069,Z1184,Z1184⟩,Z2060,(R u113 Z2937 113)⟩,⟨⟨(R u43 Z519 43),(R (R Z5472 u32 32) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1337 92),(R Z7349 u16 16),(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u107 Z2276 107),Z3252⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z5780 u32 32) u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,Z1584,(R u49 Z2500 49),Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5788 u32 32) u96 96) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1589,(R u113 Z2509 113)⟩,⟨⟨(R u84 Z181 84),Z3861,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1093,Z6825,Z1093,Z1093⟩,Z1877,(R u49 Z2688 49)⟩,⟨⟨Z352,(R (R (R Z4911 u32 32) u78 78) u96 96),Z352,Z352⟩,⟨Z1189,(R Z7112 u104 104),Z1189,Z1189⟩,(R u109 (R u107 Z2129 107) 109),Z2959⟩,⟨⟨(R u107 Z545 107),Z5526,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1348 92),(R Z7379 u16 16),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u45 Z2301 45),(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z924 84),(R Z6278 u16 16),(R u84 Z924 84),(R u84 Z924 84)⟩,(R Z1621 u96 96),(R u49 Z2526 49)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1111,(R Z6911 u104 104),Z1111,Z1111⟩,Z1943,(R Z2757 u56 56)⟩,⟨⟨Z380,(R (R (R Z5092 u32 32) u78 78) u96 96),Z380,Z380⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),(R Z7184 u16 16),(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,Z2205,Z2996⟩,⟨⟨(R u92 Z599 92),(R (R Z5612 u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R u84 Z1441 84) 92),Z7429,(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,(R u109 Z2322 109),Z3375⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 (R u84 Z1017 84) 92),Z6724,(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,Z1771,Z2574⟩,⟨⟨Z292,(R (R Z4556 u32 32) u96 96),Z292,Z292⟩,⟨Z1148,Z6964,Z1148,Z1148⟩,Z1989,(R u120 Z2818 120)⟩,⟨⟨(R u65 Z440 65),(R (R Z5225 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1280,(R Z7280 u104 104),Z1280,Z1280⟩,(R u107 Z2229 107),Z3052⟩,⟨⟨(R u109 Z664 109),(R (R Z5711 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1503,Z7573,Z1503,Z1503⟩,(R u45 Z2338 45),Z3458⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1038 84),Z6780,(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u107 Z1819 107),(R (R Z2654 u20 20) u56 56)⟩,⟨⟨Z332,(R (R (R Z4758 u32 32) u78 78) u96 96),Z332,Z332⟩,⟨Z1166,Z7027,Z1166,Z1166⟩,(R Z2043 u104 104),(R u120 (R Z2889 u104 104) 120)⟩,⟨⟨Z499,(R (R Z5433 u32 32) u96 96),Z499,Z499⟩,⟨(R u30 Z1313 30),(R (R Z7326 u16 16) u104 104),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u43 Z2249 43),(R u64 Z3169 64)⟩,⟨⟨Z767,(R (R (R Z5766 u32 32) u96 96) u126 126),Z767,Z767⟩,⟨(R u30 Z1528 30),(R Z7675 u104 104),(R u30 Z1528 30),(R u30 Z1528 30)⟩,Z2474,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z6042,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1609,(R u113 Z2513 113)⟩,⟨⟨(R u84 Z186 84),Z3875,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u30 Z1097 30),(R Z6857 u104 104),(R u30 Z1097 30),(R u30 Z1097 30)⟩,(R Z1886 u104 104),(R u113 Z2713 113)⟩,⟨⟨Z357,(R (R Z4981 u32 32) u96 96),Z357,Z357⟩,⟨Z1193,(R Z7152 u104 104),Z1193,Z1193⟩,Z2155,Z2971⟩,⟨⟨(R u107 Z557 107),(R (R Z5544 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1360,(R (R Z7386 u16 16) u104 104),Z1360,Z1360⟩,(R u45 Z2309 45),(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z6304,Z934,Z934⟩,(R u113 (R u65 Z1714 65) 113),(R u49 Z2531 49)⟩,⟨⟨Z247,(R (R Z4216 u32 32) u96 96),Z247,Z247⟩,⟨Z1124,(R Z6925 u16 16),Z1124,Z1124⟩,Z1962,(R u120 Z2764 120)⟩,⟨⟨Z385,(R (R (R Z5138 u32 32) u78 78) u96 96),Z385,Z385⟩,⟨(R u84 Z1233 84),(R Z7196 u104 104),(R u84 Z1233 84),(R u84 Z1233 84)⟩,(R u43 Z2212 43),(R u43 Z3009 43)⟩,⟨⟨(R u92 Z607 92),(R (R Z5653 u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 (R u84 Z1448 84) 92),Z7464,(R u92 (R u84 Z1448 84) 92),(R u92 (R u84 Z1448 84) 92)⟩,(R u109 Z2326 109),Z3399⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1022 84),Z6735,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1775,(R u113 Z2602 113)⟩,⟨⟨(R Z297 u78 78),(R (R Z4564 u32 32) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1153,Z6975,Z1153,Z1153⟩,(R Z1993 u104 104),(R u120 Z2822 120)⟩,⟨⟨Z459,(R (R Z5268 u32 32) u96 96),Z459,Z459⟩,⟨Z1287,(R Z7296 u16 16),Z1287,Z1287⟩,(R u107 Z2234 107),(R Z3099 u128 128)⟩,⟨⟨Z724,(R (R Z5716 u32 32) u96 96),Z724,Z724⟩,⟨Z1507,Z7613,Z1507,Z1507⟩,(R u109 Z2360 109),Z3464⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1065,Z6788,Z1065,Z1065⟩,Z1837,Z2662⟩,⟨⟨Z336,(R (R Z4816 u32 32) u96 96),Z336,Z336⟩,⟨Z1176,(R Z7047 u104 104),Z1176,Z1176⟩,Z2048,Z2893⟩,⟨⟨(R Z506 u78 78),(R (R Z5464 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1317,(R Z7335 u16 16),Z1317,Z1317⟩,(R u107 Z2269 107),(R u30 Z3176 30)⟩,⟨⟨Z775,(R (R Z5771 u32 32) u96 96),Z775,Z775⟩,⟨(R u30 Z1538 30),Z7801,(R u30 Z1538 30),(R u30 Z1538 30)⟩,(R (R Z2485 u104 104) u128 128),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z905 u20 20),(R Z6078 u104 104),(R Z905 u20 20),(R Z905 u20 20)⟩,Z1613,(R u113 Z2518 113)⟩,⟨⟨(R u1 Z195 1),Z3884,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1102,(R Z6870 u104 104),Z1102,Z1102⟩,Z1890,(R u113 Z2720 113)⟩,⟨⟨Z365,(R (R Z5013 u32 32) u96 96),Z365,Z365⟩,⟨Z1197,(R Z7159 u104 104),Z1197,Z1197⟩,Z2178,Z2982⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z5549 u32 32) u96 96) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1383 u28 28),Z7415,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2313 109),Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z959 u20 20),(R Z6469 u104 104),(R Z959 u20 20),(R Z959 u20 20)⟩,Z1742,(R u113 Z2551 113)⟩,⟨⟨Z267,(R (R Z4430 u32 32) u96 96),Z267,Z267⟩,⟨Z1131,Z6934,Z1131,Z1131⟩,Z1967,(R Z2785 u126 126)⟩,⟨⟨Z393,(R (R (R Z5150 u32 32) u78 78) u96 96),Z393,Z393⟩,⟨(R u120 (R u84 Z1240 84) 120),Z7227,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,(R u43 Z2219 43),(R u107 Z3033 107)⟩,⟨⟨Z618,(R (R Z5666 u32 32) u96 96),Z618,Z618⟩,⟨(R u92 Z1455 92),Z7470,(R u92 Z1455 92),(R u92 Z1455 92)⟩,(R u45 Z2330 45),Z3432⟩⟩,⟨⟨⟨Z87,Z3760,Z87,Z87⟩,⟨(R u84 Z1027 84),Z6745,(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z1779,(R u113 Z2614 113)⟩,⟨⟨Z308,(R (R Z4572 u32 32) u96 96),Z308,Z308⟩,⟨Z1157,Z6979,Z1157,Z1157⟩,Z2008,Z2833⟩,⟨⟨Z475,(R (R Z5272 u32 32) u96 96),Z475,Z475⟩,⟨Z1299,(R Z7302 u16 16),Z1299,Z1299⟩,(R u107 Z2241 107),(R u109 Z3145 109)⟩,⟨⟨(R Z749 u16 16),(R (R Z5756 u32 32) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1514 u94 94),(R Z7661 u104 104),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u45 (R u43 Z2394 43) 45),Z3489⟩⟩,⟨⟨⟨Z172,Z3823,Z172,Z172⟩,⟨Z1072,Z6806,Z1072,Z1072⟩,Z1849,(R u120 (R u84 Z2667 84) 120)⟩,⟨⟨Z344,(R (R Z4859 u32 32) u96 96),Z344,Z344⟩,⟨Z1180,(R Z7057 u16 16),Z1180,Z1180⟩,Z2054,(R u113 Z2928 113)⟩,⟨⟨(R Z510 u78 78),(R (R Z5468 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1327,(R Z7340 u16 16),Z1327,Z1327⟩,(R u107 Z2273 107),(R u64 Z3218 64)⟩,⟨⟨Z812,(R (R Z5776 u32 32) u96 96),Z812,Z812⟩,(R u30 Z1544 30),(R u49 Z2492 49),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z920 84),(R Z6234 u16 16),(R u84 Z920 84),(R u84 Z920 84)⟩,Z1617,Z2522⟩,⟨⟨(R u65 Z225 65),Z3890,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1107,Z6889,Z1107,Z1107⟩,(R u109 Z1925 109),Z2734⟩,⟨⟨(R Z375 u16 16),(R (R Z5018 u32 32) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1204,(R Z7173 u16 16),Z1204,Z1204⟩,Z2201,Z2992⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5608 u32 32) u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1389 92),Z7423,(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u109 Z2317 109),Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z968 84),Z6713,(R u84 Z968 84),(R u84 Z968 84)⟩,Z1756,(R u113 Z2555 113)⟩,⟨⟨Z283,(R (R Z4476 u32 32) u96 96),Z283,Z283⟩,⟨(R Z1143 u94 94),Z6942,(R Z1143 u94 94),(R Z1143 u94 94)⟩,Z1979,(R Z2810 u56 56)⟩,⟨⟨(R Z404 u104 104),(R (R (R (R Z5155 u32 32) u78 78) u96 96) u126 126),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1255,(R Z7266 u104 104),Z1255,Z1255⟩,(R u43 Z2225 43),(R u107 Z3042 107)⟩,⟨⟨(R u109 Z657 109),(R (R Z5671 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1467 30),(R Z7506 u104 104),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u45 Z2334 45),Z3439⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1031 84),(R Z6771 u16 16),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1784,(R (R Z2650 u20 20) u56 56)⟩,⟨⟨Z328,(R (R (R Z4584 u32 32) u96 96) u126 126),Z328,Z328⟩,⟨Z1161,Z7014,Z1161,Z1161⟩,Z2021,(R u120 Z2873 120)⟩,⟨⟨Z484,Z5418,Z484,Z484⟩,⟨Z1305,(R (R Z7314 u16 16) u104 104),Z1305,Z1305⟩,(R u43 Z2245 43),(R Z3153 u126 126)⟩,⟨⟨Z753,(R (R Z5761 u32 32) u96 96),Z753,Z753⟩,⟨Z1518,Z7668,Z1518,Z1518⟩,(R u109 (R u107 Z2420 107) 109),Z3496⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3854,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1088,Z6814,Z1088,Z1088⟩,Z1858,(R u120 (R u84 Z2673 84) 120)⟩,⟨⟨Z348,(R (R Z4863 u32 32) u96 96),Z348,Z348⟩,⟨Z1185,Z7078,Z1185,Z1185⟩,Z2062,Z2942⟩,⟨⟨(R u43 Z522 43),Z5510,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1341,(R Z7370 u16 16),Z1341,Z1341⟩,(R u107 Z2277 107),Z3255⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R (R Z5781 u32 32) u96 96) u126 126),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,Z1585,(R u49 Z2505 49),Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5867,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1590,(R u113 Z2510 113)⟩,⟨⟨(R u84 Z183 84),Z3864,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1094,Z6827,Z1094,Z1094⟩,Z1879,(R u49 Z2694 49)⟩,⟨⟨Z353,(R (R Z4927 u32 32) u96 96),Z353,Z353⟩,⟨Z1190,Z7113,Z1190,Z1190⟩,(R u109 (R u107 Z2139 107) 109),Z2962⟩,⟨⟨(R u107 Z548 107),(R (R Z5532 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1349 92),(R (R Z7383 u16 16) u104 104),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u45 Z2305 45),Z3263⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z925 84),(R Z6280 u16 16),(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z1622 u96 96),(R u49 Z2528 49)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4152 u32 32) u78 78) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1112 30),(R Z6917 u16 16),(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z1950,Z2759⟩,⟨⟨Z381,(R (R (R Z5105 u32 32) u78 78) u96 96),Z381,Z381⟩,⟨(R u84 Z1228 84),Z7190,(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2206,(R Z2997 u126 126)⟩,⟨⟨Z602,(R (R Z5614 u32 32) u96 96),Z602,Z602⟩,⟨(R u92 Z1442 92),Z7430,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u109 Z2323 109),Z3392⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1018 84),(R Z6725 u104 104),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1772,(R u49 Z2576 49)⟩,⟨⟨(R Z294 u78 78),(R (R Z4558 u32 32) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1149,Z6967,Z1149,Z1149⟩,(R Z1990 u104 104),(R u120 Z2819 120)⟩,⟨⟨(R u65 Z446 65),(R (R Z5237 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1281,(R Z7281 u104 104),Z1281,Z1281⟩,(R u107 Z2230 107),(R u64 Z3063 64)⟩,⟨⟨Z676,(R (R Z5712 u32 32) u96 96),Z676,Z676⟩,⟨Z1504,Z7574,Z1504,Z1504⟩,(R u45 Z2339 45),Z3460⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,Z6781,Z1042,Z1042⟩,(R u107 Z1827 107),(R u120 Z2659 120)⟩,⟨⟨Z333,(R (R Z4774 u32 32) u96 96),Z333,Z333⟩,⟨Z1167,Z7032,Z1167,Z1167⟩,(R Z2044 u104 104),(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩,⟨⟨Z500,(R Z5441 u126 126),Z500,Z500⟩,⟨(R u30 Z1314 30),(R Z7327 u16 16),(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u43 Z2250 43),(R u64 (R u30 Z3171 30) 64)⟩,⟨⟨Z772,(R (R Z5767 u32 32) u96 96),Z772,Z772⟩,⟨(R u30 Z1529 30),(R Z7676 u104 104),(R u30 Z1529 30),(R u30 Z1529 30)⟩,(R (R Z2482 u104 104) u128 128),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z6044,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1610,(R u113 Z2514 113)⟩,⟨⟨(R u84 Z187 84),Z3880,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1098,Z6858,Z1098,Z1098⟩,Z1887,(R u113 Z2714 113)⟩,⟨⟨Z359,(R (R Z4992 u32 32) u96 96),Z359,Z359⟩,⟨Z1194,Z7153,Z1194,Z1194⟩,Z2175,Z2972⟩,⟨⟨Z559,(R (R Z5545 u32 32) u96 96),Z559,Z559⟩,⟨Z1371,(R Z7388 u16 16),Z1371,Z1371⟩,(R u45 Z2310 45),(R u64 Z3276 64)⟩⟩,⟨⟨⟨Z35,Z3682,Z35,Z35⟩,⟨Z936,Z6334,Z936,Z936⟩,(R u113 (R u65 Z1720 65) 113),(R u49 Z2532 49)⟩,⟨⟨Z261,Z4338,Z261,Z261⟩,⟨Z1125,(R (R Z6926 u16 16) u104 104),Z1125,Z1125⟩,Z1964,(R u120 Z2772 120)⟩,⟨⟨Z387,(R Z5142 u78 78),Z387,Z387⟩,⟨(R u120 (R u84 Z1234 84) 120),Z7197,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,(R u43 Z2214 43),(R u43 Z3018 43)⟩,⟨⟨(R u92 Z608 92),(R (R Z5663 u32 32) u96 96),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1449 92),Z7466,(R u92 Z1449 92),(R u92 Z1449 92)⟩,(R u109 Z2327 109),Z3412⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),Z6736,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,Z1776,(R u113 Z2605 113)⟩,⟨⟨(R Z298 u78 78),(R (R Z4566 u32 32) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1154,(R Z6976 u104 104),Z1154,Z1154⟩,(R Z1995 u104 104),(R u120 Z2823 120)⟩,⟨⟨Z471,(R (R Z5269 u32 32) u96 96),Z471,Z471⟩,⟨Z1290,(R Z7299 u16 16),Z1290,Z1290⟩,(R u107 Z2238 107),(R u45 Z3108 45)⟩,⟨⟨(R Z746 u16 16),(R (R Z5753 u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1509,(R Z7618 u104 104),Z1509,Z1509⟩,(R (R Z2381 u78 78) u126 126),Z3465⟩⟩,⟨⟨⟨Z159,Z3817,Z159,Z159⟩,⟨Z1067,Z6789,Z1067,Z1067⟩,Z1840,(R u84 Z2664 84)⟩,⟨⟨Z340,(R (R Z4828 u32 32) u96 96),Z340,Z340⟩,⟨Z1177,(R Z7054 u16 16),Z1177,Z1177⟩,Z2050,(R u49 Z2902 49)⟩,⟨⟨(R Z507 u78 78),(R (R Z5465 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1324 30),(R (R Z7337 u16 16) u104 104),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u107 Z2270 107),Z3211⟩,⟨⟨Z776,(R (R (R Z5772 u32 32) u96 96) u126 126),Z776,Z776⟩,⟨(R u30 Z1539 30),(R Z7803 u104 104),(R u30 Z1539 30),(R u30 Z1539 30)⟩,(R (R Z2486 u104 104) u128 128),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z906 u20 20),Z6112,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1614,(R u113 Z2519 113)⟩,⟨⟨(R u1 Z200 1),Z3885,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1103 30),(R Z6871 u104 104),(R u30 Z1103 30),(R u30 Z1103 30)⟩,(R u45 Z1892 45),(R u113 Z2725 113)⟩,⟨⟨Z366,(R (R Z5014 u32 32) u96 96),Z366,Z366⟩,⟨Z1198,(R Z7161 u104 104),Z1198,Z1198⟩,Z2179,Z2986⟩,⟨⟨(R Z587 u16 16),(R (R Z5550 u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1385 u28 28),(R Z7417 u104 104),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u109 Z2314 109),Z3320⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z960 u20 20),Z6478,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1748,(R u113 Z2552 113)⟩,⟨⟨Z272,(R (R Z4432 u32 32) u96 96),Z272,Z272⟩,⟨Z1137,Z6938,Z1137,Z1137⟩,Z1969,Z2787⟩,⟨⟨Z396,(R (R (R Z5151 u32 32) u78 78) u96 96),Z396,Z396⟩,⟨(R u120 Z1243 120),Z7236,(R u120 Z1243 120),(R u120 Z1243 120)⟩,(R u43 Z2222 43),(R u107 Z3035 107)⟩,⟨⟨(R u45 Z622 45),(R (R Z5667 u32 32) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 (R u84 Z1459 84) 92),(R Z7474 u104 104),(R u92 (R u84 Z1459 84) 92),(R u92 (R u84 Z1459 84) 92)⟩,(R u45 Z2331 45),Z3433⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,⟨(R u84 Z1028 84),(R Z6758 u104 104),(R u84 Z1028 84),(R u84 Z1028 84)⟩,Z1780,(R u113 Z2617 113)⟩,⟨⟨Z309,(R (R Z4578 u32 32) u96 96),Z309,Z309⟩,⟨Z1158,Z6980,Z1158,Z1158⟩,Z2017,Z2839⟩,⟨⟨Z478,(R (R Z5274 u32 32) u96 96),Z478,Z478⟩,⟨Z1301,(R Z7303 u16 16),Z1301,Z1301⟩,Z2242,(R u109 Z3147 109)⟩,⟨⟨Z750,(R (R Z5758 u32 32) u96 96),Z750,Z750⟩,⟨(R Z1515 u94 94),Z7663,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u45 (R u43 Z2395 43) 45),Z3491⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3830,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1076,Z6811,Z1076,Z1076⟩,Z1850,(R u84 Z2670 84)⟩,⟨⟨Z345,(R (R Z4860 u32 32) u96 96),Z345,Z345⟩,⟨Z1181,(R (R Z7062 u16 16) u104 104),Z1181,Z1181⟩,Z2056,(R u113 Z2930 113)⟩,⟨⟨(R Z511 u78 78),(R (R Z5470 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1335 92),(R Z7341 u16 16),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u107 Z2274 107),(R u64 Z3220 64)⟩,⟨⟨Z821,(R (R (R Z5777 u32 32) u96 96) u126 126),Z821,Z821⟩,Z1572,(R u49 Z2495 49),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z921 84),(R Z6236 u16 16),(R u84 Z921 84),(R u84 Z921 84)⟩,Z1618,(R u49 Z2523 49)⟩,⟨⟨(R u65 Z226 65),(R (R Z4012 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1108,(R Z6895 u104 104),Z1108,Z1108⟩,(R u109 Z1930 109),Z2744⟩,⟨⟨(R Z377 u16 16),(R (R (R Z5019 u32 32) u96 96) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1222 u20 20) u32 32),(R Z7176 u16 16),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,Z2202,(R Z2993 u126 126)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5609 u32 32) u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1390 92),Z7426,(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u109 Z2319 109),Z3353⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z969 84),(R Z6715 u16 16),(R u84 Z969 84),(R u84 Z969 84)⟩,Z1768,(R u113 Z2556 113)⟩,⟨⟨Z285,(R (R Z4514 u32 32) u96 96),Z285,Z285⟩,⟨(R Z1145 u94 94),Z6944,(R Z1145 u94 94),(R Z1145 u94 94)⟩,Z1986,(R u120 Z2815 120)⟩,⟨⟨(R Z405 u104 104),(R (R (R Z5156 u32 32) u78 78) u96 96),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1261,Z7270,Z1261,Z1261⟩,(R u107 Z2226 107),(R u107 Z3044 107)⟩,⟨⟨(R u109 Z659 109),(R (R Z5708 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1468 30),Z7570,(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u45 Z2335 45),Z3451⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R Z6773 u16 16) u104 104),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,(R u43 Z1789 43),(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z329,(R (R Z4586 u32 32) u96 96),Z329,Z329⟩,⟨Z1163,(R Z7016 u104 104),Z1163,Z1163⟩,Z2022,(R u120 Z2879 120)⟩,⟨⟨Z488,Z5420,Z488,Z488⟩,⟨Z1306,(R Z7317 u16 16),Z1306,Z1306⟩,(R u43 Z2246 43),(R u64 (R u30 Z3162 30) 64)⟩,⟨⟨Z755,(R (R Z5762 u32 32) u96 96),Z755,Z755⟩,⟨(R u30 Z1525 30),Z7669,(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u109 (R u107 Z2421 107) 109),Z3498⟩⟩,⟨⟨⟨Z178,Z3858,Z178,Z178⟩,⟨Z1089,Z6822,Z1089,Z1089⟩,Z1859,(R u84 Z2674 84)⟩,⟨⟨Z349,(R (R Z4865 u32 32) u96 96),Z349,Z349⟩,⟨Z1186,(R Z7101 u104 104),Z1186,Z1186⟩,Z2064,Z2946⟩,⟨⟨(R u43 Z530 43),(R (R Z5511 u32 32) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1342,(R (R Z7371 u16 16) u104 104),Z1342,Z1342⟩,(R u107 Z2278 107),(R Z3258 u128 128)⟩,⟨⟨(R Z828 u96 96),(R (R Z5782 u32 32) u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,Z1586,(R u113 Z2506 113),Z3557⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26451 ok26451)
