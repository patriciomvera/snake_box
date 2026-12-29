import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s41193 : Store4 := (N (N (N (N (N (L 3589 215361 12667242704938 3589) (L 15482395 10464695169040 15482395 15482395) (L 97855 24469072926 97855 97855) (L 24202299619416 8881881805275208 24202299619416 24202299619416)) (N (L 9808650761 199029 24739606566 9808650761) (L 85543 14038120562704 85543 85543) (L 10890808901 13766462832680 10890808901 10890808901) (L 6561611424266754092 29974125606 6561611424266754092 6561611424266754092)) (N (L 10607664651 51150876 64022636 10607664651) (L 15450533427 7471614250740760 15450533427 15450533427) (L 10892384841 28502960186 10892384841 10892384841) (L 32831091 6486174799520776 32831091 32831091)) (N (L 28635902613 66143868 28635902613 28635902613) (L 33200369331 58769436 33200369331 33200369331) (L 25473561 13768341880886 25473561 25473561) (L 216337 36741132 216337 216337))) (N (N (L 99979 216397 82000 99979) (L 10069198377858062 19344144400 10069198377858062 10069198377858062) (L 34141467830 6556821374921758 34141467830 34141467830) (L 118467 13074975980552 118467 118467)) (N (L 27022140041 213919 25545964586 27022140041) (L 7661178377 11565283686424 7661178377 7661178377) (L 27029768328 8881052876580904 27029768328 27029768328) (L 64874163 108136 64874163 64874163)) (N (L 14177456430726 44123688 14177456430726 14177456430726) (L 8527149196461202 17475181248536 8527149196461202 8527149196461202) (L 124627 28507678796 124627 124627) (L 129661 32784836616 129661 129661)) (N (L 14429703 14594749278262 14429703 14429703) (L 8668436978551958 14592978742300 8668436978551958 8668436978551958) (L 63051 8952248134058038 63051 63051) (L 212253 12665895809038 212253 212253))) (N (N (L 39129733 212315 32791128172 39129733) (L 30241275537 7892863572529168 30241275537 30241275537) (L 100933 8950595645378590 100933 100933) (L 26511909 28361956366 26511909 26511909)) (N (L 40705675 13424494929936 26354944056 40705675) (L 48583305 8947708622027800 48583305 48583305) (L 8247326714725514 7191378906877996 8247326714725514 8247326714725514) (L 34021435061 9639007623176 34021435061 34021435061)) (N (L 38084233 15415736567336 38084233 38084233) (L 10844765592766484 21223193628 10844765592766484 10844765592766484) (L 8600133718083732 7190143030029364 8600133718083732 8600133718083732) (L 66975423 9776977157132 66975423 66975423)) (N (L 9857674860046344 26894700608 9857674860046344 9857674860046344) (L 14969369 33855406108 14969369 14969369) (L 104091 7895892866672698 104091 104091) (L 197927 19087794190 197927 197927))) (N (N (L 37556871 202089 25544391716 37556871) (L 7125357093 7049263269832720 7125357093 7125357093) (L 30791797381 34135407656 30791797381 30791797381) (L 27562537 58540112 27562537 27562537)) (N (L 4830535838627795972 14044985595928 16792278849592 4830535838627795972) (L 14641550861 27688737816 14641550861 14641550861) (L 29581743300 28501387316 29581743300 29581743300) (L 33353271 5851894024521736 33353271 33353271)) (N (L 11416119827 32803 11416119827 11416119827) (L 16792295917716 15415736553500 16792295917716 16792295917716) (L 126675 17478939344948 126675 126675) (L 208131 22316862476 208131 208131)) (N (L 29167530633 14183643782220 29167530633 29167530633) (L 11056284949046298 15421642156060 11056284949046298 11056284949046298) (L 66437853 17482160576576 66437853 66437853) (L 212277 38838292 212277 212277)))) (N (N (N (L 4650039322884967428 222127 46743602 4650039322884967428) (L 49100435 6414020422152208 49100435 49100435) (L 8740695583 27421874206 8740695583 8740695583) (L 59093665 8952251086848076 59093665 59093665)) (N (L 4758337233298133510 203659 43556902 4758337233298133510) (L 24606232199 17336668028944 24606232199 24606232199) (L 10890807817 15415736565800 10890807817 10890807817) (L 12886153764588622 55403570 12886153764588622 12886153764588622)) (N (L 9505142734590982 28505319452 16793889463364 9505142734590982) (L 5516420955041973266 12802240574488 5516420955041973266 5516420955041973266) (L 10892382737 52465728 10892382737 10892382737) (L 33355371 6697693350490120 33355371 33355371)) (N (L 14592728181394 66684542 14592728181394 14592728181394) (L 24878337687 12805997094940 24878337687 24878337687) (L 59093717 15417615614006 59093717 59093717) (L 202005 32785885196 202005 202005))) (N (N (L 68101 201041 64045172 68101) (L 21650812559 17336668010512 21650812559 21650812559) (L 42966744120 8949358694788126 42966744120 42966744120) (L 120483 15346760174604 120483 120483)) (N (L 7048438653193348 210303 44620842 7048438653193348) (L 14107824677 12802238986264 14107824677 14107824677) (L 104011 24204306476 104011 104011) (L 32828019 64071284 32828019 32828019)) (N (L 10876100109 12392071981096 10876100109 10876100109) (L 7664330277 8950594840072216 7664330277 7664330277) (L 6128983214411523140 28508203086 6128983214411523140 6128983214411523140) (L 26130210416732 13487292057608 26130210416732 26130210416732)) (N (L 40185479 17343528368182 40185479 40185479) (L 7664855593 24981304348 7664855593 7664855593) (L 114397 14181197185082 114397 114397) (L 220445 21512116238 220445 220445))) (N (N (L 43326085 213345 11429465836580 43326085) (L 30107057296 24196966416 30107057296 30107057296) (L 11428727301 8952244912832542 11428727301 11428727301) (L 32809257124 29967818766 32809257124 32809257124)) (N (L 53302923 19344949264 48290872 53302923) (L 10492234942923786 11565289984024 10492234942923786 10492234942923786) (L 10354461197 7473128763594796 10354461197 10354461197) (L 34021419701 5850382196022280 34021419701 34021419701)) (N (L 42279565 51206188 42279565 42279565) (L 24340417173 15414394371100 24340417173 24340417173) (L 61011 8949361647578164 61011 61011) (L 66976481 12253578421260 66976481 66976481)) (N (L 9857679021582344 28496930880 9857679021582344 9857679021582344) (L 14963225 15420031537180 14963225 14963225) (L 25475669 8952248670928954 25475669 25475669) (L 208167 21513689108 208167 208167))) (N (N (L 39657095 200045 43046948 39657095) (L 5263726380768838660 8949219376785424 5263726380768838660 5263726380768838660) (L 8036632797480068 7471478959269928 8036632797480068 8036632797480068) (L 28628555 15346766466084 28628555 28628555)) (N (L 27560057483 17480959458328 49863742 27560057483) (L 23264578189 34131213336 23264578189 23264578189) (L 15145852569740 25012237366 15145852569740 15145852569740) (L 66973367 11288275077128 66973367 66973367)) (N (L 11422413333 52528712 11422413333 11422413333) (L 8470687255 13766999693340 8470687255 8470687255) (L 114327 8880229853466676 114327 114327) (L 200969 22853735436 200969 200969)) (N (L 7610840062175368 17482178690124 7610840062175368 7610840062175368) (L 25684698779 17484844941340 25684698779 25684698779) (L 17347430951116 17482429013056 17347430951116 17347430951116) (L 210231 12666437398564 210231 210231)))) (N (N (N (L 83589 206149 13081438616632 83589) (L 9998687764228108 8876926486720528 9998687764228108 9998687764228108) (L 17062196791 34132786206 17062196791 17062196791) (L 6381115388755739682 8952252160589908 6381115388755739682 6381115388755739682)) (N (L 22722974343 215971 13079008017446 22722974343) (L 12529537205382 8950593766330384 12529537205382 12529537205382) (L 5911824443228325896 7895065817026600 5911824443228325896 5911824443228325896) (L 25168269069390 15349992946744 25168269069390 25168269069390)) (N (L 27821153927 34142485532 32779590736 27821153927) (L 32662973107 8879264022688792 32662973107 32662973107) (L 13040392721 58769472 13040392721 13040392721) (L 66451179 12662666194952 66451179 66451179)) (N (L 6565395 14592710305827 6565395 6565395) (L 33201942195 14592710305820 33201942195 33201942195) (L 59093657 7895067696074806 59093657 59093657) (L 200983 16786373255180 200983 200983))) (N (N (L 18092549 214357 25543367742 18092549) (L 25677346447 10877021469712 25677346447 25677346447) (L 42966744120 8879264827995166 42966744120 42966744120) (L 117349 14525347691532 117349 117349)) (N (L 71179 217471 16790399802410 71179) (L 44388005 14588952197144 44388005 44388005) (L 28089931 26888671276 28089931 28089931) (L 32827989 28371361860 32827989 32827989)) (N (L 9575649051678728 22591340584 9575649051678728 9575649051678728) (L 15717393957 8881875362824216 15717393957 15717393957) (L 29181184661 30120394836 29181184661 29181184661) (L 66448093 16785836384264 66448093 66448093)) (N (L 41758343 26221248570 41758343 41758343) (L 8739122713 15418152481820 8739122713 8739122713) (L 113307 17479744651322 113307 113307) (L 218399 22854259726 218399 218399))) (N (N (L 51726981 220075 22860026916 51726981) (L 20003 26881331216 20003 20003) (L 28642218693 24471694376 28642218693 28642218693) (L 29150759 29974151206 29150759 29150759)) (N (L 6047406603 26212317208 13493740800056 6047406603) (L 12804953031818 7893139524179992 12804953031818 12804953031818) (L 14651005453 7895890987624492 14651005453 14651005453) (L 17350255028404 11291504691208 17350255028404 17350255028404)) (N (L 13380115 17480964701228 13380115 13380115) (L 32931932837 12392068042780 32931932837 32931932837) (L 60951 8879267780785204 60951 60951) (L 197891 21511591948 197891 197891)) (N (L 24872563351 33865660480 24872563351 24872563351) (L 24878338713 14595931543580 24878338713 24878338713) (L 24422989 14595394670656 24422989 24422989) (L 203051 22855832596 203051 203051))) (N (N (L 52252295 197999 22039011364 52252295) (L 30783394469 7893825645210640 30783394469 30783394469) (L 54366919 12529510149160 54366919 54366919) (L 61707947 58542116 61707947 61707947)) (N (L 11839114384516 99868 51435588 11839114384516) (L 88745 7049264343574552 88745 88745) (L 6020685853485732934 27696602166 6020685853485732934 6020685853485732934) (L 25854391406680 6485350165793800 25854391406680 25854391406680)) (N (L 4973805503337735172 55658068 4973805503337735172 4973805503337735172) (L 8470154775 47212572 8470154775 8470154775) (L 8670640303869078 8951423231895604 8670640303869078 8670640303869078) (L 203021 24732790796 203021 203021)) (N (L 7612490269927560 17345794844707 7612490269927560 7612490269927560) (L 25145726619 11566095290398 25145726619 25145726619) (L 48671 17347405463616 48671 48671) (L 205113 22053703716 205113 205113)))) (N (N (N (L 83591 216393 24738061368 83591) (L 19528687036428 37763088 19528687036428 19528687036428) (L 34275686071 7471477617092638 34275686071 34275686071) (L 117443 15346490689544 117443 117443)) (N (L 22722974341 199555 22309031974 22722974341) (L 86569 8881874289082384 86569 86569) (L 27030030985 7895340694935592 27030030985 27030030985) (L 64875251 55412804 64875251 64875251)) (N (L 10877042234502 17475986540062 10877042234502 10877042234502) (L 25146779283 14176633782296 25146779283 25146779283) (L 43603 28506630216 43603 43603) (L 66975419 35692552 66975419 66975419)) (N (L 8138259 17480966798388 8138259 8138259) (L 6697699689188502 12806265531420 6697699689188502 6697699689188502) (L 63069 7895892329801782 63069 63069) (L 217369 16786373269516 217369 217369))) (N (N (L 9710085 210263 41998416 9710085) (L 7824008820894862 11564216242192 7824008820894862 7824008820894862) (L 36419 14589757521950 36419 36419) (L 27576869 29967306764 27576869 27576869)) (N (L 37558923 26210220048 46702642 37558923) (L 44387977 21246262296 44387977 44387977) (L 53843595 33868019756 53843595 53843595) (L 30714421 58514536 30714421 30714421)) (N (L 19499129481 14041341789736 19499129481 19499129481) (L 15718443541 41434140 15718443541 15718443541) (L 8600134121530564 34150087776 8600134121530564 8600134121530564) (L 13449173917023294 16785836398600 13449173917023294 13449173917023294)) (N (L 7656975893 17343529416762 7656975893 7656975893) (L 8739121705 27400372252 8739121705 8739121705) (L 108235 8950599403475002 108235 108235) (L 202021 37265422 202021 202021))) (N (N (L 10228231 207203 6697697108586532 10228231) (L 85667 33860679696 85667 85667) (L 28641168005 27424495656 28641168005 28641168005) (L 27577929 114336 27577929 27577929)) (N (L 10342375949 13425302336536 16792278835256 10342375949) (L 16105366963338 25004373016 16105366963338 16105366963338) (L 5984586550283113484 25011713076 5984586550283113484 5984586550283113484) (L 126583 13078211099656 126583 126583)) (N (L 7400970914441363 48788515 7400970914441363 7400970914441363) (L 16792295924900 13766462820380 16792295924900 16792295924900) (L 111303 14180391878708 111303 111303) (L 204035 11288805656588 204035 204035)) (N (L 29167530645 14045667956808 29167530645 29167530645) (L 24878076056 14596199980060 24878076056 24878076056) (L 24418845 14183613110336 24418845 24418845) (L 199987 6697694961102868 199987 199987))) (N (N (L 5507387911 209263 16789594495012 5507387911) (L 8034429471640226 7894100523119632 8034429471640226 8034429471640226) (L 54365831 8949360036965416 54365831 54365831) (L 16805829165 29973601316 16805829165 16805829165)) (N (L 14041895736452 26221245468 64022608 14041895736452) (L 91699 8878851705825304 91699 91699) (L 15283559959694 34139077686 15283559959694 15283559959694) (L 25854388252728 11425715604488 25854388252728 25854388252728)) (N (L 28628560531 58803808 28628560531 28628560531) (L 5588619561984085014 52465692 5588619561984085014 5588619561984085014) (L 45653 12806267106358 45653 45653) (L 208143 12663202541580 208143 208143)) (N (L 7616011 17347405463619 7616011 7616011) (L 17205419664538 23126890526 17205419664538 17205419664538) (L 114335 8880507415730248 114335 114335) (L 219451 13079022697510 219451 219451))))) (N (N (N (N (L 5637 217409 44646442 5637) (L 41760403 5569595485728784 41760403 41760403) (L 8740697655 25005945886 8740697655 8740697655) (L 24202299619408 8952250549977160 24202299619408 24202299619408)) (N (L 9808654857 202101 6697697377021990 9808654857) (L 10351222039006754 14175560040464 10351222039006754 10351222039006754) (L 14112034373 14041341788200 14112034373 14112034373) (L 12815647311435820 55399466 12815647311435820 12815647311435820)) (N (L 10611335695 26894700572 13494539814974 10611335695) (L 5514450355327091730 7893826718952472 5514450355327091730 5514450355327091730) (L 13040393805 30113579066 13040393805 13040393805) (L 32831083 23926432776 32831083 32831083)) (N (L 28635900549 66123843 28635900549 28635900549) (L 25684176551 66123804 25684176551 25684176551) (L 45641 14043220836406 45641 45641) (L 218385 36753420 218385 218385))) (N (N (L 83603 218445 82024 83603) (L 10069198377856014 13763241588752 10069198377856014 10069198377856014) (L 17480431529118 12528167971870 17480431529118 17480431529118) (L 118435 29966258184 118435 118435)) (N (L 27022144137 215421 44605482 27022144137) (L 14107824679 11840162641944 14107824679 14107824679) (L 14870436743304 8951421621282856 14870436743304 14870436743304) (L 65922739 114280 65922739 65922739)) (N (L 14177456166022 51204136 14177456166022 14177456166022) (L 8527424074368146 7472851201331224 8527424074368146 8527424074368146) (L 108179 30118297676 108179 108179) (L 16809519725 6909211901459464 16809519725 16809519725)) (N (L 5009904806540354566 15417615608867 5009904806540354566 5009904806540354566) (L 8668436843023510 15417615608860 8668436843023510 8668436843023510) (L 38427 8954172279420982 38427 38427) (L 215325 42015758 215325 215325))) (N (N (L 43324037 218459 6485353923890212 43324037) (L 30241272465 8948394743058448 30241272465 30241272465) (L 11428729413 8880501778585630 11428729413 11428729413) (L 64342725 29972569102 64342725 64342725)) (N (L 44899979 13424763366416 48275512 44899979) (L 12667110115464 22588444696 12667110115464 12667110115464) (L 105037 7261747651579948 105037 105037) (L 32947153589 8594625800443912 32947153589 32947153589)) (N (L 42279567 15419379335208 42279567 42279567) (L 24877819557 13765120637980 24877819557 24877819557) (L 45639 7471618008837172 45639 45639) (L 66973375 9776985021452 66973375 66973375)) (N (L 9857679021583380 27423184960 9857679021583380 9857679021583380) (L 8739115545 34124365852 8739115545 8739115545) (L 128667 8881055292500026 128667 128667) (L 200999 16786641690638 200999 200999))) (N (N (L 39654023 207209 26349701156 39654023) (L 5262036981152760836 7190000759236624 5262036981152760836 5262036981152760836) (L 7473132551373956 12392071194664 7473132551373956 7473132551373956) (L 12673603213496360 58540140 12673603213496360 12673603213496360)) (N (L 4830535840239196682 14594741413912 26356516926 4830535840239196682) (L 14641547789 28494047256 14641547789 14641547789) (L 15145852569740 30112006196 15145852569740 15145852569740) (L 66973427 6485212726839304 66973427 66973427)) (N (L 3898878469 83520 3898878469 3898878469) (L 93751 17339889242140 93751 93751) (L 108183 7191379980619828 108183 108183) (L 209815 11426250902540 209815 209815)) (N (L 29173826201 14595952257100 29173826201 29173826201) (L 11056284949042202 17345794844700 11056284949042202 11056284949042202) (L 58043085 14596199980096 58043085 58043085) (L 214325 38852628 214325 214325)))) (N (N (N (L 69253 198981 13080633310258 69253) (L 49100427 6554757911556112 49100427 49100427) (L 17062723127 28495620126 17062723127 17062723127) (L 15491736383648 8881057976854606 15491736383648 15491736383648)) (N (L 4758337233298133508 211321 43569190 4758337233298133508) (L 31052354215 17474107506704 31052354215 31052354215) (L 14112033289 17339889254440 14112033289 14112033289) (L 25168269071462 29977268274 25168269071462 25168269071462)) (N (L 21378702987 30107549724 28364880 21378702987) (L 5516420955310408722 7049676660438040 5516420955310408722 5516420955310408722) (L 13040393745 53516352 13040393745 13040393745) (L 33355323 12662658330632 33355323 33355323)) (N (L 14592727393412 13424772803636 14592727393412 14592727393412) (L 33200369319 24175994908 33200369319 33200369319) (L 56994505 17341768302646 56994505 56994505) (L 205077 13487828928524 205077 205077))) (N (N (L 3412485 206161 25543352382 3412485) (L 25677872791 17474107488272 25677872791 25677872791) (L 42966744120 12803045880862 42966744120 42966744120) (L 124611 15349176102924 124611 124611)) (N (L 7048439726935172 211867 8598478654572586 7048439726935172) (L 14103628297 20417886232 14103628297 14103628297) (L 20748875 24472742956 20748875 20748875) (L 30729813 29980414014 30729813 30729813)) (N (L 10876100105 13424501221416 10876100105 10876100105) (L 7664330261 7895888303269912 7664330261 7664330261) (L 6128138514200037396 30118821966 6128138514200037396 6128138514200037396) (L 26130210412636 13487298349064 26130210412636 26130210412636)) (N (L 48050839 17479217511478 48050839 48050839) (L 7664855577 13768878748700 7664855577 7664855577) (L 113363 14593515618362 113363 113363) (L 210207 21512117262 210207 210207))) (N (N (L 51714693 215393 11429472128036 51714693) (L 15414813339792 24465402896 15414813339792 15414813339792) (L 5840188786643076100 8954169058195486 5840188786643076100 5840188786643076100) (L 118375 29967834126 118375 118375)) (N (L 7118946179815563 26210238480 32797419576 7118946179815563) (L 25144153739 7048439709847576 25144153739 25144153739) (L 14649955853 7895341231806508 14649955853 14649955853) (L 32943483573 19094576136 32943483573 32943483573)) (N (L 42279561 13424770706476 42279561 42279561) (L 32930883237 17338547059740 32930883237 32930883237) (L 42519 12805998670900 42519 42519) (L 130785 12665895284748 130785 130785)) (N (L 21649239701 28505319488 21649239701 21649239701) (L 5622748059043647512 17344184225820 5622748059043647512 5622748059043647512) (L 25475661 8954172816291898 25475661 25475661) (L 216361 16789066016788 216361 216361))) (N (N (L 43851399 203117 43047972 43851399) (L 5263726381305709572 6556819495873552 5263726381305709572 5263726381305709572) (L 101959 7893691427481640 101959 101959) (L 28628523 15348377084964 28628523 28628523)) (N (L 27552717445 21918923804 32798992446 27552717445) (L 45435533 6415945641256984 45435533 45435533) (L 29581740172 47743030 29581740172 29581740172) (L 64868023 11288276649992 64868023 64868023)) (N (L 7121152517 53577292 7121152517 7121152517) (L 8470160935 14041878648860 8470160935 8470160935) (L 126663 8950598598168628 126663 126663) (L 206089 23927481356 206089 206089)) (N (L 7612490269928596 15421642156067 7612490269928596 7612490269928596) (L 33738815155 17488603052060 33738815155 33738815155) (L 49759 15421642156096 49759 49759) (L 213303 43073572 213303 213303)))) (N (N (N (L 99973 209221 24738046008 99973) (L 19528687039508 8947295231422480 19528687039508 19528687039508) (L 17062196767 6415946446563358 17062196767 17062196767) (L 118501 8954176305952852 118501 118501)) (N (L 27017941639 217465 8598478117701670 27017941639) (L 15829951401634 8880499899537424 15829951401634 15829951401634) (L 5912387942937561096 8880228242853928 5912387942937561096 5912387942937561096) (L 124531 29978843192 124531 124531)) (N (L 27824824975 42810398 32779589736 27824824975) (L 25146254995 8949632767390744 25146254995 25146254995) (L 13040390673 66123840 13040390673 13040390673) (L 66451131 8597649457442824 66451131 66451131)) (N (L 8139287 15417347172387 8139287 8139287) (L 24608853655 15417347172380 24608853655 24608853655) (L 56988313 8950598866604086 56988313 56988313) (L 211225 18818846732 211225 211225))) (N (N (L 5511685 217429 26348658756 5511685) (L 7821947101064334 8947707548285968 7821947101064334 7821947101064334) (L 83919416 8949633572697118 83919416 83919416) (L 28627557 15349981412364 28627557 28627557)) (N (L 3938827 219519 24742752306 3938827) (L 24874667685 15413589063704 24874667685 24874667685) (L 20747787 27425544236 20747787 20747787) (L 32827957 28371376196 32827957 32827957)) (N (L 18702439554060 22566174760 18702439554060 18702439554060) (L 15717393941 8952244107526168 15717393941 15717393941) (L 32941386437 33878505556 32941386437 32941386437) (L 34022746332 18281975816 34022746332 34022746332)) (N (L 48053911 14594750326842 48053911 48053911) (L 17068599 17342305170460 17068599 17068599) (L 114379 7472855764734010 114379 114379) (L 220447 23928005646 220447 220447))) (N (N (L 6907426824589445 221537 23933772836 6907426824589445) (L 22051 27418204176 22051 22051) (L 30789702341 25008567336 30789702341 30789702341) (L 64868007 82003 64868007 64868007)) (N (L 10342373899 42807320 24723365944 10342373899) (L 16105367230114 8948670694709272 16105367230114 16105367230114) (L 14649952781 8951422158153772 14649952781 14649952781) (L 16868812368052 12253577372680 16868812368052 16868812368052)) (N (L 39660179 51210292 39660179 39660179) (L 32931932821 12529507520540 32931932821 32931932821) (L 6165082517612825622 8949636525487156 6165082517612825622 6165082517612825622) (L 199939 16789063919628 199939 199939)) (N (L 24870465161 33874049088 24870465161 24870465161) (L 24877814425 15420568410140 24877814425 24877814425) (L 32815701 15420031537216 32815701 32815701) (L 207147 23929578516 207147 207147))) (N (N (L 6977933276680327 201071 16789594480676 6977933276680327) (L 24338844293 8878988071037968 24338844293 24338844293) (L 60658375 7049403930012712 60658375 60658375) (L 33616139434 15349987703844 33616139434 33616139434)) (N (L 14038137640068 26219669532 53328 14038137640068) (L 88721 7190001832978456 88721 88721) (L 6020121941324106766 28501911606 6020121941324106766 6020121941324106766) (L 25854391406648 22315813896 25854391406648 25854391406648)) (N (L 4974933052512019460 55617603 4974933052512019460 4974933052512019460) (L 15988452903 47737884 15988452903 15988452903) (L 111193 8881879120920628 111193 111193) (L 206093 6908800121466892 206093 206093)) (N (L 79387 17345794844739 79387 79387) (L 33737762475 7048440515153950 33737762475 33737762475) (L 115423 17484844941376 115423 115423) (L 210235 22053705764 210235 210235)))) (N (N (N (L 99975 221513 16792290388024 99975) (L 81439 12388846811152 81439 81439) (L 34275686047 7893690085304350 34275686047 34275686047) (L 117411 15346759126024 117411 117411)) (N (L 27017941637 201607 16789862930470 27017941637) (L 7661178405 8952243033784336 7661178405 7661178405) (L 29178038921 8880503120762920 29178038921 29178038921) (L 65923827 42576 65923827 65923827)) (N (L 7258857692533894 17476666063902 7258857692533894 7258857692533894) (L 32664022707 14588952215576 32664022707 32664022707) (L 58963 30117249096 58963 58963) (L 65922747 35704840 65922747 65922747)) (N (L 14429715 24470388790 14429715 14429715) (L 8668436978558118 24444431388 8668436978558118 8668436978558118) (L 47643 8881054755629110 47643 47643) (L 218393 16786373270540 218393 218393))) (N (N (L 18098693 213335 32791128144 18098693) (L 7824008685366414 7048438636105744 7824008685366414 7824008685366414) (L 101059 15414394388510 101059 101059) (L 30726757 28356696076 30726757 30726757)) (N (L 40704651 13422884311056 46716978 40704651) (L 48583333 6344065068055576 48583333 48583333) (L 61710027 34136456236 61710027 61710027) (L 16807930421 6483563459385352 16807930421 16807930421)) (N (L 21647138445 14044989790248 21647138445 21647138445) (L 15717386773 12390725860380 15717386773 15717386773) (L 7755433910044820 34157427836 7755433910044820 7755433910044820) (L 13449173914926142 16785836399624 13449173914926142 13449173914926142)) (N (L 7656975881 17479754382394 7656975881 7656975881) (L 8739121689 27669331996 8739121689 8739121689) (L 128723 7895343110854714 128723 128723) (L 204069 37277710 204069 204069))) (N (N (L 6036999 209251 12666416427044 6036999) (L 87715 34129116176 87715 87715) (L 30791801541 28498241576 30791801541 30791801541) (L 27577897 28369829950 27577897 27577897)) (N (L 10346570253 20417889816 24724426808 10346570253) (L 88621 39878680 88621 88621) (L 5984586549879670796 47218740 5984586549879670796 5984586549879670796) (L 61043 21510541320 61043 61043)) (N (L 76309 48842298 76309 76309) (L 16792295924884 14041341775900 16792295924884 16792295924884) (L 126681 14592710311988 126681 126681) (L 205711 11288811948044 205711 205711)) (N (L 24870464137 14183106911304 24870464137 24870464137) (L 24877551768 15420836846620 24877551768 24877551768) (L 32815645 14595931543616 32815645 32815645) (L 202035 12664268943380 202035 202035))) (N (N (L 3359904261 218023 22860551206 3359904261) (L 8033879178167428 8879262948946960 8033879178167428 8033879178167428) (L 60657287 12804388058152 60657287 60657287) (L 12815647313021004 55397414 12815647313021004 12815647313021004)) (N (L 14041896524420 16795164 55400 14041896524420) (L 7933291059 8949220450527256 7933291059 7933291059) (L 29850702990 48791610 29850702990 29850702990) (L 25854119817272 6485625043702792 25854119817272 25854119817272)) (N (L 28635900563 58769475 28635900563 28635900563) (L 25684176563 53516316 25684176563 25684176563) (L 23374361 7049680686969910 23374361 23374361) (L 211217 12663203065868 211217 211217)) (N (L 15481371 17347424090208 15481371 15481371) (L 17205419660442 7048715393062942 17205419660442 17205419660442) (L 115297 7895894745720904 115297 115297) (L 209815 13491339560998 209815 209815))))) (N (N (N (N (L 5639 219457 13079559568426 5639) (L 41760395 20438855696 41760395 41760395) (L 8740697631 41451550 8740697631 8740697631) (L 24202299617360 8954174695340104 24202299617360 24202299617360)) (N (L 4758337232222555140 205173 12666684862502 4758337232222555140) (L 10351220159693830 14587878473744 10351220159693830 10351220159693830) (L 14112034313 14178781265960 14112034313 14112034313) (L 17074804303 58545194 17074804303 17074804303)) (N (L 10611334667 27431573532 13494546106430 10611334667) (L 5516420955310679586 8878989144779800 5516420955310679586 5516420955310679586) (L 10892384785 33871689786 10892384785 10892384785) (L 32831035 12250347758600 32831035 32831035)) (N (L 12389946041476 66160252 12389946041476 12389946041476) (L 25684176535 66649116 25684176535 25684176535) (L 23368217 14180660314166 23368217 23368217) (L 220433 36755468 220433 220433))) (N (N (L 99987 210255 82028 99987) (L 21650814607 14038120544272 21650814607 21650814607) (L 34141467806 7471615056047134 34141467806 34141467806) (L 124651 15343538936844 124651 124651)) (N (L 5921439234722948 219517 44617770 5921439234722948) (L 14103629321 39860248 14103629321 14103629321) (L 29043821704 8881877510307880 29043821704 29043821704) (L 8813030826419378 108140 8813030826419378 8813030826419378)) (N (L 74257 12392068042787 74257 74257) (L 8527424342803602 7895063669542936 8527424342803602 8527424342803602) (L 109141 33876408396 109141 109141) (L 13378667733375068 13074975194120 13378667733375068 13378667733375068)) (N (L 40185491 15417615615542 40185491 40185491) (L 94777 17341768297500 94777 94777) (L 63003 13768878751802 63003 63003) (L 217373 13078212672526 217373 217373))) (N (N (L 51712645 207763 22323153956 51712645) (L 21650550928 23123220496 21650550928 21650550928) (L 13578310213 8881051534403614 13578310213 13578310213) (L 64342693 55385102 64342693 64342693)) (N (L 53288587 19344147984 48287800 53288587) (L 10492233063875594 6344752262828056 10492233063875594 10492233063875594) (L 14651005515 7895066353897516 14651005515 14651005515) (L 34021427925 11014210853896 34021427925 34021427925)) (N (L 21647137417 17480963652648 21647137417 21647137417) (L 24877819541 14039999593500 24877819541 24877819541) (L 61017 7893830477048884 61017 61017) (L 17557085600958 19900934156 17557085600958 17557085600958)) (N (L 5047131659050690568 27431573568 5047131659050690568 5047131659050690568) (L 17068585 14045636759580 17068585 17068585) (L 8811378329097370 8951424037201978 8811378329097370 8811378329097370) (L 202023 12665897381908 202023 202023))) (N (N (L 43848327 209257 43032612 43848327) (L 5263726381306497570 7893688206256144 5263726381306497570 5263726381306497570) (L 8036082504795268 7049266491058216 8036082504795268 8036082504795268) (L 120427 58540142 120427 120427)) (N (L 4830535840239196676 15419375140888 49848382 4830535840239196676) (L 45438629 30104666136 45438629 45438629) (L 27567687820 33870116916 27567687820 27567687820) (L 64874167 22047377416 64874167 64874167)) (N (L 7121154581 34368 7121154581 7121154581) (L 7664854567 17477328719900 7664854567 7664854567) (L 114375 7472854959427636 114375 114375) (L 222127 8596413043723276 222127 222127)) (N (L 29173822089 14595960645708 29173822089 29173822089) (L 11056284544029722 17483234322460 11056284544029722 11056284544029722) (L 66435797 15420836846656 66435797 66435797) (L 219445 32787982356 219445 219445)))) (N (N (N (L 71301 200005 23932753970 71301) (L 12803069781130 10464704606224 12803069781130 12803069781130) (L 17062723103 30106239006 17062723103 17062723103) (L 54885 8954175500646478 54885 54885)) (N (L 20573393543 213369 43571238 20573393543) (L 31048683143 7191375148781584 31048683143 31048683143) (L 14114132489 17477328732200 14114132489 14114132489) (L 25166254492750 55406648 25166254492750 25166254492750)) (N (L 27821153931 30115938332 28889168 27821153931) (L 25146780339 7471889128649752 25146780339 25146780339) (L 13040392777 54041664 13040392777 13040392777) (L 66976507 12662664622088 66976507 66976507)) (N (L 14592728181380 24201953332 14592728181380 14592728181380) (L 25683650215 13768073439260 25683650215 25683650215) (L 56994457 17479207780406 56994457 56994457) (L 206101 18817785868 206101 206101))) (N (N (L 5509637 211285 25543364670 5509637) (L 25677872783 21244165136 25677872783 25677872783) (L 42966744120 7471889933956126 42966744120 42966744120) (L 124579 55384076 124579 124579)) (N (L 7048439728771718 213375 22844317738 7048439728771718) (L 14107824649 13764315330584 14107824649 14107824649) (L 28088907 25009615916 28088907 28088907) (L 30729781 29980416062 30729781 30729781)) (N (L 10876099081 13424769657896 10876099081 10876099081) (L 15718443571 8881050729097240 15718443571 15718443571) (L 6128983214411523092 33876932686 6128983214411523092 6128983214411523092) (L 26130208839772 8598474091169800 26130208839772 26130208839772)) (N (L 41758355 17480967322678 41758355 41758355) (L 14970421 14043757704220 14970421 14970421) (L 113355 15418152484922 113355 113355) (L 213279 22048950286 213279 213279))) (N (N (L 43330181 217441 11429473700900 43330181) (L 30107054224 25002275856 30107054224 30107054224) (L 5840189336398889988 23129511976 5840189336398889988 5840189336398889988) (L 29151847 55388180 29151847 29151847)) (N (L 72205 17343518406672 13081423936568 72205) (L 31590275755 23125317656 31590275755 31590275755) (L 14651005509 7895478670761004 14651005509 14651005509) (L 17350255036628 9776446577672 17350255036628 17350255036628)) (N (L 11014615144584 13770112929836 11014615144584 11014615144584) (L 32930883221 17475986537500 32930883221 32930883221) (L 60999 7049680418534452 60999 60999) (L 129761 42014732 129761 129761)) (N (L 20574972553 30107549760 20574972553 20574972553) (L 24878344873 17481623703580 24878344873 24878344873) (L 32817757 14045636759616 32817757 32817757) (L 197931 22050523156 197931 197931))) (N (N (L 52240007 207213 32792176676 52240007) (L 24338846373 12526288923664 24338846373 24338846373) (L 20746823 8949222598010920 20746823 20746823) (L 29152811 15349182394404 29152811 29152811)) (N (L 27560059533 22591328284 51421252 27560059533) (L 23264315532 6556683130660888 23264315532 23264315532) (L 106063 26891292726 106063 106063) (L 17487962426550 8596275067897864 17487962426550 17487962426550)) (N (L 11416119813 54101582 11416119813 11416119813) (L 8470160919 15416273426460 8470160919 8470160919) (L 102039 7895892061366324 102039 102039) (L 208137 12250878338060 208137 208137)) (N (L 7612489329617032 15421642156099 7612489329617032 7612489329617032) (L 25684694683 22590017566 25684694683 25684694683) (L 48719 17345794844736 48719 48719) (L 214327 13078754262052 214327 214327)))) (N (N (N (L 71303 211273 24738058296 71303) (L 19528687039500 10877012555792 19528687039500 19528687039500) (L 17062194719 6556683935967262 17062194719 17062194719) (L 120549 8954177916565600 120549 120549)) (N (L 27022135943 219513 22307446822 27022135943) (L 15828072088710 8950868644239376 15828072088710 15828072088710) (L 5912387943877872648 8950596987555880 5912387943877872648 5912387943877872648) (L 30729779 29978844216 30729779 30729779)) (N (L 27824823947 51199006 32779590764 27824823947) (L 32664021683 13764315349016 32664021683 32664021683) (L 11827525788405776 66649152 11827525788405776 11827525788405776) (L 66975475 25537051656 66975475 66975475)) (N (L 6565383 15417347180084 6565383 6565383) (L 25683644055 17341499861020 25683644055 25683644055) (L 15422343712920 7895342573983798 15422343712920 15422343712920) (L 213273 18819371020 213273 213273))) (N (N (L 9705989 218453 16793901000772 9705989) (L 7824008820896918 22586347536 7824008820896918 7824008820896918) (L 99907 13765120655390 99907 99907) (L 30724709 15350786721804 30724709 30724709)) (N (L 11278859 221567 12668295475250 11278859) (L 22726658697 17337741752344 22726658697 22726658697) (L 54368971 28499290156 54368971 54368971) (L 30722645 55367760 30722645 30722645)) (N (L 18702439554056 26216529960 18702439554056 18702439554056) (L 7664323093 8954168252889112 7664323093 7664323093) (L 32941386389 34146942036 32941386389 32941386389) (L 130687 18282500104 130687 130687)) (N (L 48049799 15418170064954 48049799 48049799) (L 14970409 17479744648220 14970409 14970409) (L 128735 7895068232945722 128735 128735) (L 198949 24733315086 198949 198949))) (N (N (L 69127 197987 12254099563556 69127) (L 26147 28491950096 26147 26147) (L 27567426181 44073000 27567426181 27567426181) (L 60657319 108192 60657319 60657319)) (N (L 3896777221 51195928 24724414520 3896777221) (L 16103487915146 24199063576 16103487915146 16103487915146) (L 5984586550283113540 8952246791880748 5984586550283113540 5984586550283113540) (L 8883330578753716 12665894236168 8883330578753716 8883330578753716)) (N (L 40708755 47793718 40708755 40708755) (L 32930876053 12804386476060 32930876053 32930876053) (L 111315 13768073445428 111315 111315) (L 201987 6485213263710220 201987 201987)) (N (L 21649238665 34134096960 21649238665 21649238665) (L 24878082216 17344721098780 24878082216 24878082216) (L 24422941 17344184225856 24422941 24422941) (L 208171 12251952079892 208171 208171))) (N (N (L 70153 203119 22040072228 70153) (L 30783396517 8949356815739920 30783396517 30783396517) (L 52792967 7893828866436136 52792967 52792967) (L 16805844525 29973598244 16805844525 16805844525)) (N (L 7189451020506244 24470383644 55376 7189451020506244) (L 86673 7471476811786264 86673 86673) (L 27836386959 30112530486 27836386959 27836386959) (L 25854391398456 6696456399899656 25854391398456 25854391398456)) (N (L 4974933053048890372 55674452 4974933053048890372 4974933053048890372) (L 5588619561984091158 48788508 5588619561984091158 5588619561984091158) (L 25473621 8952247865622580 25473621 25473621) (L 203023 12663195201548 203023 203023)) (N (L 8141339 17483252431956 8141339 8141339) (L 13081846043802 8878027877404702 13081846043802 13081846043802) (L 114383 17488603052096 114383 114383) (L 212283 12666705834022 212283 212283)))) (N (N (N (L 75403 212301 49889342 75403) (L 10069194215795726 12526286288912 10069194215795726 10069194215795726) (L 34275683999 8878852511131678 34275683999 34275683999) (L 120551 55382024 120551 120551)) (N (L 22722978441 211325 24740655146 22722978441) (L 5513169417 8954167179147280 5513169417 5513169417) (L 29043821764 8950871865464872 29043821764 29043821764) (L 64349875 108112 64349875 64349875)) (N (L 14175577117830 17475986556446 14175577117830 14175577117830) (L 6556824359486610 15413589082136 6556824359486610 6556824359486610) (L 109267 33875359816 109267 109267) (L 65918651 35706888 65918651 65918651)) (N (L 8138247 26220199990 8138247 8138247) (L 8668436978558102 13768341875740 8668436978558102 8668436978558102) (L 63059 8951423500331062 63059 63059) (L 220441 11291506264078 220441 220441))) (N (N (L 18106885 214359 41998440 18106885) (L 21650813585 7189176125509648 21650813585 21650813585) (L 102083 17338547077150 102083 102083) (L 28625477 29967308812 28625477 28625477)) (N (L 44898955 37766672 32795846706 44898955) (L 44386953 6555171302161432 44386953 44386953) (L 54367883 7893829403307052 54367883 54367883) (L 6705727163172169780 18826139656 6705727163172169780 6705727163172169780)) (N (L 38084237 14591099686947 38084237 38084237) (L 10844765592773668 12528165338140 10844765592773668 10844765592773668) (L 8600134121530516 12531120761908 8600134121530516 8600134121530516) (L 13449173378055230 11014211902476 13449173378055230 13449173378055230)) (N (L 7656974857 17480968371258 7656974857 7656974857) (L 17068597 28476211228 17068597 17068597) (L 108187 8880505536682042 108187 108187) (L 207141 37279758 207141 207141))) (N (N (L 10231303 199017 12666422718500 10231303) (L 91811 6415944567515152 91811 91811) (L 28642216581 30108860456 28642216581 28642216581) (L 27576905 29980442686 27576905 27576905)) (N (L 10346576397 20418691096 16792278847544 10346576397) (L 6051088909 26883428376 6051088909 6051088909) (L 27567950477 26890768436 27567950477 27567950477) (L 65143 21510543368 65143 65143)) (N (L 3898878483 48793146 3898878483 3898878483) (L 8597655513548948 14178781253660 8597655513548948 8597655513548948) (L 111255 15417347178548 111255 111255) (L 206083 8596275604768780 206083 206083)) (N (L 29165431433 17344202864712 29165431433 29165431433) (L 95803 17344989535260 95803 95803) (L 59095765 15420568410176 59095765 59095765) (L 205107 8597651068055572 205107 205107))) (N (N (L 5509489161 212339 23934297126 5509489161) (L 8034428933981316 8949631693648912 8034428933981316 8034428933981316) (L 8106588688450694 7894103744345128 8106588688450694 8106588688450694) (L 12815647313020972 58543142 12815647313020972 12815647313020972)) (N (L 73231 42762268 56424 73231) (L 7395894803 12527362665496 7395894803 7395894803) (L 29850700942 26892341306 29850700942 29850700942) (L 128635 22852686856 128635 128635)) (N (L 24333593221 58820192 24333593221 24333593221) (L 24878343847 54041628 24878343847 24878343847) (L 25473609 7894105623393334 25473609 25473609) (L 213265 8597649994313740 213265 213265)) (N (L 8140307 17484863044704 8140307 8140307) (L 17205014647962 8948671500015646 17205014647962 17205014647962) (L 12391577405141072 8881057171548232 12391577405141072 12391577405141072) (L 211265 22322126886 211265 211265))))) (N (N (N (N (L 9739 220481 22859012138 9739) (L 49102491 6343651677450256 49102491 49102491) (L 17062723131 26885001246 17062723131 17062723131) (L 59095713 8881882342146124 59095713 59095713)) (N (L 4758337233296296964 207221 12666691153958 4758337233296296964) (L 5299825683971458054 15412515340304 5299825683971458054 5299825683971458054) (L 14114132549 14591099699240 14114132549 14114132549) (L 17074802255 15349989276714 17074802255 17074802255)) (N (L 9501844199707654 28496930844 25528672318 9501844199707654) (L 5516420680164066322 8949357889481752 5516420680164066322 5516420680164066322) (L 13040393801 34140126266 13040393801 13040393801) (L 33355379 24731742216 33355379 33355379)) (N (L 14588969297028 66668158 14588969297028 14588969297028) (L 33201943223 12531118139420 33201943223 33201943223) (L 45593 14592978747446 45593 45593) (L 198933 36756492 198933 198933))) (N (N (L 6836920372497540 216399 82030 6836920372497540) (L 25677872795 14175560022032 25677872795 25677872795) (L 34141465758 7893827524258846 34141465758 34141465758) (L 120515 28361955340 120515 120515)) (N (L 7047339141565572 221565 44619818 7047339141565572) (L 7661177353 12389920552984 7661177353 7661177353) (L 29043820680 8952246255009832 29043820680 29043820680) (L 125557 114284 125557 125557)) (N (L 2285640201 12392097146920 2285640201 2285640201) (L 92725 8880226095370264 92725 92725) (L 15725791765 34144844876 15725791765 15725791765) (L 26130210416748 13074981485576 26130210416748 26130210416748)) (N (L 41759383 15419383005238 41759383 41759383) (L 8739122741 17479207775260 8739122741 8739122741) (L 6237280849675981850 14043757707322 6237280849675981850 6237280849675981850) (L 218397 21512114190 218397 218397))) (N (N (L 39131781 211297 6696460157996068 39131781) (L 30107057304 8948669620967440 30107057304 30107057304) (L 13578312261 8951420279105566 13578312261 13578312261) (L 60132005 15349981936654 60132005 60132005)) (N (L 44906123 21915271184 48289848 44906123) (L 5372024290913567754 6415121007530008 5372024290913567754 5372024290913567754) (L 14649955909 7262022529488940 14649955909 14649955909) (L 34021427893 5780013451320328 34021427893 34021427893)) (N (L 38083209 45172268 38083209 38083209) (L 32931932851 14589757504540 32931932851 32931932851) (L 45591 8878992902876212 45591 45591) (L 130813 11291505739788 130813 130813)) (N (L 9857679021583368 27691621440 9857679021583368 9857679021583368) (L 17068569 14595394670620 17068569 17068569) (L 113245 8881879926227002 113245 113245) (L 207143 42018836 207143 207143))) (N (N (L 52236935 199021 43044900 52236935) (L 5263725831013024772 8878850632083472 5263725831013024772 5263725831013024772) (L 8036632260609156 7190003980462120 8036632260609156 8036632260609156) (L 29153899 32804520052 29153899 29153899)) (N (L 27552717451 17343520503832 49862718 27552717451) (L 45438605 33862776856 45438605 45438605) (L 29581743244 34138553396 29581743244 29581743244) (L 66973415 6696318960945160 66973415 66973415)) (N (L 11416121877 99904 11416121877 11416121877) (L 8470687271 45111324 8470687271 8470687271) (L 126687 7895067427639348 126687 126687) (L 198921 6485625580573708 198921 198921)) (N (L 6484940155332744 17344739735628 6484940155332744 6484940155332744) (L 25684698795 17347405463580 25684698795 25684698795) (L 66435789 17344989535296 66435789 66435789) (L 220469 11429486808100 220469 220469)))) (N (N (N (L 75397 204101 48316472 75397) (L 19520230533132 7891764060893200 19520230533132 19520230533132) (L 8471211551 33864349726 8471211551 8471211551) (L 54887 8881883415887956 54887 54887)) (N (L 27015844487 214393 43572262 27015844487) (L 31052353159 8880225021628432 31052353159 31052353159) (L 5912387943877872708 7191378370007080 5912387943877872708 5912387943877872708) (L 25168269071438 58552376 25168269071438 25168269071438)) (N (L 21378702983 33874049052 32779589712 21378702983) (L 24609384083 7894101596861464 24609384083 24609384083) (L 10891858449 55617600 10891858449 10891858449) (L 66451187 12662665670664 66451187 66451187)) (N (L 77335 26219675700 77335 77335) (L 25683650199 14042952394780 25683650199 25683650199) (L 59093705 7191380249055286 59093705 59093705) (L 208149 18819358732 208149 208149))) (N (N (L 9703941 212309 25543366718 9703941) (L 25677346455 6344063994313744 25677346455 25677346455) (L 83919422 7894102402167838 83919422 83919422) (L 8530729332999330 58529804 8530729332999330 8530729332999330)) (N (L 7048439728771716 215423 16790399787050 7048439728771716) (L 10421728490833928 14039194286104 10421728490833928 10421728490833928) (L 20223499 45121580 20223499 20223499) (L 32828005 29980417086 32828005 32828005)) (N (L 18693983049736 22565376035 18693983049736 18693983049736) (L 7126927893 8951419473799192 7126927893 7126927893) (L 32940337861 34145369166 32940337861 32940337861) (L 66451189 18280914952 66451189 66451189)) (N (L 48049811 25007259706 48049811 48049811) (L 8739122729 14593515615260 8739122729 8739122729) (L 128733 17342305173562 128733 128733) (L 215327 22317386766 215327 215327))) (N (N (L 51718789 218465 6485628801799204 51718789) (L 18979 37781520 18979 18979) (L 5840189336935760900 24203257896 5840189336935760900 5840189336935760900) (L 27577895 29973626916 27577895 27577895)) (N (L 3896777227 17480957361168 13493734508600 3896777227) (L 31590274699 6345027140737048 31590274699 31590274699) (L 10891856397 8951009841290284 10891856397 10891856397) (L 17350255036596 19899885576 17350255036596 17350255036596)) (N (L 75283 14594746656812 75283 75283) (L 24877812373 44060700 24877812373 24877812373) (L 36375 7894105354957876 36375 36375) (L 66713824 21511577612 66713824 66713824)) (N (L 21649239689 30115938368 21649239689 21649239689) (L 24878344857 14183613110300 24878344857 24878344857) (L 25475613 14183076237376 25475613 25475613) (L 199979 11289879398420 199979 199979))) (N (N (L 43855495 209261 13078739581988 43855495) (L 24337795717 7190138198191120 24337795717 24337795717) (L 20745735 6556822717099048 20745735 20745735) (L 65918635 55396388 65918635 65918635)) (N (L 27560057477 83484 51433540 27560057477) (L 45437585 12389923711000 45437585 45437585) (L 14919441935 27428165686 14919441935 14919441935) (L 30724665 6274243931687944 30724665 30724665)) (N (L 11422415381 55617571 11422415381 11422415381) (L 15988452915 17477865592860 15988452915 15988452915) (L 126615 8881054487193652 126615 126615) (L 199949 12250884629516 199949 199949)) (N (L 7612490269928584 15421668114516 7612490269928584 7612490269928584) (L 33738815147 6344753068134430 33738815147 33738815147) (L 65119 17483234322496 65119 65119) (L 219447 22053691428 219447 219447)))) (N (N (N (L 75399 214345 24738060344 75399) (L 9998687764228108 11564209944592 9998687764228108 9998687764228108) (L 25684700831 12390729017374 25684700831 25684700831) (L 124645 29972566024 124645 124645)) (N (L 20573393541 221561 16789862916134 20573393541) (L 15829951136902 8881049655355408 15829951136902 15829951136902) (L 5912387943877871624 7473128226723880 5912387943877871624 5912387943877871624) (L 6669628066400871474 58555454 6669628066400871474 6669628066400871474)) (N (L 27824823943 15419376713758 27824823943 27824823943) (L 32662447763 14039194304536 32662447763 32662447763) (L 11828556983210000 27701320776 11828556983210000 11828556983210000) (L 66975467 26342361096 66975467 66975467)) (N (L 14430743 15419382480948 14430743 14430743) (L 33201942183 17478939338780 33201942183 33201942183) (L 47691 8950873744513078 47691 47691) (L 214297 16786373267468 214297 214297))) (N (N (L 18094597 221525 41996368 18094597) (L 7824008820896910 6415119933788176 7824008820896910 7824008820896910) (L 35395 14039999610910 35395 35395) (L 27576901 29967294476 27576901 27576901)) (N (L 11279883 34142485539 25548061746 11279883) (L 48583335 17475181230104 48583335 48583335) (L 61709003 30109909036 61709003 61709003) (L 30722613 58513512 30722613 30722613)) (N (L 18702439553032 14041341775907 18702439553032 18702439553032) (L 15718443557 11566088993820 15718443557 15718443557) (L 32939281045 33881651296 32939281045 32939281045) (L 13449173917031518 16785836396552 13449173917031518 13449173917031518)) (N (L 78361 15419384053818 78361 78361) (L 14970393 26862452764 14970393 14970393) (L 114331 8880230658773050 114331 114331) (L 199973 12663463637006 199973 199973))) (N (N (L 3936775 204131 24739082276 3936775) (L 84643 30102568976 84643 84643) (L 30791799493 26887622696 30791799493 30791799493) (L 33078217894 82015 33078217894 33078217894)) (N (L 6047408653 13424765463576 24724938808 6047408653) (L 8245948021818506 24467500056 8245948021818506 8245948021818506) (L 5984022775292528652 24474840116 5984022775292528652 5984022775292528652) (L 17350251358388 42012680 17350251358388 17350251358388)) (N (L 47000211 51211318 47000211 47000211) (L 12668723873940 22565376028 12668723873940 12668723873940) (L 114393 14042952400948 114393 114393) (L 203659 22048425996 203659 203659)) (N (L 24872563349 34142485568 24872563349 24872563349) (L 24878082200 17482160576540 24878082200 24878082200) (L 32815693 17481623703616 32815693 32815693) (L 197939 24734887956 197939 197939))) (N (N (L 3359904263 205711 22040596516 3359904263) (L 6345029317903492 12801166832656 6345029317903492 6345029317903492) (L 60661447 8878991292263464 60661447 60661447) (L 16805841453 29973600292 16805841453 16805841453)) (N (L 14041896524426 26220194844 56400 14041896524426) (L 45174928 7893689279997976 45174928 45174928) (L 29850703046 33870641206 29850703046 29850703046) (L 13237448400220216 11425714031624 13237448400220216 13237448400220216)) (N (L 24333593235 58769443 24333593235 24333593235) (L 5588619149531696150 32796 5588619149531696150 5588619149531696150) (L 23374409 8954172010985524 23374409 23374409) (L 206095 12663201493004 206095 206095)) (N (L 7616019 17347405463587 7616019 7616019) (L 17205419664554 8948396622106654 17205419664554 17205419664554) (L 130783 7473132521691208 130783 130783) (L 215355 43597862 215355 215355)))) (N (N (N (L 83595 215373 51462212 83595) (L 10069198377858070 12801165244432 10069198377858070 10069198377858070) (L 25684438174 8949221255833630 25684438174 25684438174) (L 124647 58527752 124647 124647)) (N (L 27017945737 212349 12667229073450 27017945737) (L 14103629349 10878086297624 14103629349 14103629349) (L 14870436743304 7895478133890088 14870436743304 14870436743304) (L 65924851 114256 65924851 65924851)) (N (L 14177456430730 17480961031198 14177456430730 14177456430730) (L 8527424343074466 17337741770776 8527424343074466 8527424343074466) (L 108227 34143796296 108227 108227) (L 8954181570909370 35707912 8954181570909370 8954181570909370)) (N (L 14433815 14044993460278 14433815 14433815) (L 8668024526163094 14043220831260 8668024526163094 8668024526163094) (L 42523 8881879389356086 42523 42523) (L 211229 11428945218574 211229 211229))) (N (N (L 37032581 210267 32791128168 37032581) (L 30241275545 7259544870211600 30241275545 30241275545) (L 104131 17475986554910 104131 104131) (L 28625445 29967309836 28625445 28625445)) (N (L 53287563 51191824 25549634616 53287563) (L 24874666633 7892177451498520 24874666633 24874666633) (L 61707915 7894104281216044 61707915 61707915) (L 34021435093 9639001331720 34021435093 34021435093)) (N (L 21647138441 14591099700776 21647138441 21647138441) (L 10844765592773652 12803044293660 10844765592773652 10844765592773652) (L 8599858840176788 7049405540625460 8599858840176788 8599858840176788) (L 66975479 19095624716 66975479 66975479)) (N (L 9855475836790792 26886312000 9855475836790792 9855475836790792) (L 14969385 30089969692 14969385 14969385) (L 128715 7895480549809210 128715 128715) (L 208165 37280782 208165 208165))) (N (N (L 18619911 201065 12666423767076 18619911) (L 84517 12388849969168 84517 84517) (L 30789700229 33866971176 30789700229 30789700229) (L 27576873 41985616 27576873 27576873)) (N (L 4830534739116168196 26212335640 24724953144 4830534739116168196) (L 14641550885 27420301336 14641550885 14641550885) (L 29715958413 27427641396 29715958413 29715958413) (L 60983 16789062871048 60983 60983)) (N (L 7121152531 51213370 7121152531 7121152531) (L 16791892478100 14591099686940 16791892478100 16791892478100) (L 108231 17341499867188 108231 108231) (L 207763 6485350702664716 207763 207763)) (N (L 24872563337 17481641819208 24872563337 24872563337) (L 8471209515 17482429013020 8471209515 8471209515) (L 59095757 17344721098816 59095757 59095757) (L 207155 26345506836 207155 207155))) (N (N (L 9804456457 214387 12254374290470 9804456457) (L 8034429470852228 13763241607184 8034429470852228 8034429470852228) (L 102985 8949634914874408 102985 102985) (L 12814616116631596 29974122534 12814616116631596 12814616116631596)) (N (L 4165213707 17596444 56428 4165213707) (L 15450532403 7049401782529048 15450532403 15450532403) (L 15283559959694 27429214266 15283559959694 15283559959694) (L 33356411 8596687384761352 33356411 33356411)) (N (L 28628560517 66123811 28628560517 28628560517) (L 24878343831 55617564 24878343831 24878343831) (L 49753 8949636793922614 49753 49753) (L 215313 25538100236 215313 215313)) (N (L 8140299 17488621141116 8140299 8140299) (L 8809174868251802 24200636446 8809174868251802 8809174868251802) (L 12391577405141072 8951425916250184 12391577405141072 12391577405141072) (L 213313 22322139174 213313 213313))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0x19b9fd595bcbbe3054fdb4488fd995acb9e2c0a4be0e1a567425a5634488f2d957d15691962878a1a4c590de43610f655b2a98f264559071955cffa40291564288f56427843e2cd8c01954c81692da4cd90be42e4545107444910593fe4fe3d5654f38b8e2a317654b2908e2a35264e32f58a1a2ff4f633d8a4e221765472fb8e3220d8e8927cc22627c654328e8bc629e653f28e8a7994ec8a229c6537066842994cca3a29c652f428909d94ac3f61096527109a5233d08f29947e2960e1651b0c9a499057c36223a8ae1056c15a005815d945ca8e30065130b3a46328ca461943c61a1fa650b3828e5185bc5f685b650718687f1940c7561ba64f72f7a4f593fd15642364672f7a46593ec36611a64f7300908e455a4673d59152919646b2eda46993cd0a23d3842593bc40a085846591ccaf628ca47193ac85a939d09e938d0a2402647791d905d937d08e936d15645464d71868739934c24e10864cf2f78dc22058e71932c2de92264c72f78dc220a8e71930c82e0d9a26591ac81a91a64bf2c08c0192ece7292dd15292cd15692bcffa21664ab370a47d929c8e225264a38b08e51927d14244f649b2f8880a100843d925d1464188a59924d092891648f394a2c289150634489061922cbaa921ca322ba8a5a920e2e2891647f2f78dfe9098e7291ed13e91dd1424566473296838691bd05e4508f2991acbde37fa42644f91423d6915a919c43e2a88e71918ca5a41891223d18425917ce52300a2c38b0913d916c3560f564572d28e51914cd4e394644f4288f61912c80210f64478b184253d0d1423d0644337aa43f42790a244a643b204a26a90dc85a90ccf5690bd1563fe642b0d58dd21ce642737f8e51908d1563cf641f0d3a26525fc97e2e2633f2f9a33d133c07a133641b2f188a229d62a71e38b0e0e34f8325ea2a53b3c10a3e091323b3641732a8ca62b863e712c87aa1c58ae232aa3e5314cc5230e80ca14a641344aa40f4288f35902cfae3da64073218a6e36b640309e81e107dc18e2e241ef07b801a07d63f312ea3f18ffcc8636763fb336a3ed1d4c75267563f706289ea08c80d22b863f30ab869a8d563ef05b85898facbba29e63e703885298f8c18616a63df02783158f6cb8a88e89ba07c63d700582318f4c4ba1a38d3a190502342290218f3e37e3da63cb23989498f1c2ae8f0c08e0c263bf26e8b89340ccd634063bb17385ad8edc8ea01363b321b8a4e22663af12e8c3a312852e00b86498eac4ba00a803a14b8c3e19263a73338cf98e8cb162b8639f0278a6e0c562ef027a2ed430d112430639b10584120134edf44d8edd8cecfa23aba3393a8cea2004639710487f13a9cea600463933378b898e3cb1629e4faf44c8fad3b2ceca3ce510f2df89cd3afcebe4434fb73ed91123e8638b3338c9a33e8c22433913242a63873309aa9234c87623463830388ae1442d0ee44250df03585293b1cec6437637f44c8f818d1c16a269a3461634f8b12b80a232384f93abceae3e250b73088ec642d637b317804e1478c5e0138dd60da87418ddc8f6013637334e8d9d3e1cf863e7d1363e749d715884ae8db84f63098c2a275636f005801a14a8c3a16a4fbb0a886053adceb63ee636b21d80a232388c98d9c8760288c8e2334f1b0b98ebf3af8f193e6d1323e64fb33e191363ec49d714a802a16a49cb2758b5a272636325c89cd8d7cb26252635b4368ee74228ee58d5cd3a191635312b80a232384f58d3d0d63dcd1123dc634b338819216b634733fa3433e69132433633f2ee8b12305633b12980ba14263373bd82434558f5508fc23e00a82418ccc68e1bd87ad563c78a1d9878e563632f1da879257e5ac76fc8d666b1632b02c8c9e14263270648b898c8cdba37ca31f218a31b44791224006317449a31343d90318c3cbe62c78c158c2c0360058c8623363072f98a3a2c48ae18accbe68ac62ab2faa2a98c0c17a17381e1718dc627198ae18bfccde16a4d3f2b88b8a34f8c5e38b8dd98bec7fa8bdce3a38d8c5d8bce27211d894f102804d250c94e2ac89418bbc87629b8c8623462eb2c983d98b9cb260f762e3424a2df450905d8b6c40a06562d72ea8a568b4c4228b3d0624488f458b2cb9e1088bfe8b1cf428b0d14242462bf25589ad39fcbee2b88e7e2e262bb1e983020f662b72fa88e28acc96a27c62af2f9a2ab23889f98a9c8e22f989f18a8ce26399629f25a89c18a6ce3235186458a5cf564558f258a4cdd2212628f2f8840238584428a2ce728a1cf6242891658a0cdd6317627f0fd87c10f8cce22e243cf0f88aba0f35053244889628b87ef406913641447eb1fb8b861fa627b3358cf989dcc9a3368d1989cc35a101847589bc77a216626b2f883ea89562671038469898c5f61ba625f0518945896cb0e1db8de9895c81289062530f483d6893c13a1ea624b1e983d9891cbd62ba8b9230062430cf843d88fcb9628889ad2fecb022fe623b05d817e2e262370ab864188cc49e133622f02381e5) (packedGroup 6 0x2fe67df25a89cd9f6e4ee01367d79778de99f4c07e052669b28e8d8a9a667170b4a71529cccc229c67cf2fa88e22b867af19c867682b65770f583de0bca5f193bcbf293b656f20b83661ce4f3735d8f3592fcbe695b64972eda529427cd769f3505f0faa285411d14a42890453cdca322ed8f3540cd06a4524f3739482de9254f2f2f5a4be4279096428912244a8f2e9d94f332f5a5750e2c106330838929cca3a0418b0e1e4a7ae2a88a9a0e38f323cd90f6428903244a892637d88823538a710e2cb0e0b3a6069f4905e2a891423ca83899f4cb0e358a60697d8ded085c216087804d981cb0e2eda6059d9cb0e1e48106330a7659f3cbb69bd67cb0d3a5a1300cbd630067c704f83d29f0cada25267bf1da8dbe37a67bb382a45d9edc73639467b3949837d9ebca3a2c38792330a7aa37c8a9e449912a43d90a240c8f36249837e22082b629d67ab2c387920418cc20e3a41237c67a711f83d59e8c47e930679f2f9847e907679b36e8dfe2ed8d6644f8e519e5d11a37867931e78302985678f2f8832610f678b2ea82ce94a67870ad837d9e0c2b694f677f0ad83d59deccc237c67773888e1e31767732d88b86399502f448902d295ca320b3a52a8b38a559dbe5660df676b3cb9122400885940de70a2144f3b3ce892240490353d4d0123d467679c3838d9d8c34e11e813e0f4675f1e2a6872f5a685665ca0266566032f78e16980675b37c9116454d1562f7915239c675790f8df19d4e5620df674f3858bde2088dc239c674b2e78e160fd882693de4f62a38a8a8a2674738588229696743101894d9bfc1029bf673f2bf8e16209a4f527ccbf223889f19cec76a9cdcdbe37c67333308102221892d967cb1a967672f41290299cac1d6013672728c8a559c8c1b210a671f9ae88659c6c2ca2eaa71735ca4719c4cbaa0b3a4719c3caa237c670b3d08ffd9c1cffa21767031e288619bfe6ae09a902e4488efd9bec8da24a66332eca631918cbaa91866f70b7a4619bcc09a0c366ef0b7842592cc6661094f572068dba1e28be20c9a4b23d54ebb004908a3ae669f20ca69d9bacb9e0fa8f672f88f65967cd9296766e70c9838529eca3a2f28a79912cbe291266e310589722e266df206a67d912cdb22a8a44a1ce66db03e838d9b5c2b610962432f8882a89066d328c82b629666cf200a6c19b2c3ce0f483561ea66c723889ed9a2cada0f45df33a6a68941ad0a241a4f0b4048f09567c7861dc959d775de6a775853e77c504b45590499b0ce26941439301f81e10dfc3922a3837d9afcb4a2cc84259aec386426e5624004ef72858b9e2f589569ac8ef63c0915643d904a42689e62a18bfd9adca322bc82de35c8baa296653b28ea5399acc1b22828265906ca3a90666af3308b0604088da28489299aad00e21966a720588599a8cbd696da4e689b668b3a3a6899a7c61a90a667f2f5a67d9a6c8ae29c48bf22f80a58e3ca3a2f28d928e36697374a54596fcaf696f659f28e8bca96766930d38bf211e84660f783d608582ee97c668b65d995e6268bde9a2668f0a184999a2d96e1e2a68796da68342790a2402886599fe4ea96d667b2f38e6599dc2ce10964372f8a43590ac79e90a667328ea59d99bc24e10a513f37a87371cd913d90cc80a0c9885a90ca49999ae26e987a6679278ffd961cbb60b2a586998e5220e1665f209a28b2f7a289996c7820b28d6698acb0e98a66572c38bb628c82ce3588a5a994e5f637a64bb2f7a4b9981ca320b3a605993e64a1ad8d863658c5d992c3060bd804d991cbf20d9840e11d6643359a45d98fc3f6961663b2b68ad61ce66372f28e6598cc1b2108662f25a8b89910cafe8918d7291065af2f58b9a37fa5ad3d5cf56454843e2d28e7198ac3869048de9989c2de2ea8d72918473745091191ccc7322b78735988cf4e4289149987ce0a986cd66394658f9638de18a2e28a10f66170d5a6132c683d5983cb5e2d887f1982ca32981cd6229664c32fca4c1944cbb62c38d62944660336e880e92e642f90b885d97fcb1a95064fb2d88b5293e64d720ca4d597ec13e8b965f78b7911997cc12e046804d97bcd7237a65eb36ea47d917cbd62bf8b9a9174fd71ba87c23f58feb4508fe9979ca322218a513f4d1563f465e34468de9977e4da44565db236907345590722a965d73718dce31764c72d2a4c529ecb1a29e65d33538de9403d012403504f43d904d973c2ce358a471972c0fe0e365c70ad8d4e1ad65c306c80fe75d65bf0b383858a1cbe220aa28596ecd6637a626336f875a89865b72bf8b9e30065b32f58dbe385882296bce729378c0196ac80621665a717da27d968cbf220da265967c30229e659b18686b5965ca422e2659388e804d963ca9a24a658b37fa4c5961c2ca109646703f8381908c426908a465960e422454628737fa286890657f2be8a262ff657b455915293365772e7a4bd945cffa40291564288f56427a51610f63eb28ea3e93d9e4be0c990a610f90123d96573807a052)) (q (packedGroup 6 0xa178a5980bcdde80b696f330a739a46e91a3994cd33349075963c102330a58da5acde2243a9672459e31a58c13a0f3695f18d8d49a56cab22b683d9a55cdc2a1069530c7843981bcc8e2345ffb81b9ffa14f9fdda53ca9e279694b20784029fe69472208d4e94c69433ca81b2a3b693f0cb876e96f693b20e8469a4dc78237a69332df8e65a4be652296692b23da305a49c17207a69238b78a5991be46e296691f40b8921a28cb0a3538a82220892ea288921a46cb7e2746917022814da44cdd220e8e89a43d0423d26823100a821a42c0c20536907053a90300b8309a3fe7762e266d3353a6d1a3ec7820e1a8f72a88de9a3cc08a01f89c9a3bcbb23d0903a1088b4626b68eb02381e1a39c96e31768e39ad8d7299468df372862235268db2d28e71931e23a07a6243090a4da931a241a35cd4e94f68d3317a8cf25d89eda32d15a927a73da30cb0ea3068c7103861a99187f21fa8e3a8f868c31e0a79942bccce3198cc633f90ae42f4e6f37f8dba39b68bf2418de1a2ec7e62e24ec328c894a25088d62208ec28b78a51a2dc40e11d68b300e8309a2bc88224e68ab01f89c5a29cc3e36668370d7a835a28ca9e377838da27ce16a26cdba39c6783353a7819cdc76e9cd689723889fda24c886a1c688f25c89c5a22c32e1db838da21cdba96b688323689e5a1fc08a231687b25b8b898eec36a8ee687737f8e49a1ccb92358a246a1be2e2294686b2e78c020fa908e0908439a19e4de30068639c9a85f8b79092300685b3f4a261a15cb9235ca811a14e7268b7a84f4248bfda12c35a013684736ea84337f8e71a0fc4661038841a0ee6be394683718782b1a0ccc86232682f066a82b07e8299a09e5f62944daf25a89ed368cdae30b8da1978caf63588ba6296a4728b78aa29786823385881e8a2681f25589e5a06cb46279681731ca231a04cbfe8b88a59a03c35a0ac680b2008475a01e36a1b0657f2ec82ce96f888695f68033ae90799f1c90a41c670f95890aa2c3a70e96f673f2eda50991be46e0e067333a88f0d9bfcd6289666f70288c8e13f66a7090908e30249e325589e196dc61a1cc657f91ba72595dc972013656b2388939955c2b69506517020808a29d648f0daa4870338ae18fbcd4e0ad8a7d8eec35e01363a72c6a5758d1cc7a8d1505321b90518dbca129bf632f2eaa6f58cacb9a92362f32f5a5698b5cbd695562cb2f5a5158aecbf28bc628f28ca2d5455cbd68b251432c9a7c544dc4029cf51332bba731448cb92921511f1d9a6a5444cafe96c50ff209a28d43ecbd695f44cf32084cd43dcbb690950f32f5a5b5057cbf205750ef319a3a5438c4b68ee50d3128a3ed432c78a8cb4fbb12a8fb942cc54a8ca50a312da36d404cb1a8ae44432f88441302cbd6302461712a8615183c4aa183460b12a8609184c4aa184460712a8605142c4a214245071288505162c4a6162458f129858d164c4a6164489721b8895226c86e226489f21b889d132c49e13244d712784d5279cbda2794a5b28c8a59294ca322944c072f58c0539ccbde39c443b2f88439111cbe21114e772f78e7539bcbde39b49e32f689e1134c49e13444c712784c53f3d0123f34b4f4288b4d3c1d0a23c14f4f4288f4d3aad1123aa4f134448f113a9d1363a9501b44d90193dbd1363db50af44d90d1410d0f64104f0343d8f013e5d0f63e54d2f4488d2d2a9d1222a950ab448911d3f1d1223f1508345090813c8d1423c8503b45090393f0d1423f0507745590753f9d1563f94ff73fd90f1422cff643250273fd9025415d08a4154eef4228eed3b5d08a3b54fe343b8fe13c5d0ee3c5507f44c907d3a8d1323a8508744c90e134bd0fe34b508343e8d2d308d0ae308507f42a8c2141ed0b23084b4f4218b4d41dd07e2d34f234208b4d2a9d07a2a94ec341d8aa50d1cf220d140133b080113acceb20044eab3aa80119ffcdba997ce16100a65d143c4a214367fb0cf843f2f8843d2ffcbd62ff67f71f385a631285a200e864594ecb162f1a5399fcc34e11a4e7b2f78e79896cdbe89662572f8a2559a6cbca9a667632c9a761907cbf290763fb129a3f98f8c4b68f850df12c90dd8d5c4ba8d562ff12da2fd8a6c4ba8a644ff12b84fd13ec4ae13e48cf21d88cd352ca4235242b329182b113cc4ae13c44f712b84f513bc4ae13b452f12c852d168c4b61684c172f98c1514ac4b214a452712c8525148c4b21484a8328e8a8129dca3a29d4a7f28e8a7d260c87e26048c721d88c5232c87623248fb21e88f916cc4b616c45a712d85a516bc4b616b45ab12d85a927dcbea27d49ef2fa89ed27ecbea27e49ff2fa89fd3a2cbee3a2464712e8645192c4ba192464312e864118ec4ba18e463f12e863d88dc4ba88d44732fc8471119cbf211962672fca26511acbf211a446f2fc846d9fbcb1e92f664720ba645952cdc6952634b12da349275c5ca27562732fca2719fac34a0f46733287a7319f9c08a05244772fc84759f8c8e62b84bfb2c08bd60e3a566) (packedGroup 6 0xb0fc2aa060804db0ecafa302638b319a389b0dc0d6ad54a872a18a9e2ffa4fe10f4def36f8cc237b610f2c6812e0bf83d1825cb9e93a8c01150e10e82ea0961509dd1843e10e14d854e77b610f786853a843636f081a36db0ccbca2f388d18f5c02200f81e183fe3d60795e0b76d9ffe14e9fe1777de0a155853e7775e0b83f853a7826c2f0208155b0ae0ca16e9f01b09c6c20ab8649b08ec22afe9ed216f9eadafec5c2afe6c237c2a0d216ea14db07c5c287a6c1b006803a0c36c17005802e0c36c132e2ac0f112818208c6143873a1421709efdb02c3aa0526c0700c803697568132baa811b00cf0a42944f332284f1affc4c23f3cd723f36bfb171a0a1afdc09213b6bf33ca8f421076bef8b18429a13cf42a134fcf9ad82de41b8fce1a06beb048804d9d5e7563006be7a91a63daf8c32e998cb029986bdf88eab7607866272bca625af6c08e0c544332ec81ba10b441f1078b3610c6bd72bf8c01af4c2b6ade6bcf2e58bfd938cb969386bcb08b822a0136bc7025abc305c81e5aefcd4e94e6bbb0268a81aedc09a0288a75aece7562ff6ba730d8022316830a367a53dad5c52e3738e89aa7ceda4228cc5a8cc8a2ad567330cf8dbe2bf882aaa78b3fa8c8c0121cc05a9e384462cf83ea0ff83fa02b8aa60ba88729cc6a9342aa562ae9641b2c5a53a9068d4e0adaa91aebc4a212a86edaeacb0e0e16ba72c3a25a9e08385ae8cb122eeab9634ea236ae66a9336faa91ae7cb122eeab9394cab9294f6b9b3678c8629d6b9794fa5320abab930278309ae3cb5e2d887f5ae2cd9e2a06b879dda9b5ac3e41614b655b06c8a1e0985c432f6832e36f8b0e23680feac39c429566b8325e804dadfc9fa27d8ada2e08475adecb169066b77023809629d4217ad38216253eb4e11c846e0d8894dadcc17208e4bfb2898bf9adbcb023006b6b331ab674228f7dad8ce16a9c6b5f2df89c1ad6c40e11b49472ae8ada2516a1ba86a7f990fe25a90f8f31088c8f208889fdad5c1422506acf36eaacdad4e0127e3865e7f56b4f101835a11a6b4b35d9121ad1cb92a17680f101a80d004c1aa0046b43331ab3f042ab3b3b590c5998c2ca2e7a66298f6b370cba2f1accc07e0796b07353a629a38caf2a384fdfac18fdea526aff0b4aafdacbc9062946b2b3518641a12c362a126b2703f837d9d1e7463fa915a9d36b232bc8b065916b1f3689fc9ac6cb1e25265db2f6a5d9ac5cd629946b1342a8df1ac3cb0e03fa889994e6522946b070cfab05a90c2d2a904fdf9138fddac2cd669ee6b07207a261ac0cb9aaa36aff2e9a4713f2ce2e3a2467f2968fca19f4ee33dc8ee1abeccf23956af736f8dba6d16a8f359aa8dabccd663589ad9abbcc3e3696aeb026aae732284fd595cafe595651f0c9a51e9e36ae302788d12fec0fe2fe6adf2cc8c01ab6ce7a9378bfd595caf22c39655ab5cba22966ad32e48a59aa8eaa28146a73a9c8bfdab3cb92a4b6acb0cb8385ab1cd722e8a92dab0c8869c96abf40ca425aaecd669f5cdfe9f58e71aadcdea90f8bfdaaccdba36f960daabcb0e42aa56237c8aa20e16aab350a235aa9c7f28bf87e9a90cba6a906aa380486627f56a9f2cd8b328a26a9b1668c5daa5caf23588ba6a4b6a930cba6293f2d06a3f26a8f44fa61daa2c3f62ed8429a62cb9ea626a87204833e8b58859aa0cb9e43ca2c6a626a7f05187a20d5a2e5a8aea2a24e6a7b0b2a2f1a9dccd631d8cfe8d08589a8ec2caa8e647b37f88269cfa47a39c6a73454908d8b8e2e29ad6a6f1e480fa0df64933d0a4910c6cbce27043130c6801e0c46a6b28881b24556a670b3a2f1a98cd6237a6a430cb8d76a906a5f3588e51934c01a053646f0c983ea2bd82ce2eaa46e296905a41b82423d4a4d210e6a5b9278e51a95c2ca1e0a2f1004c1b206788964098011a94c09207850b7061804d03bd0b603b8011a93c2ce1dba5e1911c2ce2ea83ea9118f31a92e496a91e2c63cc6a431d5a471a8fc7829106a3b1d583859b6c7929b66a3705e85a9a8ce2424236a2f032a7d1a8ac08a2346a2721f8b89a4dcd66a4d6a233228d999bfe6fe90fa245a87cb922ff6a1b93fa245a85c242a526a132b78475a83cce216a6a0b1fdaa07338819216a6a03103a6c19bcc61a9b086b61ac82aa9bc69ff02484fda7ecdba37a507b41e902222569f7186a9f338c87f1a7bd0263df69eb102822a11969e70fa843da78c8fa2b868230cfa821a77ca52a76e5f637869d742a902e2a98df224a831ea66c74aa6669d33cf8242412a94fa538439a73c8867c569cb30f8d9da56c1462c8894a250a2eea5669c7a62a9c38b18c01a6fd12aa6ee52e30069b734d8d9da6cc17207869af1d68de9a6ad0aa37a69a738c8e89a68c2b60f6699f2b58949a66c0ea0f769970d583dda64c8e227b698f04883520f4683b3d0a49ea0e49b32d089b1a62c3ea10969872559075a60c096231697f2b783d5a5ecb822736977025a97332188cd278c8da27868532e48aea2868886a14685f))) (q (q (packedGroup 6 0x74fc78eaea5d2f1cc8512145a39a8bd87f174ac4da1ac5d2736eaa3d086c21a25e89fd748cbba29d5d1f29b88cd396c0160c24e4f3938b323964f672cc8b4a3d95d171ab8d3a3665d0f5439bba2879ba5742d8e23309b01740dbde6f598729cc9b0d73fd90e358991573ad3024c28c5d734c6921fc5c5f17a98a970fdc3e7174acf2b39cb1711c4ba12d87f92b3cace0a4acdd70ddd0a16f9d4d42ccce631744a312890b170cdc367349cea1529c3170ddcfe70d853e7115cff14e855673f5cfb9b08e9d73cc28ea8b5cef0328149739cc3a16a5cdb2db8b6a2fb8bf271987f1735c2921245cc705e85a1730c09213d5ca30a1823d719c7062135c2f34a86112b3cbee2f98e9e2b39cb27198b6e2da8be62fc8b52123879e70b87f21a38e6570bdc2e74b5c672fb8be62fc9c65727c02a16a5c97100a78d2b3cace72c5c8f02184f571fc61a2135c3f71f9ce12b3dc5eb379c8e0a58acd3dec10a3b58f792b3caca2ab894a2b39c3e74f9d462469961723c2962f98ad22fc8aae71face273886aab225c7f1719d4d71cc1d20135c5761c888661a5c2f2fb8bf2b3a9c2eb2d9c4b71f987d70becea2fb8bf26119b1a43bc8266bc4acfb2a85b61939c2e725ac822b39d2a17285ce7369d267158c7e333806a72384d52b3dc96b2085ca71c9c96b209c9e2b48ace70b9cc61cf84b62fc8bee21285961ee86c6b2a9c4a16d864e1ab9cd673c9cee7288c42147ad0673a808243b804e433829e3eb8605728c53214a80cab415c737278ad22b39c2e725ac82731873e12d8bf22fb884a16587ba1b19c4a14c85b619384be15486ae173ad06032808214a8c420139d6e71c9d160a78c7e01a860690284d5725dc9e70b9c4a9419c96b2c9d2273985527555c9f70b9c4a2fb8bf22139c9614c9d1e7388536154854eb3e9cf9725cb6e2da85ca1fdacb27305c8f3df8ec633e5c2f2fa8bf2179823e70b9c967239d5eb2ca506b44ac9d723dc2e75c9c4a2fb8bf2213ac821c185ca740853e73c5c2f2fc8bea179823eb2a9c4a14c85b62da8aca2b38bee2f98b5272384b6172acde743884e21287061e7859a3a78cae3998d8e3608c5e00d80260529ca2727853a70b5d0f2d48b6eb378b6a72eacb21fca5061a38e66b475c8f2db8b6ab2087f6b2c9d5a7439d567238c6689ea3428fe6d1f2fb8bf269d981e20a99edb42c0d61486cb3b428bee2fc9a2ab2ca506b446d1b6029a1a081949db45ccce33f6d13b43980a2059801b43c81a20a99d5b42cbee2fcad0a683881a6016d0b2fb8bf2202880e6086277277a275941cb6e2daa505b41ed06156854e73a6d07711855270c6d030208151b2ace42b2a6cff0328529b3ec5220329c45b2fc0ca1486823370a821732e3ceb345cc72fb8bf21f38849730c5e6b3d5c4b71285e6b375c4bb2f9c4a16d9c9e7329cc63339cc1b3decde72e6cf317898a9b3bcafa6e86ceb2fcacea610c81a205880e6106ceb2fb8bf2608881267c6cdf2f98bf21245cc3b1889a27306cbf2da8b52b2facddb39c52a00d8c5db38cb6a2d4acdf399aca9b2fecbe13684ae2db8b6a1a886961aa87fa1658b6e2b482b22f98bf22ab9cb212384920f6924697c6cdb37fa4f5b35c51e1cf6cbf136acbe71e9d2db33cb9244d6cb720a88226156cb32fb8bf2b2bd9f6b26d80a2099a29b24c0b2b285c7f2079b611b3cc2a16c45071b3850571ecbee2fc884971bc0b21435c6b2468cc5719ecae2135c63092823d714cc9a3315c4bb26ac9216d864e2b28ace2fb8ad22fc8aaeb33acb63da8f7e8df8ec671985ce71e9c6231f9c4a7149c7e333884e1c687061ab86b271e8b662d48cfe71b89ce266a2ee71a5c4b173acb27129c7eb34c0bab286cb32fa8bf2179823d719c64eb26acb63da8f9ab3385b62fa8bf2b209c667439d5e8feacb27236c832fb8bf2b20884db33cb6e2da8802b3087f21868bee2fcacceb3498222059809b34c82a2049a29b33cbee2fc99f2b31d80220699d5b30cbeeb309a0eb31acc2b32c81a67d6cc7b308bf26016cc32fb8bf2b30acc62039809b31cbeeb308bf26086cc3209880a68a6cbf2fb8bf2b2ed8a663088265f66cb716d84ca31c8c7e75b6cb309e823db2bc79e1236cab2fb8be63a76ca71e783ddb28cca21426c83b208849b27cbea2fb8bf26089a5e08194b5b26ec927386c973268d15b24c5d67176c8f0fa8b9e1086c8b0f6848db20cb6e2daac8143fcdba43f6c872bf8c09a87caeaa876c8318687f9b1fce663a76c7b644990a2819905b1dccc64228f91b1cc66a8366c6fb1b85521539e4db1be0de1569dcdb1ac6b229b86adb19c05e88c6c6331fac5a8d38cfdb17cc9a31cab6ab16c06a88c50274098ed9b15cb22121a4bd9a9c206285a6a611060ab2368a0e27953c74f293c60135fb734e86417e7df9e7eda0b6197a1697eac07e09cabc17e7df9e7ea866a82a5f9f19486567e76c5323b89edb13cbc625aac4b22d89c18b6c22a8b668ff2f3a8fdb11ca5a8b3a631b10cafa2838bfd) (packedGroup 6 0xbc8c81267a62971e383262c38be236e881a37f8e728a5915e45991163c9a44e37aa2a60e18d6221c6f1f23d8cadbc6cbaeb7e6297090a4da8a56f173628e65bc4cdbe2c38ffa4008fd242aa5621baa25a1998385bc3e7fe6f96f0bbc29b5a2069b91bc2c80a2099be5bc1cc363168d9dbc0da22bbfc80a6816efb8d58745a72cc26a726ef71e3a4316f8e0ae859865e7eb56635989b8e90c9be1bbccc323158d9dbbbcb7a2b86eeb3108c56376adbdbb9cc4214a6ee33589ae1868e1b67bb89a6868692f2bca92dbb7c01607a6edb2c98151bb5c57ab9e6ed30308231795c102795606f028a06dbb3cdba38588269d66ecb1a7aec702684f9a36cdea4458242936a8da9e36ec313686c1b09ec261ac6ebf0ab8645baecdd61cf6eb7abaa36a83b6eb334c8d9e3098dd9babc52214980de9056eab2c4a3eaa0c9d21ba9e3ba2b86ea306485b1ba7c8ea8e86e9b12e86328de6e97936a899ba4caf298267ab36e83269ea6e8f2ad8aba1ce6e432ae8ab61cfadaab906e8b0c9a629ba1cc2a3128d9dba0c0c20526cb337facb1b9fcc2a3128d99b9ecc8a1759cc1b9de1b682f8556787471f1c8871e2b86cb3b2ca8452abcaae2e26e7334eae19b94ee529626e6fb6aa5f1b9ac8ea2526ad7353aad5b99cb169296e63359ae21b97c596b904fc7281abcd1a0e71613091463f18681b96c5961fd6e5732284f9b94c98e4566abb36eaab9b93c8f227f68273308ba2221a825b92cdfea118cf2b2c6e4736ea7a9b90c5120136e3f977a845b8ec77e37a6e372bf8b9635ca86db8ce2c29426e2f3588d666a16e2b382aaf9b89c826a2768773588cf2a1d6e232bf8c0242590aa958a8f9a6bcdbea6b6e1f0328151263e49e8b78bae2bc8d62294898eb64686f2868886a1b8bfdb86cc8a3676e17936a8459c5ccf23934e4b1e0a715263c98e3926e1312b86adb83cdbe1d6a441b82cd722966b6f2e5ab6dad8c826ad86e0794583d1b80c7363796dff1de878e5786d4b204880a6bf5843610ad4a6196dfb216a4363ff8b4ab58e49e9866717b588aa29c56df7999885db7cc0160068231b7bcb1e9296deb206adde2a3a321b79e66621964af206a4aeb75c242936add526ccb3226c64af1e3a4ad9c5cba29c56de337588ee8c16ddf36eaddb206886290d8ffa2d29151b75c81a8a5e89a2d2a78d725c80a0c99c968a5a2a5b74c24293684422d2a899b73cb0e1e38df1b72cdbe36e9b19b71edc63598d626ad6dc76af8d726f66dc3873a14e1efa175b6fc87a28f8ae1b6ecbee28e8bca386a2399facb1a0bca7e9a09caf2a096db7189adb30d282b1b6bcaaa2b183d5a5fcab6a5f6dab12e84b21cf6ce30d5ace20f7668b2aca689b69c8ea0396da3206880e60a6d4b202ad49b67c0c201f8151b66cb260f483d605187a997bcaf297b6d974568fea1f06d9328c8ba23c8520f483921201351eb47b91ea01341170c0ad85044c1120008115b29c356b294de73798a8a37d6d8f36e8bae359a47da09e82637d6d8b0d5813a1e883ddb61c7a6a586d831b086ae34e8649b5fc35204983d1994cb062e8888635ca651b5ec146b5dc7a60f36d6b203ad69b5ccdba206a47db5bcdd23718641b5acdba2e88d6291f6d67359ad2db58cb0e0b4aac5b57c47211b8aba2d88c15b56c80e201974db55cab23056d532f7a4da41c8b3aa266d4f3058ab22ae89fe2e08465ab0cba2ab06d4b201880e6146ce712cace5b18c5c6b184def1da8dedb2dcb9e2cf6acf2bfaacdabfcd76abf67232eca721a8ec32ea8e66db2c3a6d9a24cafaa2468572bfa8558cacd768ca6c73205acb5b02c082b0268132e4a811a7dc672b1c68732baa871a22c832a7d67372c3a73534bcb0ea224a3728d8d2d420ca36420646b0faa469747cc867476d4737fa4cd73cc57273c62db25ea2d9ac8cb0eac86d4306185a1a4ec366a4e6a0320baa019b1cbee9b144cf12784cd748cb127486aeb1aaaae99a6cb169a66d3f385880ea2665cf2eda5cd90ec76690e6d3b2bc909db4dcdfe206a4f5b27c7c23fc8fea913915ab276b833d8844174bc9fa27d88f2ae044e318684e21379d2d8e8ca3a8e86d330908be2382a49a1008a9641d64d7374a4d5b4bcdba44fa425b4ac3560519011b49c0ce24c88f9745dd161b0509f4278b4a3cd6d231038bf23898bce2e26d1f1038465b44c47a0d383de93ba5f1b41caeaa716cfb255a0a9b3ac8064ab6ce32ad873db2cd15a9278e4983bcb122eea531826c87621f8bbe2705dd783b9dd615285568266cab21d8c5630c8b1a29da5320c08d9d84cc57a13d60ef79aa13214ea0edb0aec2a8516c9f100ac8b2098e72b20caa210f47db1f68b89897cb2621d887a8975d5f2fb8a3e21e93c33749d5d4edce262e253b34ec8a0628693b54ecd3c228393b1a8fc87621f8319a8bc87621e813e2c9893d902c87621f8bce2745d7321f887a27b5d6f2e4abeea875d5f0d58ae1756cf429c85d570d98741751d3d24ef88864fa50e316f85c684e9ee205e90e1)) (q (packedGroup 6 0x3a58a962ec83ea3599adabbf8afe30090923d0a49e10a8e4e268a0412a5dae22a58bae81a95ee95fa07e2eb83ea6718afe300ad364249d5a534657f8cf820957be06a6b88a962eb820a8cf95ee81f83ea90eb026b4d9a9157be06a082a33e6b88a962eb95ee81fd7262bf8c02423a4dabda972d57be06a082a33e6b88a962eb83ea57bad3667355ef6ba93268a5b02a57b878a2c6ad8a635606b6b896e26b8a43abf199ad6fee62210a5ae36b89bfa7e5cbf63a75bfb2a59ada6b8820a8cfaf2d6b8ca961de8bae6b88afe9a08c016b8ca966b6afc63a5af216b7c206255a9d210a5adb359877abc6965e2165ad3374a9a5597d0024f9ca8ebd84a976728a962e58afe30093e34298e4b4038d6f1de88652a5c20a8cf9a6d0b5e70a219420b08282d6368af3e670420b08282d66e19ade1de880a10097c62eca43abfdaf8a80ea01e6cd898b3ff86f63d0a4b280442d736882d6358a0510b5c20a6728af235caf86c039765082c20a0b5898abff99c2bed99e5262da660b5c20a368afeac05972a082877a9108dbebff9749082ce4a08282d635b83ea4f89ada6b29ae22c193222eb8be236ea2962068dfebdaad72c0a95ea8a2915a4578dde2c88a962a7a49e3c8a9d62628e554f8cda20828e4a0b58d6e90e877a359b02a6988e966ce93e20c4965e0b29f954f8dbfe80d87a26518cc281f4d6f2eb97c25e397222c1877ab598d5b3a597c90b5ce4a0829c1e6fe93e64f89ade5f18b0670581a72ec83ea1de8dba206afaab77a26e92e8d5a35b83320ce8ffa3ff9002384a4da3d090aa39e842610a8df232682d60694e4b0828da281a83122bc9ad23589f96392909e91a82ce57b8e9657d4e4b6b48ba22bc8e4a5b85ad32bca652c049ad257c878e0c9a57d81acaf20828da2c068d62c0c83ea427a46a90ea4620ad99c62c88e962619ad66a488860d5a06aa1f83d1c0ccda2c068d62082b0325c69726221a822416a4dabda8e965cb70333588ba22bc877abedad6680d97023a5974e5e687a2a0996c9c06c20ac05a651069c1a6a007017672b00f2bc8d72c0366535e5972a5f3877a9948dbac05420b082b01a6705f8b0c982ca0fa8bb2559e52674f420b08283127e28d623689f96559b02f5b882ce56a55672e88af24278e4b392877ab5995663a5956d7e2cba2c04972a57c82ce0fa878e0c99d3e7e28f263ca87b60908f4210ea63210881fa533819a0508299c04caf23928d72c039569082c20ac04b01a6b6972290e9a86a9f90eec0a9ae33a59ae1c0acdba206b01f37fa4b9c06c20a368af3f359a051082f0127079ade5f18bb20829c173a59c25082c3ea1de93e24f98dba206afaab76885a92e8d5a35b83320ce8ffa3ff8e12936af3eb748f4239e9c161098d0e08282d6a007013c04b01ac0770276a2a43a5c9701f6718e96c07702320699cdc07cd625b8a46a673701bc06b011bedc77abed701b2bc909e5c0877a2e88af2b59909e3a59709c04f0026728af2c0397cec04b0173a597d5c04c77abea700f0faa32d575c7661de878e575700b36f881218470071d9878e582700335c99c9bffcbf6bfeefc63a76ff76e19adebfcc80a89b6fef1eaa5f9a07ca06a076feb358a87281d899a8206fe72bf8766aa158d341d89566e750ef1e2877a634482b20a90edbf8dac21df9919bf7daaa1df9901bf6c886a086fd76c0876a6406fd352f875a5366ec31e9aec1a08caf22e88a516c8db6aa089b21bf3ccc2b7a6f97051a4a5abcef96abc9ae59f8cdd69f858eb1e2876663a69ab1d2a9a9bf2e5160f66fc7374883320ca9a5bf0cd62a096fbf0d587a20f66fbb0d59a89bedc8120cfaf19becc92603a83cdbebe68a27b6fab2068dbab76885a2a3a9aa4006fa70d581461e8a2e9be8c7a2a586f9f2ebaaf9be6cbae9426f97193aaf235c9c1dbe4cd8e3608c5dbe3cb062e888862948dde2476f8b1de8402202af862a3a435be1c80a100877a89ba436bd89001a77caf2a776f8336e84022098e16bb3a89a456915e3fa90aa378865a1f06f7f1dea601bcfef3eb74665f36ead3e997915e2a3a9a9bdee31e37a6f7720695d1999c80a942a6662166f7333889818afca0a8af6f6f8bd8b89bdac81aa116f671869d29bd8d0aaa3d6f5f220891db2ccd62b2c504741189b50ffc3fe26d46ff1bf8ae1bd6cd6635899c18facb128fa6f572c788e224f6f5324ea3b721ea3b5bd2c61abd2490b2428aa5bb8cd66bb86f4f1e0876e69e6f4b1e686b5bd1c8827486f432c4ab76baa6a2b2388b1ea8aaded3b4cede3b4694742a902e37da946247641337da4128a968db1e38b0e36e881aa366d63b589119bcfc1fa8ab63378cd82650ffc8820fecd4e83b42e36a5a7fe6b040bf02f83fa0ff8eb23c582e1bcecdbe1d98de9bcdc7660cfa435b8acbaeb8a46131e390aa9588fda9cda25a74fa2a61ba86f234a82a21846f3320688126d04fb312880b23b346131848fb21286f2f2069a7171fc7fa71f87f5bcac8120c9af122166f27362a53d) (packedGroup 6 0x21cc0be3ef88720faa43ab1296061e38326bc8a435b12c8723efac4a90e95adb12cafea3dab13429900e9bfc78e219487302f97025528fbe082864e2bfa8f6425908e0908fd25b98afe0c9a5621e3838e9b98be236f88129bf8871a43efe66745aff0c9b0093efdafeac48fbea436b2302f9701ac4dafe1e38b0eac8ab1202f878e0c983eabc0a435265cbb63d0a49e10a8e5626589a272f8f21ac8c3261e383ea90d880202f9ad36b48e9dabcc8b62a06a973618d496bfcfbe6bf69d32bfa8f6999d0a64039b2d6e2edf69cf5b3b403885d6bfdafe2bfa8f6429900e6cb95b16bfc0be5724fbf02faff9356cdd23a24873aeb887102fc20a1938be2ac8836e2c88d5a36eaf6a456915e4598f428b790aa9138fbe6bf8a322bc8ba6358ae9229480be3788dea0ad874a1e2a45a0f5831e2a996a6241ad7a5ce5aff2c88dbabda915a3d091669138fbe8cf96fd3efcdfe2068bb6b12874a92e4d5bac88b223ef9afe3569b8a3a59769356dafeac8820a6cea7923565b8b3588ba6942a66644e914a1d2824241aa49aabcae916bfcfbeac88b2208283ea90e9b8a2bc8d6291882b6916a9d23a59afda74cbb6202a50a999aa9644e874a090ac496e2cfbeac8820a6e29b3b8cf8e966ce5b8b2c8a79291682b6a74aa963a59b89aa5cf423ff9b2f202885d3efeb220db820a1938fbe6cb80be5b9a69e5c240bf3588ba62bc8a322f88dbe1d988120cfaf3aac5aa96445886e01d82423f490728958446aeb80bd6cbeb222c8a4be082ab222c88fbe2bc8d620faa4620ada45a90e8ba63a59b2ec1094ea06c842a3d18f52418914e2948e4e266a041c10e45ab6198f21e2a8264509b25916c79e9164fbf8cf96fe8cfab22082a43a69aa69e6794f1b3c68fbdac8eb22c0fef6a45a900ec0ec81a2177037269955d6cedb3a90e97c9904c78e0418cc29047033090a449c0ac42a06689c9c09cc82135701b4268865bd8c1ae10a6d67202af61ac8ce968cf95d25c2878e0c9a5ce69a690f1e3a4325ba5a830358231598eb7607940a722ca516addabb60294f633d8843d278ca02278565b255a90e26b420b596820a6724f672bf881a36e8326b758f66423ad668a2420b598820a3a753232bfa8f5082eb22596820a4c88b2292f8b22bda915a3d0b02a1d287666a083560f582b65c7a9d30faa9d1c05c2b68a5cba6ba45323596a33e4c88d6291aa8da55353234c8a29657a6b2359899ce596d6625968e9dabfccc2379565f228813e250565b5978bbe6e396628cfaafe596565f597aaff598b0162ef9b8e9fba33eac8b01a1de95d20c9aafe69a6abb2c1aab9596d65a92b9c26c0397d5596d65ac039569c06c77a206aab9c05c20a598877ac0a9a4dc04cabe2e26fff2288b168ed811e24f6ca302c8eaeb286ff72288941bedcba69425c031e3a51d598d6626728e96598afb67008e0abd6a45e6716fb7700aef6382820a5988e9666f8bc667195aa9178b1a5b88d4e94faf870adaa81700dc0259899b1bd8ce0ab7d8e51b55cbbeb558dadbc6c80a66c6c4b0fa843e109aaf30c7a77d700efc65989c01939c85a939a8f5530d8ca530adfe2c6ad8980dc78e56a5c0366ba43a5b85b8f2c88c156b8cda281457cf22da0ed598ce9680daf1abd89ae25988afe9a8ac4aabc877a5d98402bfca43290da01e400956a2a887a242a8df233096c5598c77a0829b8e5989c025f38402bfc8b0690d90022a890aa8078df21e88cc26525ae380daf1a6b86f63bc6a036be29a09a47e91e4256f1b80d8e96bf197ce81aa6a2abcefe65d257cf6cfa43a5f35c033539c0e700a53aabc6dfbbce911644a824294ba256b59cb363006c4b80d8e960829a3a69b9a4ab129a66c039705b12eb7a0adaa825c169b73688b7e2d7ac4aa6d603780d877a3a5898abc0ad332bfab139a0a8f5aadcb7e2d7a65322889c180dc77a3a58d66262a0362c1a65295f8db237a912a94ba8f6bc869d32ed8425a3dcb9a300657f200a9a580dc20a1de8d66be2898a200881295fa8f66b499daa698b262b78ad6b66a9d2368a0360ed8949a74c8a224e68f7082877a3a58d66be2898a200881295fa6521eba03636899daade82b6bc895ae2e6ae21994c98a2009ad195fd9fe6b499dd8ffcafeaad607f35c8de581ac81267b565f0829a493ede6aa44b4a970b4a5e1262cd661de885a40090aa257adfa2cda435257ca8ea3d495b597a435082c20a26299ca3a5898a2eba06a5c98afe300908e42482423f9a49e2a584022028e0ab4ca49aa52a50ab8a87c21f1895a2578332354860e3ed85892a5c98a81a8a965c4606b2eb8be20fa9ca681f8e0a8ff8afe300908e4248f42927a06a10a63ff3a5898a671607f2a5898a66c606b2eb9d5b41d899639555ef2a8ab11262c98a082c20a8cf8e9d262ca963a5898a57b97ce2bf8b9630090a6403aff25d955ef359af8a5ba498b3a58a962ec95ee262a6a26b8c80a6825adb29da3fe94f498b1dea01e90e83ea6e39b3e202af8a89b898a80e55ef)))) (q (q (q (packedGroup 6 0x2bfa8f642590aa424a2de2e69a1e358a86e9829b020ada7beb619901733cb9a2bf8be25deb0865cd8d6204f8b260cf8dbe3b04997c378b9a2bf914202f835626597726ed83ea358909ea3da7ba6ab908e42490966d3879e090a2de42a861a97ea60a9129b9a0ad8de2a588cc264149970d58b9a2bf80be2658da2b71a8f673390923a7a2de374afea04f8b2681d83d29f38a060ada60a6f16febbfab07681d682b0adafa1265c0be0d5879e97eb086265a7bab5e9b56a249b49265c0be3588996b5e9b5595fe7ea013514345080be95fa82ac27a9526c4875a6ae6953c2980be2bfa8f6423909242582423d090aac2585eaa54709fa0aa57ec2980bec27963a6ae8b1a1dfad8a644709fa0a874a450b0a62bfa8f64248f42c27b0e3985af5f0ada989a0ae57e45080bebd79a22c2980be2bfa8f6423909242582423d090aac25a95204e99b62ed83ea359842a257819aa0a8439a54cbb60fa87aac38813e97ea952c2670e3c368d66a6b98e2abf9b01c36daaa631a96e69e709757e95dec23cd66a6b6f5f45083ea02faf5e6eeaffa6d68e0ac2cb079bd7e57e450b0de20c8e9da5fd91a9e698c537ddbae9e69aa920ccb1ab62835628e80be2fb8dd22b888d620c8b1a2bfa8f6425902e42a90929278f422eda98a0adb0d60f4a97e03a8df633098c698798f537dcdf6c258925a5fdb4a9879aa995ff0a602faf5ec23a97e95f8e9da5fd63a6c481161da991195ff0a6450af5ec23874a0fa8afea3d908e090b0dac378b1a0c083d6a5f831e95f843dc37f0a6c2770db2bfa8f64238242c2980bec368116c37a94a1da98f5c37db062659af1c36d62e58489972bfa8f642483ea2f88995bd7c0be688b0a6450b08e0fa80be2bfa8f6423909242582423d090aabd7833e36f843a37c81fac369a1233095b604598a9c36cbb6c26813e56d6f5f2bfa8f6425902e42ab0a602f95fa6c18b1a0458302638b0d66c08a1a3308df637c8d4e2a6af5e29f70d74248f4242382422ed83ea04fb09a0f4a95307ea951c23c0be9e495b5450f0a602fb0ae5558afea3d9092425a49e42a8b1a2e68afe4509716359a61ea6b97525cdad8a5abae3ac238db220c5143045a7920c096ae5cda96e450976dc34c08e0c370a702fb0a668970cf2ec83ea3ca8f42108b0cb06eb079c31e496c30e5229b970bb2ae8ab6c2e70bf3588ba628cab1637a888244589c22549075c2ccbb6c2c70bb1ce861a66d70b72f18b89c2ac0be68870a7c2280bec2aa33ec2983269739a1dc2ac0bec2a9a21c2cccf2c11a62239570af02f977dc2ac0bec2283ea2e78f324248f4294d8326423824210e81fa425a5622c3829a03a838ec29c79271770a302f9a25265ce0a265709f02f95b5c26e5360a67097220b0933538a7dc23cdba5e1708b02f96edc21d77aa24976dc20d8f63cb9611a91ea46aa2706fc1b9129c1fd15e42a8de1c1ec5e66576aff1dfaafdb9bc79e0d583cea5fae6dc1dca1a6e87073a11a4768a5706f94b9321c19c8ba2717063358a7b9c16c8a2271704f361a8ddc01cf2e62a6a632bcaa61a5bcb06a5b63372bc951d63bcaf254bcd629ef551f358af39082c85e9c2842902fd51e02fb062082952e8cd8e6a63b87a6547881a10d884e808552f547a33636e80bec01adda0c9833e582551f63b80be082879a54ba792c15aa7ec198b22916ad8a0adadf6231951d8a3c1b2221a28d547d51e6929a6668e970606c88862bc83ea8a3551f547a03db7dcb2292f6583960a52954bc0bec13adf6c1655275f1979622197a9547d52e5478886549705b8cd8dba02fb05ab7659433539d2963bc0be65098ee650a33602f99ee36e833eb766adfab7a899b6dc412b6d594302f9942c1ac78a62f5943b7db0668cd80be57383262c3a8da3d5add63538f269b982b65b1a5be8fa9941c19ee928cd58ef1e2876663b70631d999edc17c0be573705b0c995cdc15c1320be83cd8cde33602fb0533a59a75c11cbb206e84298cdc0be8cd9a6dbf9c0be69b6337bf9a33643c908e090a26a02f99edbf9c0bec119a768cd90f2429900e6cb820a9a7afe5c11c0be8cdb04669d704f1e395cdc11c0bec1195cdc12c80a825704737490f242382420c9a6ea9268802a69afe5c10da5a08194b1bf9c0be682633702f970521ce33611040bf02f8872ba4ce6a3a76b232e9a90f358a509256c95a216487302fa90e21cab22b12e43a67a5b8b42a8d4e2574873a4380be69c8872082a90e02fab229a7ac4a358af026e29a05ac8e90eac86c4b9e49a61a43c87202fac4a3a78afea3d90a6403a90eba4aa820adad321d2a97ebf9700b8d68cfdbf9e57e2174fbb3ee8f1b0a88f19a74cafea3d90a64038766a746e93ba487665b96e932bfa8f6429900e5b9a9d32048861a43e9d2a436c4b21c80be082ac4ab5ee69e3a76c4b21c80beb5e8e9e082aa820ad879ea5f8b9a2bfa8f6424a9d29e490a6403a49e6808d623948dfab12885db7dcfbe0826d7ba7496e9b12c8023a24fbf1e7a01d) (packedGroup 6 0x8b288596ffc80a2069b7140ac68240a8bc28c395ba40a86822f0a30e9628e9292b9bfd962c6821e38b0e40a8bc28c38e929be96f20faa51e0ad82ce9629a319bec81a68f5bff6b5979ac03a33e6ff658b364a3e9578cd4e8fa502b40a95ca1a0902a2c3878e57896525c099c60fa82ca94756533a3af2d578c68240a9652592af2e69c95e23d598b9578c78e2c387ba5c083ea96295e294799ea0adaf49962c3263538d929c49a61594d02a572902abc0878e0c9a432594a43581dcd7ea5756530fa976140ad65240a964abdd95aa9a8954940ad65240a868281d90a6403964a9be878a96266fbbdd885998dc77a982cafeaa1658b17a9585895c512b6960772bf90f28918c025588b96364a53a5575bf7a268b4a10f56531e38f66594964a5c28326a9e99cd6bfc4ba12d87e9594d02a3d9878e0c98afe1a0964a594970aa999a69634d0f289197c9594c326364a38e94e82b69b9a2f295897ae425ab6d592ce8e1a055e38958f5e1e3af2a6bf5597364a63540ad02a68d95ba891909695883261e3a5be5bc502b1a09596592868240aadfe63495e29a88e8e2069651634c3263d9aa7a3a39ad5592d64a0c9878e3a3adde701559763485ea56558d32bf8b0e59255971a095965919bf63d98e8e6ff55975658682634964a6488f563a39c05565c78a1e39595634c6822f28d928a8902ac1299f940ad55a3d98e8e5e646831a0b0a13c8cb9e0fa813e9b583d120cc2b60f3468302f868220cb08a40a8f2249aec56688502b0fa8ba640aa245450caf228c8de2a77911644a907294b89022ff4f2320c8af23588682c2980be2f895560fa91422efa4be3a5964237f8dba91e8f36c2f96121d28f22456a58aa1195fa200b0b93c8caf23588ba628c8f428b78f222948952220a53627151430fa8af22e9963aa3d902ba1c90922208f42c0a4df71d28df120cc0be1a0b0deb1588325de83ea6f58b9a2bfa8f64248f4294d909642a908e0908df66e8902a6c3833ea5b843a64381fa04e829940af0de20c80be1a0ac566f5977a2bfa8f64248f4237d9ba242590aa40aadc66adaafea62a82a643502bc37883202f8682b159bd65de8afea3d8df6b5e9ba2b159bd62bfa8f64248f425de9b5692582b6be8990e330a04537dd0923d08b26bd7b0d520cc682b1580be2f88832597b08a2ed9a122c18df640a9aba6c48d660cf8dbea6b9116446a49e3948b3a41c88d62368dae6f2502b37d8832a54b0893b0c5ea1ea4df702f8682b15965e6848bc62c681160c0a53e29d88826888d4e2c180bea3d909637d8cc262a4df740b90aa2c18de6378874a2a6afb120cc682b1580be68880be1a0ac562c6a792b628ec25978df62c1902a2eda8f6424909692790aa20c9142330a42664651433798de236eafe120cc6829e4965e37d8b063b0a8f64248f4220c874ac38502b3538d669509aba0ada8f64248f42a624df73b08b1ab62a7921a0ac5602f9ba6bf78afe20c8df53b0c3568438b1ab62a7921a08bc6b2a8a3ab1580bec2b91fa5c596ae2e68d663b0976eabf911a44aa49e94ba50ab1097525dd8bea25aac4eb14a2f62e282228e64ec32c68bc628eab7a228813eaad82f224f8aca8eda23a265c972c16468302f9a16265b0de2eba07602f8e961a0adca6878d622bc8ec240a8886294a9de4168cc293691420fa85ea646a7ce63851435cda58a5e14ec32bc8d62b728b222eb8be204f8ec20fa926a446a2de263a60a37f82b6450ad869ad9ac149ac13e37a874a97e8adaac651432bc8d6228cadca2f8991a6c6a7be1da833e4459142ac54ec32bc8d62b728be25cd833e3b0502b5db9bae6c083ea9f34683265b0de2c88c162d68e962eba07602f8356b62902a49a86826348b06bfaa6fa221a716bf88dfe36e8f36a778cc263167172c1a826a5f66fb6f7990e6ad877e9e646832eb813e97e83d21d282b61a08af29829062451a716c1e46836439ab61a0b079634efde5db9ba22bc8df549aed8a0d58bae10daca6916879e03a812e046813e0ad82ee6348b069bea60a22190668c4b076b94a962c218cc249a926201370872c1a9de2a68925c1dc8da2808921b94dbd2b9499099becb064e593926f7990e0138dba330a9623789bc64498a028c4a6f9bfad77a5ab9786221ae533309cbf36ea9dd634cbae2f884365db9ba24e0937e6eb83ea28c8af2982804e37f905aa5898d140ac996c378b22b6283563058b5a3a58bae81d80be2f88436358adc65de93964e49bde643aca6916879e0fa8dfe03a812e046813e0bb9ba20138b06330a9626f18956280a6fa40a9cbe41d6963086ac522b5852a1cf874218688499f3cbe237fae5181de33e2655ccf2c19a11265c996c2a51432209072235893d265cafe45080be2f8b0de2659cce5dc9b066ed833e36f8a32358a872a3d908e425a7ce41c90aaa2f9b99733cb9a2bf9ccea3da7ce687a076358909ea1b9aa99f3d0928b78f4242382420fa8b9a2bf813e2c9b09ac3581fa0ad843a982833e6c36077)) (q (packedGroup 6 0xe386823a6936a62e438f5d3936a1a090f242390a6090900e89a8e8e0e3b03a63c438f1a088320e3936a5d398ae43c90928b7994e3a3877a429900e2e78b06248aa3ec0e8bce636a59e704a2a26518d4e2948a5a22082b62708972b9b49230e383561a088324da974e0fa98ae43c908e09090928b7909640b994e3a3877a1d28b9e2c18be264e8dba206a4f610f8b3a3848e0e2a7833a0cc8cf6493924a49492566338a1abe390ee2c6a6168e983dea7582b605880ea32e8cb2455a80201b892133dd74e0fa90f242382421a088322c1838e4da98ae2e7994e1d2877a424a2de425902e89a8e8e64e881a10f83322a7a4f63838e1236e87ba390a59e1868f5632e8cb249e927249b907e30890ce3ad8cf6185a01949eca1abe3927a49f8c223ad8616804593b636993a967861a651a852971a86d653c6824da974e3a3a6de63058d329da83294f58af1a08e9a4da98ba5d390f2429900e6cb964a4da974e43c90a6403b03a63f574f5a7936b20c8b06330936a0fa878a562881a1a08e9a5929a729d79369562d58a216536b1a0964a20c8e9a5c09bfe1e28cc22c1936a5c255efa6e9009562e43657b90014dacdba2428df22cca9bd242cdba9d6438f1a08e9a0e3890a5614f571d290f242590aa20c8b063788d4ebe186b5242c38e572878a20c8cc20e38f565928b0643c909642a8df236e95d10e3c8323d583ea242964a4da838e653490b1e383262c18be236eadd6206a28a4458f269e38b3a37ca2a62428f5d0e3c8325928f564da878e0c983ea2c181060e38f26090af2e10f536b2e78f663cb98c13d5d54a59288321a08f565b08f665b24f573d58106725976a5f48b060c9a4123538f2e2e3a2a140ac77a1e2878e562483320c89973a6868120cd02a265936a20c964a62b9bf65d358af708970263483ea69f98aebcc87aa97e831e90d58af1a0a69a2f29b4213e813e9fa8b269b282b669faa2e389835697eaf2e62b98d66c8994d62bef2e28e98ae1c1870e70cae9e4bc804e8e6a23a2e2818a0a65c232c9813e10daca6bcc884e80e5c130bbadb56fdea7eb1258d3698b00e671574f5c088334da902a592974e43c908e09098d26fd883299f5bf789a881a67c58d32c9813e0d5af860f4574f6fd98d2704974e9cc9b2a89b970d5d3d72e98d974d704c812206974d634dbf62c9813e0d5a5fa0f4874a0ad9c126348dba7085b2b2bf9b29708d6e291096fd634cafe634972e5f290922e48d72a485c130d5a5fa1d29bfe2188afe3fe9002402a2d693690aa94b8aa237a8c023538b322e5a53aa2697ad62bdcba62b9db16ffc81a5c25bf72c9813e1a0a59eb299bfe1d2876697e974e5d0831e206a24642382429369bf56ffc13e2c9aca66ff5c079f0a5f96ffe60a5b9483304f88316d0cb260bf80a562bdfda8f9853a7fc573b89196fd4dad36a68d54c39b5a53d4dad73a530973a5bc9b4240a936a04e879e807878a62b5b439bea6a266e5b2b3fe900a5d6e4da94baadd5cec996bf197594dad64a4da94c3530973a9cc979968cc81a9a8536b6ca936a40a83562c69a320f45b2b40a879e0f39a330adaa825bc575b5bc94c343c908e090a26a676536b68c96f2c0399b9265d02a530975a265964a04f936a90e9bfe6d09b2a9ff874a0c7a5f96ffc80a2c9813e0d5aca60f49a7e0ada6022169aea3ffaf8ac038f423539c2294aa53a2ec9c114dacb2604f97d24daaca669fa6016cae43a20284022c9a436216831e3ff90020f48f4242a82b694a895e2ea8bb23539b3294e9b294dac80a100af365d149972c9813e5d8936a0d5aca626583d269f9a9ebc29b920ad9b2389b8dba92e9a9b3ff8f429af536b5d8a43a6be49972fb83ea4da8b2604f86820d58dd2b2983d269f9a9e0adb00e6e08bca9faa10e8e8a3b6b6e9a9a3ff8f421098bb22659b756a6ef02216575b40a94c204f86822bf964a5d69a9ac1288331d28832aa05a9b6a68afe8b28b922e59b229679bfe1de9c056c8cafe6c887665d062cb3009136423aa165d35a9b2bf8b2604f8356b29a5fa1d2b04a6a68b922e59c07701af8a9808d4e5f2a53a5eb5c075cb97225c7abbe9975a9b202840244da2cabfc972d5d6d75a6a690f2423824289a99d16a6d76a9cc97315d6cb2604f8356a9f9a9a0f4877a0adaa825da96aa36ea4425d79c062e5965e5d65c072068afe30090a6403a7016ffcafe6ff8b922e78b965c8970e5c7abbeb7e5bff20284026d9e2ca2175b23c12aa8620284025d08b929625acf20499d16b2e26a93f90f16a6c13e2c9aca666c5a7f1d287661deafba97e58cb206ad49530d02a0929b226d987661de878a6b39a9a6329a7ebe894c20ad9aca2e4a2464248f4294a97196d9db221a08e8e6ff5b236c89a3640a878a5bcaa820adad8662b5b2340a868296784363a3884a9bea0221e79b669c49b227015bff6ffa7162bfb04a98097999c5e6027015bff6ff9b6a6a6a6a25d567132bfb04a5e6acce5e35b676ffa59e6da9b665d58b920faa58b) (packedGroup 6 0x868bf669f838e24b42e30868bf669f8a86047838e0b88b3e6ed977237de2e28914b3f0e3811e2fd8a8669f821a0b8892fb8d9a1d247ccc21df8df10b8cafe6ab9ab62868b96a1488862ff82b6425afa242a902e6318cc22478df624b421b2bf838e1a0821a0b89b065dc8e8eb2d9bc10b8c21a04786822f28bf669f8a862bf838e2868b962ff908e42490960908f4242a82e26fd964a2cf86820e383eab72811e04e8b1a2bf9c22353a9ae37a9b1a1d283de0c7ad0e10f5c232f29c212cfcafe5e18b3e5cd5bf70e38bf62a199b50b8d09642a90923d08b1a23f8afec3682e2353a53e0ada98a2a6dc965cd42e3abfa9ae638421b0478b1a1a08bf669f8a862bf838eb628e8e0869bc26ab99065dc8dba330877e2e7a755086cb962bf838e0478bf669f86822f283562c6ad8a2a18e8e08682e236e8a1a2ff90923d08a9a1d2877e0f5af5e5ab4a9b2bf8bfe42590aa4248f422f28df28ff8cc23539c225ab42e32bf8b962868bfe42590aa4248f425e1991a0fa8cc20b88a9a6fd421b2bf8b962868bfe42590aa1a08bca047838e6b0931a4c798c636e8cc237c9bf61d288d6236a3a60869ab16fdcafe2868b962ff909640b8b1aa51a99a24a5a7f0e39a225928a866fd9a7d747d77a5e1971635caacd6fddbf62a185ea047813e2c987aa9f083dd6fdc11e2c98afe0e383566fd97723c8cb9e30090923d08f216fdcb96047813e2c983560f482b62bf838e5d38c024248f427475a7f2bf838e6eb9bf669f9b027fcecb65db5bf736e838e6e69aaa2bf811e1a0813abf79bf636e9b9a2e58afe2f28b1a5db8c0242490963d090aa37a8d4e708ef5e94f5a7f0e39b9a7089ba20e39aaa35c8b962bf811e69f874a0f382b6a175a7f35c9a7eab35c2304783560e39b9a2e58afe2c683d25db82b6a715bf76e8aac669fc2de5db4a870e39a225929a7e0e39a16047868296788fe6fd812e231813a04680ea2c1838e2868b9670883ea81988866f7acb62c18bfe425902e4e59bde4e49b0e6438dbaad88cc26d5892a8e6a6ce2a15c232c18b962868bfe425902e04e80ea967977a2219c2224b5bf70e39a162c1811e1a0a59e0e38a1a2e58bfe42590aa7fca96e895ad860ad9bf6a14acb66f76257646acb65ab5ff32c18b962868bfe42590aa4248f420478682967838e7fca8520ad83ce1d2879eb728df2330ad866385ff36c3879e0f382b66fd9d1fc32ac8d37dc0ea2a68df60f35c97a5b96ad708ccc25ab5bf70ad9772a14977969fc38e688838e5d3964a2bf9a7eb2d9a2969fc38e047a01a04f8b26b2999d564ecafe2e78c02423824264eacb6a529b6164edb1a9d29af162bc38e68849970d282ee0f4467322082b69c942e337c8de219c8425047dff2265974e0c9838e62ba38e0e39a2262b86820b88bce5d3838e3cc993a0479a7e6cecd4e8a85a7f3cc90928b78b9e2c3a43e6c3994f0b38a59047c6825d3a6ea200861a1fa84b69b084162e083ea0c98f32423824210e81fa424a2de2e798ae2c382e22f3838ea8f89ce8a889c20758d4e36388828e6a3ba2338a52047a2567258792643593b425a56262b964a5d38b0e0c9838e6fd82ce0e080ea8b558af592974e0c982e20e398ae64e9a7e17a9d1d64ec32664e9ba66ae9be694e87820b28dba653593ba959aaaadeaa320ad993a8bc58af59283260b8838e1a08d9294ea4126ce9c220e3974e5928b9e17a98ad904cd923e4638f8e3a4129119ab9904c3261e0a7198e3dbd6a959ab58b5c2ce2ea83260fa908e42482423d0843aa0b84218b2c2ce6ad42e31a08e9a0b8601b0e39a117fcc38e56d42e30e395b617a82e176ccbca364a2a170ce23a07c5a7f0c9aa5666d42e30c9974e0e3964a0b888fe69f8bb270c9d1f644ae466f95c330e3b005708ef0e6d658afc208f2e9d299190b8c6820e3974e59282e22c39c3270898ae6449bba6f587920b39db162bc8022c3974e0e386823cc90928b79c961d298ae64e8792641990e9bc82ceab55c331a0838e5d3964a0b88b0e7479c326ee9ba676c82b60b2a38e6ae5db3c33a6e5747cbca389993a3648e6570ccf3242590aa1a08bca2c383260e3aa7a8bc82b66848b168e3a53e6b098f3353a9f90b8cb0e0c998f270c9b3a0b89d1e0ad82ce8e39bf5747c3260faa2f2bc2a51d725c326a999a1d70ccb0e0c987820b2aa7a9b99bba6d68f2a2ec8f4298f5c230c983ea9e3a6ea3d799126f5a5621e4a5bd6ffe53e2a08b168da5bf76f7a7fe6d55b3b6eba7fe6d25b2f2e482d235cae216c8cfea1f15a7f6f09b9a641a7aa58b594f353ae89651d93a564877e577593b1e0879263158f30c98792646a7fe63d58db2819bd1633c5be80158af43295925d6c76e638574f0e396ed4dac77a671527f92e927b6a6885949cc09a0c5526f31f84c9495d0f2494db3a429524f1d9878e581524b1e395ad455c09e74750ef402a52eb0e438f17a838d3e4cbce8a84f571e3954933dd1165d691292cecff63e449232918b8920cc2b694a438f))) (q (q (packedGroup 6 0xa89660ba8886ad63fdb72be998fd97dd4fe974ca166e765bb2898a0e5416597048afbd964ca42369658b18cadb194dcdbab8e64136458cc2040a6ae24a9bce2358dad420d082a00638f12eae11542d51296795098c5c1268ba630b2839a198bccd72a6b62e32e4ae098b5c9ca2738a6ea4c62830c99d3d895e2c23955b37b8b9b3635c9a8d806cf164075ff32e48a516b3c80a6b35fdf1dea5b97e7c1468ba5d1f03a83d9725c5ea8d45c2325a89f51a0ca3a2fa896ab148681701cbea98b5b3b285820641282422d28b42a53593b22e8a7562beb7a94e974f0adab0549acad603951fb40690bd2f8c10224a4a8725aa991248c0fe09a49032faac520e34683b13af6d10ec96ab148bea238a8ce0e388a68a7438f317a2f6965421b23b89f9046c6820e3811e086ac562f38a86046843a03a813a240939e4e69aba6448cc21df89222f8839a0ed977e47ea3a625c91412f8ec56644877e330977e2f891fb6f58d729ada5f63794be3b1599123308bce2c6a54229d8d4e2208be22369bca25a9141248c13ab1599121df8cc24e6939e03a81da07382725df995e97c84c23f39bd62c682f29508a76353888226e8be223588da49a49032408922047843a2a188fe1a0821a04b8bce45089ca2df88ce3218e65248c11e10e813a0468a862c186820868bce0e389221ea91fa62b839a5d358af0e3811e08686822f38a862c1811a10e892204e87aa47e8b1a04b83d69508a760d2ae567ed8876450896a25c98ad47ed93a0ad839a47e593b04b813a07684ee09c81ce2c683d69508a762b6834a7ed887626e89fe62be5f24c6938e2839f9d248c11e10e813a0468a862c18682086838e0d589220ad83b647e974f450aa3e25a89728e9931a498938e330877e283a1a547ec19a0739a7e48091fa8e949231a0838e047821a2a1843a04e8b1a03a8bce985a54229d874a353892224091432f389cd248c8822c1896a2488be233096ae6428b9e37bca0ea47ac412f8cb06379a316249492325b896a2d9887628e88d6236938e2484903047843a04e8a862c1819a2f8890110ec11e086ac5610e98ad2f8c3ea2e7abee300443b17a8682086811a2a18b062f3838e2f883ea2e78c024239096090904a42a8dee0a689ce07e895225a843a82a8aa26ac891e6424def2f88b9e2a18b067014be31a0821a0468a862f3838e10d89020a689ca2738f8a25a897209180d65ab8cc27824a9b797a0e214ea129248c3562c688b62b88dca8a049031a0821aa8f811a2a18b062f3838e07681ce0758e8e5c591fa5ab995e13b978633084c2be0975238989025dd8bea25a8222013a39a24849032839fdd046c11e086ac560e39a22047890204686820868a860e3812e96788fe2f38be227389ca25c88ce2a68d8e3a3a2a264e4be3a8f813a2c18bce0738a9a2e78c0242590aa3a3993a704a2a297c8d4e4988dee4cd4a9ba8f813a5cd91fa2a6a5f24459c1293697529d38e8e5e14903047821ab1598ae0468682047821a9678a862c188fe2f3838e2f884363a3adca5d385ea0a689ca273896a25c82468c2a2a264e97365de91422a6833e0ad89015d3c38e0468682047821a3a3adca2a18b062f3819a5d38b9e64e9a7e300a2a20ad9096353a9aa0f3574f0e3811a1a0811e3a3adca9678a862c18be25cd977a0cf91420ad890217a8a99240cb9228c9116446912a41ca2de94ba726240aa1d450c38e0478682967821a5de8b9204697360cf8e8e5e1adca2a18b062f38be2b6183ce5ab874a330aece4509b3a5d4411b047821ab15838e0469a2149ac9fe6f2411b047926a1a08a862c188fe086974e04ba59e2f3aa3e70889ce2728b8225c88ce30d811a97c83baa0d5c232e79c0730090923d083ea94d574f0e3811e1a0a59e086977a2e491fa480926a2a18b062f3811a2ac83ba3a3978636e974e2738b8225ca836b9b574f48081ce09cae6e704a8365d48b82ad889fe283977549ac11e086838e49a974e047879e0f382b62a18b066fdcb9ea715b236c8915969fcb9ea70ac8d592e9da2964a87047a01a2a18682086ac560e3974e3a39a220e3adca0478b2604f86820868bce2bf8b9e64e8c028a8909635390aa37a874a7014f231e9b0552a1ca86047821ab15838e1a08356806813e2c9aa7e97eaca60f4874a0ad964a179995e3a39a7e3c89912aff9bd53c8c11e2c98afe3c85a7f747977d592c11e2c9835604f83d20adaca6086ac560e39aba6ad8b92b419715046eca6916812e04682ee0138b3f25c81ce2734a870478b1a1a0a59e0868a862cf813e228893e2b6aa32bfb4b3f1a0838e047821a2a18e8eb159ba66eb9b022bf9ff12a1c11e2c68682967838e0d5ad8a2a1874a97eafdd2a1c38e047821a1a08bce0d5a10e3a38a8636e8b1ab15965e6e98afe5db8b9e30090924258f4242aa5d27084a872c693aa6eb813e228a7ea24f89c225ca3b5086c21a0e386823a69a2124bcac60d4a5910b8c8ee2b8421b0e3821a0b89bf624b9b06b839bb524bdbf6) (packedGroup 4 0xac06a930b3a51daa1c326a9564ffa52a4fe4c86a672e79111982e60a1ad6a5b358a45d977ef3a977ad45632c77690c58436329841a89c482b536a232baaad1962c4129625ff32ba9ff1a57cdcaa576a172bbaac1a76c272b6769d72c9ad7d8ebcce2ba863ab1c687ce8eaa3ae16c69c71dbaa91138c4ae13869c32eaac45a6fca3aaf769bb011aba5963cb0696368fb2c3a8f9a6acb9ab4d641b1dba4198d1c4a68d150530189051a66c96e339698b2e6ae32a3d697f1a58d3a36a69630819a5da54c4029368242385ac899e3c96a3899c469e3a29e3998c86240694f0619a81957c81a9576947289ac399d6ca16301a75a42369232d2aa5a3ff51534548ff939dc2429368e7639e8b4ab20691f37f874e954685fab9aaf213f682f21f8876274682b18dae99a06cdfe39567ff37e8e519f3ca4629086419eac96ab93678f38ea7559d6d04a090820611184422a7a8199d5cbea25ab01236b62e32bfa2e19c6ef4e577875a57e4cf72bf8cf5579c77a1e395e59c5c77a1e395f57e7c7a67e749471e981462c989460f667132ae87459bec4da1ab66f32e6a61d9b7c97206566cf27389ca25baea217685e23e2665f3998d823178d8e3996637be999f998bca3e)) (q (packedGroup 3 0x44ea4969cfac470ad95e1ae6cb1a2f1ab9a9506c3b27b89f623c8231affc6a2b956bdf032856a0556bbf905a9e1ae9ccde1696b6f2e58a2230169872f68b96a616b6390bad3dac1c2aa0c26b0311f834ea0faad5248ca262486aff22a89c1a89c226a8984822d68b6227faaf32b68465ab7d08e936ad3e4258dba0cb88161846ad70d3847e11c45671c185661486ad318e863e00b8c3e14b632f0fda32dab1d9663a6aac68cf9969ab1d95e977d9723588af202fad6a5fc995a930a5de65566939a48406b446ac3200880e8999959a83e6462fc8a3a2e2818aa8387f5aadcafe) (packedGroup 2 0x3772c28a9e0dd892999ccb1a99c40a72c580a5b53c27205c814a013aed2101adb1b52e17a83686528656d3717da171b41e18e1b2a175b21ec86937ad3d454cdfe20683ea3d8885e2a89151b33cd62a366c8f2c3878e37a6c8b2ed8f42927a496b11a509b12cf3e)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(4,242125811912511557938190854),(41,15146926024837),(47,33864843807),(59,72387552950886531790597826023940),(68,9293627408785417),(69,7506732205027985),(70,42017311),(71,21514756639),(86,13766483845257),(87,8670227179323015),(105,600553589499015838842397),(123,27425579149),(125,4511425704497862283),(130,3241437327275020),(133,3501489495608205956),(134,60661390),(136,27836097159),(143,27690344591),(144,211743),(172,12252775786643),(181,74744376),(184,4439684908055109270),(196,28501422229),(198,34010928324),(209,7063546236621300742),(221,5912387393178317335),(223,19248976242696),(226,2254795509361555993),(227,566865534806481813436712090),(228,11839114384521),(243,12665898739848),(248,4511883240118245018),(254,30254925941),(255,1569904772211902661301260),(263,38125447180),(268,9997659120350228),(270,2032878055234493826202),(271,19662099985430),(272,19662099985422),(273,19662099983374),(281,11016497343630),(282,13078217176214),(283,13078217176206),(284,13078217174158),(285,13078081645710),(296,39487557129),(305,10277415978813956),(306,10280715588489253),(307,20075359784997),(308,10280715587439108),(309,10280715588487684),(312,1792763503013201793701),(315,12392635386500),(316,16860476166309),(317,15691170269828),(318,15692244011652),(319,15692245060228),(321,10351223251423271),(322,20217226874374),(323,10351222039006726),(328,24471752326),(329,30917873831),(330,30914203270),(331,30917873286),(336,6485353944895529),(345,13150294198918),(354,20492642702858),(355,10492234943190538),(356,20492646372874),(360,25009673866),(361,31455795371),(362,31452124810),(363,16105367230090),(364,31455794826),(385,10770410850248210),(386,10774259678341171),(387,10774259140945426),(388,1989205820309796809617942),(389,10774259678340626),(398,12806297577106),(399,16655125670067),(400,16654588274322),(401,16655125145234),(402,16655125669522),(412,11976244269723733),(415,1071571583011455788052),(416,2032986212269172802714),(435,30784706186),(447,2272956331817464852147),(455,4006810751191576243),(460,13081444705446),(461,195449),(468,12515549669929),(502,2309849960702910756523),(506,25550480554),(507,172869),(522,6556817215749663),(524,19536353981981),(540,1443335445625969676),(549,11406618723912196),(550,11406619797654020),(551,11406619798702596),(559,4132521344844763269),(561,14595962014340),(562,15695473642116),(563,15696547383940),(564,15696548432516),(574,15833181032070),(576,1107140656280644398957722),(578,4476813013187640),(583,13237444633979433),(584,9576824801862158),(587,605513307808863470144264836),(592,52791432),(593,7085552145085076),(595,3501489495608204420),(598,4085862264487450),(599,50496303127),(607,4511883240118236299),(608,16108059989642),(610,8598675024415),(611,7516410621380041242),(613,7612284111496840),(620,11689678545656332),(626,53840012),(629,44912293),(632,22967089928777),(633,11757088458443790),(635,54367430),(636,14252096437905),(637,54367374),(638,54365326),(639,27836124302),(653,14821020293719602),(660,11970670340647492),(661,1660426737913969177),(662,11970670340647444),(668,7755433874051609),(669,15147331848340),(670,17418832654996),(671,16796599290004),(672,16797136160916),(673,54368969),(677,8601357806105),(678,5851894041845801),(681,7588219999861902358),(683,8811240487490714),(691,114357),(718,188199),(719,29581714059),(723,7732475925962986522),(760,3027142627265470812689),(766,1750638641696484369),(767,24202299093072),(768,47270115416),(769,47270115408),(770,47270113360),(773,30256771232),(776,7173748923172946978),(788,31585291913),(820,3811454250301361529882),(829,50633425470),(832,6561611423455139883),(843,37595394568),(847,74784054865502219011070316880934038),(850,17212950832818),(854,34291154103),(859,83919413),(872,33887201460),(875,54368966),(889,50496327736),(891,896327513901184354312),(893,13041429021),(914,113541685),(915,51035564140),(918,12389946041479),(923,51304528494),(924,26267917806654),(925,28398218411039),(926,26267916753982),(927,2355930651352679134358),(930,34291182782),(936,7009925527627107332),(937,7081983121665035268),(938,7154040715702963204),(939,203559),(940,7172055114212445188),(941,204595),(942,7298155903778819076),(943,191253),(944,24878082193),(945,208749),(946,221977),(947,5316783586016496644),(948,137993),(949,207625),(951,201485),(952,150285),(953,207629),(955,207631),(957,3418323273654798),(960,217873),(961,219921),(962,221969),(964,203541),(965,204565),(966,5533379409930627588),(968,12460950106757),(971,6678156431897),(972,47270083097),(973,4406442120735261),(974,5065147713282672648),(976,213789),(979,219933),(980,221981),(981,20418163228),(984,4475095626774),(985,8740409720345),(987,201509),(988,203557),(990,5280754788997532676),(992,15489718099083),(993,153383),(994,26488164517),(996,34021153467),(997,217897),(998,199467),(999,201515),(1003,199475),(1004,1894047872303763972),(1005,98861624),(1006,775809989745708116484),(1007,12599999672888),(1008,213813),(1009,24202298039885),(1010,34290128574),(1011,5848685627421),(1012,211767),(1013,577218187782886806533142),(1014,215863),(1015,7933291039),(1016,204601),(1017,211771),(1018,213819),(1021,208751),(1027,222017),(1028,7506732203191432),(1030,201541),(1032,207685),(1033,166665),(1034,12392094270009),(1035,215881),(1036,195413),(1037,38269123640),(1038,213837),(1040,217933),(1041,6867292076844288012),(1042,211791),(1043,217935),(1044,1804823127164985353),(1045,207697),(1047,8744165195293),(1048,215893),(1050,219989),(1052,7444104811786046486),(1053,7444245549811274778),(1054,276136600307386213720409092),(1055,7011619336587609122),(1056,69325675479078300837084757878848883716),(1057,199535),(1058,208745),(1062,164633),(1063,8601768061469),(1064,11842745355909),(1066,215929),(1067,1025761566907089049640),(1068,2310210601753772643490),(1069,3500820990655270020),(1072,203625),(1074,24467501609),(1076,10492233063878159),(1079,30914203279),(1080,4221926203455461925),(1083,43109359689),(1084,92324381),(1085,26130479638557),(1086,24202299085329),(1087,17061133838),(1089,203637),(1090,204661),(1091,33746426508),(1092,8740416812599),(1095,42982998583),(1096,15594727956),(1100,11546325554582033),(1101,8740416812575),(1103,26197988782136),(1104,34010928268),(1108,8744167816733),(1109,32935873173),(1146,3283766948358286364),(1150,185157),(1155,3824198903642761244),(1170,12527362929206),(1171,7893826718958137),(1172,92570174),(1173,13036190749),(1178,8701967509033095),(1179,10281334063779877),(1180,14592731589266),(1182,4332152869108244),(1183,2291984841712876052),(1224,92338785),(1242,15417347179065),(1260,7262026318266961),(1261,4565468900026316442),(1264,4601497422166322841),(1265,1959034955528779376716),(1272,92570165),(1273,56536100887),(1328,2623840927136948959770),(1346,3265999251415531536),(1351,13237925673468471),(1353,4547101556921633308),(1355,13237925673463337),(1369,1659613643419167764),(1378,1876598144832126490),(1379,12529533223481),(1381,34022730421),(1383,3248653897805617193),(1397,12531143836217),(1400,30254901365),(1401,7190001832985145),(1403,43109365848),(1426,2129787570477902356),(1428,8917052203236895),(1429,30120423513),(1430,5137346045616097292),(1431,14664815948433),(1432,3970782161124006538),(1486,47300264476),(1491,8630426216182294),(1494,6415109197156377),(1523,16798347274957),(1552,8949636802314815),(1579,3844293507265081878),(1586,4474698743321),(1587,11703814478373),(1588,3970782161138690180),(1590,4582913873753184832),(1594,7893828866441785),(1595,25855322779177),(1596,25871439933496),(1599,1201199935876068450268200),(1614,7755433908709509),(1616,6486386625827445),(1617,12392094269497),(1619,6128983214411495961),(1637,2069716331871365534252),(1676,4475089782586909),(1695,3418935574931468),(1696,11497396838026),(1702,43116149268),(1713,4546819804380829768),(1714,6674527829533),(1715,12806267371039),(1716,17347422811831),(1718,4548158189766797460),(1719,435197012035768844558860),(1720,17345809563764),(1727,49903267),(1736,13484006623171610),(1738,43117232702),(1739,13041429017),(1741,8881054770326070),(1742,14539611208171025),(1744,15146926027397),(1753,3419215024897562),(1762,56569917463),(1763,30256742553),(1784,6486178581737525),(1789,6677608544788),(1790,26194476282892),(1791,8600133716494996),(1792,1587558317795324436),(1793,8811239547181722),(1796,25146241683),(1797,8881952135903316),(1800,54368910),(1803,10774465836246546),(1804,2309849960703174187652),(1805,29975140901),(1807,29973616685),(1808,1754893429789949702673),(1809,33603536538),(1810,4582212389222514231),(1812,12674015933009960),(1813,3826100226458157086),(1815,38043688),(1816,27690343953),(1817,17480431259294),(1818,6488884845312495625),(1819,10351222039006729),(1820,1894292158914627964036),(1822,58556090),(1823,4584466189310835866),(1827,15691170269833),(1829,26486065809),(1831,31452124807),(1832,27691138191),(1839,4476400697387588),(1840,15691170269837),(1841,25009673869),(1842,20149715357199),(1843,52474432),(1844,4510297532946265237),(1845,30107057293),(1846,15349590615207),(1849,31049471626),(1850,8883123347114108),(1851,5922471102452356),(1852,22454278793),(1854,4583551602603682458),(1855,8881052874735656),(1856,4583553113754478656),(1858,7049403938668598),(1859,4042416641277993536),(1861,4547665054498375828),(1863,7612489329616905),(1864,30254925972),(1865,8740414974489),(1866,8597655513553577),(1867,7296518382492804),(1871,19250184203284),(1873,4583130353959238725),(1877,8668436978551967),(1878,1000368381387749052686545933),(1879,17552508808857),(1883,3418735993173004),(1884,106179),(1900,34013017781),(1909,11429480553513),(1911,6274243931689509),(1916,17409157126173),(1922,5851897271472169),(1941,3535614339103871505),(2018,2713670538508825),(2021,66713697),(2023,7084519738125460),(2026,27417975433),(2029,16860746704530),(2039,13237929700786741),(2044,23380216818244),(2046,11429486829609),(2054,166677),(2059,12665889282153),(2061,12389923975732),(2074,8878985371221535),(2075,28507736741),(2077,4566455853583267511),(2079,25852504207413),(2085,3418940147003421),(2086,59087555),(2090,11758256689549838),(2107,32808217284),(2111,7188488948357770),(2115,7505286945907333),(2124,15691169469060),(2128,13079554325549),(2139,6697271100730933),(2152,6908800130914872),(2187,14038809516682),(2188,10280714513697284),(2189,16654588274325),(2190,8811378329066123),(2191,5984198490590290444),(2192,55465242143),(2193,92324437),(2194,3897490083562465416),(2195,6521639980573321),(2196,1995533324692024273041),(2197,24274784540764),(2198,50496302617),(2199,27028968089),(2200,10911423888386582),(2201,13081841319574),(2202,19662508932637),(2203,42966744117),(2204,25543124622),(2205,12885122160547343),(2206,12815647311419435),(2207,11056284949046301),(2208,19250185777684),(2209,8744165195290),(2210,2292129221326943254),(2211,813190677333598021649),(2212,16999395192478),(2213,45666839060),(2214,17557202495122),(2215,29582269124),(2216,34021161147),(2217,19250184203272),(2218,54366862),(2219,30253355662),(2220,15489719176334),(2221,27836912270),(2222,1792762621681473227908),(2223,5984022706571452940),(2224,195425),(2225,181021),(2226,3825390076019618325),(2227,174877),(2228,12004196973291532),(2229,8916793065548428),(2230,14247790450827),(2231,213845),(2232,23377663519252),(2233,7084724688596104),(2234,7084723748284552),(2235,32936921749),(2236,25850356723253),(2237,8847113526539938),(2238,2125489689979423114394),(2239,33733826186),(2240,22989052548),(2241,16935246204054),(2242,14169252598336),(2243,30256763552),(2244,217929),(2245,7084723748284551),(2246,193345),(2247,50617154616),(2248,4475573909093432),(2249,4511425704489727115),(2250,8606334626357),(2251,4087445900257821),(2252,16861955974808),(2253,25855322784311),(2254,10527142423055887),(2255,59091616),(2256,187179),(2257,1967303730415031821),(2258,27295045803),(2259,187173),(2260,26486067365),(2261,16861283575442),(2262,187149),(2263,27029746312),(2264,29581711499),(2265,28506688165),(2266,27432946341),(2267,5438647320081),(2268,17350251342003),(2269,4168341099096118404),(2270,300148345282963164646997562500),(2271,199463),(2272,4439367835572841607),(2273,7049258033244201),(2274,1145755686969908156450),(2275,24743593620),(2276,4241209726855632538),(2277,17205419664531),(2278,6838640511356036),(2279,16862759955090),(2280,8670639898856598),(2281,1007656715386593971085962),(2282,25682597543),(2283,53310635),(2284,5840788570236004868),(2285,7085755747341444),(2286,6838365632402564),(2287,2309849960703314965645),(2288,12389946041485),(2289,12393570708109),(2290,31061021320),(2291,151333),(2292,16861149882002),(2293,23128252557),(2294,1182643179879544151153284),(2295,14595017222802),(2296,31452124815),(2297,2051487103715253505686),(2298,32808217236),(2299,14872046791189),(2300,32932193941),(2301,1163753641891162888937615),(2302,20493313791503),(2303,4159740409061432),(2304,11838980166788),(2305,17350243215509),(2306,34010924684),(2307,219929),(2308,794247267842935314232672273),(2309,8142874722520726),(2310,14664815898137),(2311,13081841319577),(2312,1173569246525721424916),(2313,26130479638620),(2314,8985096192615577),(2315,100434494),(2316,4474699529753),(2317,2291252317664278),(2318,8738586141),(2319,7984492853785),(2320,8121939685429),(2321,6677205891609),(2322,2641205502858533551642),(2323,219935),(2324,26146317333596),(2325,26130208831515),(2326,7612424370860692),(2327,16809257057),(2328,4087445892379668),(2329,5047132827281795089),(2330,4477020776185373),(2331,4087232486191633),(2332,2092913038010362900),(2333,196437),(2334,2292234781698309661),(2335,4477021058021438),(2336,89440853),(2337,4439367835568378503),(2338,7984500718100),(2339,4439367835577029255),(2340,74760789),(2341,19533124090388),(2342,19662509981206),(2343,213885),(2344,24274784544860),(2345,29045396104),(2346,4477020783279159),(2347,17062706713),(2348,5120212077546060314),(2349,51422460984),(2350,4476814886206520),(2351,30255717024),(2352,25146769567),(2353,1182643179880025184868996),(2354,7984500730397),(2355,26267917779511),(2356,7047339142091398),(2357,8984890168928918),(2358,211839),(2359,196449),(2360,24202298038857),(2361,4404724128578616),(2362,47395929144),(2363,11016496292491),(2364,29493011166228),(2365,2292127782252592666),(2366,15212553781407),(2367,8602969206303),(2368,2861373215666866762262),(2369,15349993795253),(2370,26130208831547),(2371,13081847360170),(2372,8601350714393),(2373,15147331818117),(2374,19662509981209),(2375,1587452352362197524),(2376,146201),(2377,19322528609300),(2378,19528694905364),(2379,220001),(2380,16797136956100),(2381,13238066871298601),(2382,32805067465),(2383,16797136956052),(2384,16796599294612),(2385,34290103967),(2386,34289608370),(2387,8989294401258658),(2388,8743765176375),(2389,16796599294485),(2390,4902630611648519176),(2391,14539889437851162),(2392,215833),(2393,181017),(2394,29045396164),(2395,8668230820127903),(2396,16792291459125),(2397,3700107475337940100),(2398,28398221558327),(2399,1007656318998974965025924),(2400,26331923102228),(2401,1154508745646549774870),(2402,12875144177811),(2403,6784962295826240017),(2404,16866929125044),(2405,7612422758410375),(2406,8597862075951764),(2407,34013014681),(2408,17548607307414),(2409,5660817893913029149),(2410,21998972203063),(2411,4477021053038654),(2412,4475093415654967),(2413,6697905983154854),(2414,7257889295340096),(2415,9857472864203286),(2416,870209157605592373932561),(2417,12668723849749),(2418,5047132831443332113),(2419,4403895190434326),(2420,3718009644050841617),(2421,8989020060222626),(2422,7444104398663094806),(2423,2327393868069370888748),(2424,8601357791764),(2425,6128983214411520585),(2426,8744181217342),(2427,25854383255605),(2428,3500503712831706249),(2429,3718012876016095296),(2430,7084724688596113),(2431,16796194517652),(2432,17062721080),(2433,23381421603353),(2434,4548157635707626644),(2435,29712021170),(2436,7506937153662100),(2437,7506940242506388),(2438,26130210404405),(2439,26130202523189),(2440,195357),(2441,11422415386),(2442,4159734888541204),(2443,17209723291290),(2444,9997656972077073),(2445,3357128497021620282),(2446,13700725567154),(2447,9998691797842457),(2448,16809247285),(2449,25146769038),(2450,3843905110712587398),(2451,566865395950230019691320454),(2452,15146927101129),(2453,4406166832560665),(2454,4406162530513430),(2455,2338024973929756060322),(2456,1749476388784845334),(2457,47395927583),(2458,4404377443399221),(2459,5119328135284006409),(2460,16797136153241),(2461,9998695281210393),(2462,34022746317),(2463,6674529677341),(2464,92570168),(2465,13036187677),(2466,13696690890888),(2467,30107054223),(2468,1995749639655945745041),(2469,34274635423),(2470,34017225417),(2471,17548613347993),(2472,6674529675805),(2473,1750498317331870737),(2474,113541688),(2475,22550610727441),(2476,9575588389200398),(2477,45656336925),(2478,11300238277225492),(2479,38150093332),(2480,8914727985834650),(2481,34279888073),(2482,3897454831411210376),(2483,7754674364045964),(2484,11979542804607061),(2485,19536353966618),(2486,19246962977809),(2487,7224499296082059),(2488,4511425704498656907),(2489,9857679023157780),(2490,6674118883865),(2491,9998695287503386),(2492,26130203833909),(2493,26488166565),(2494,6486386625827476),(2495,83919385),(2496,42966744105),(2497,108036670),(2498,164637),(2499,14819778898180633),(2500,8670293209736358),(2501,8949220450533945),(2502,12531143835705),(2503,3100699032562708),(2504,19526673773585),(2505,11969020535539732),(2506,1894291770786889143430),(2507,171849),(2508,17071107615),(2509,50493156889),(2510,25852504993321),(2511,26130208814621),(2512,6836922121784452),(2513,8735306836509),(2514,8740408147485),(2515,51304494647),(2516,28938422462472),(2517,17209451453082),(2518,3419216903945745),(2519,13036179997),(2520,13833995626641),(2521,25876123374105),(2522,37732252728),(2523,24265498044424),(2524,66447515),(2525,8918925657080994),(2526,13237444633980969),(2527,7612490269928469),(2528,15147331807765),(2529,19261466620424),(2530,19527755381273),(2531,4565397637255755418),(2532,14661857919129),(2533,28603170476120),(2534,4477017015740957),(2535,15487432736409),(2536,15487029034649),(2537,4060852154769157268),(2538,27836882055),(2539,12666426124821),(2540,1659296984070367240),(2541,25924051986524),(2542,16807674427),(2543,25854115606057),(2544,29043797640),(2545,1951427610150745147714569),(2546,17548607307417),(2547,28367743155),(2548,5921439235773062),(2549,2292234781705927736),(2550,917636171855085879757956),(2551,29582269068),(2552,4169151857939541654),(2553,6942886612505222),(2554,14658763564680),(2555,30252831392),(2556,13078217176217),(2557,13149626259627),(2558,19662106279450),(2559,26147122636892),(2560,276136600307031751799606276),(2561,4402704618604292756),(2562,10947105725503),(2563,23932512403),(2564,7984500744212),(2565,10281058111080964),(2566,26130479634524),(2567,11758256690334734),(2568,23380213668420),(2569,4087238671757353),(2570,566855775901243746072466564),(2571,29581739660),(2572,16863704746628),(2573,12599998097555),(2574,14680488689023508),(2575,4582389964938751118),(2576,26267918593086),(2577,51304528446),(2578,6836922120737924),(2579,19598094151760),(2580,6677217972756),(2581,6677218748948),(2582,14535414213536278),(2583,2032986140179483142276),(2584,3419218117953556),(2585,51430864984),(2586,3418935574932494),(2587,2093089445217868361),(2588,16802687556),(2589,6849948451163380269),(2590,4511883240118262426),(2591,14595962014345),(2592,11757088458445326),(2593,8744176234558),(2594,17548613347994),(2595,15145850968203),(2596,8602976033353),(2597,27836125838),(2598,51304526910),(2599,51304496187),(2600,794379633266530567841919496),(2601,17350252153044),(2602,7754676515705477),(2603,29043821637),(2604,12389946037892),(2605,13081841052814),(2606,2051559162478464947866),(2607,6777573578761342533),(2608,8744164669977),(2609,6697905848408223),(2610,26336367244829),(2611,61710022),(2612,4367592540750840994),(2613,15147331823733),(2614,8742959857177),(2615,17212682104501),(2616,8120321468957),(2617,4367592540483716258),(2618,11839786261130),(2619,7514824228755220492),(2620,53809797),(2621,47277458008),(2622,13248580942049812),(2623,612804715951486085588665498),(2624,12389946035844),(2625,3609223354269110916),(2626,7047339143139972),(2627,26130202536507),(2628,34291150495),(2629,7050432593597062),(2630,8918443272538252),(2631,8744167829045),(2632,22075759704091),(2633,7189451021032068),(2634,8671259987881095),(2635,4159739736125460),(2636,34021161163),(2637,13237929700780569),(2638,17548070436506),(2639,19252876425753),(2640,5064866031465670673),(2641,47270105617),(2642,38401764895),(2643,11773486375055),(2644,55465244191),(2645,26267918564407),(2646,4421458164342411929),(2647,17212682106551),(2648,8951003642339855),(2649,9359962706501),(2650,6778207038659924549),(2651,50485030441),(2652,16864778488452),(2653,16864778488461),(2654,29581719180),(2655,8883328695494309),(2656,14595962014349),(2657,7444245754626742810),(2658,8605529321531),(2659,7611459477776519),(2660,54367433),(2661,7612493358772872),(2662,33616140970),(2663,33208504968),(2664,7612489329610773),(2665,34290105531),(2666,4477018226048538),(2667,25854115606069),(2668,11839114910340),(2669,17351061117620),(2670,4547383858291623576),(2671,2309849961116699009165),(2672,1071499419310914807825),(2673,7591817206361240086),(2674,33887211188),(2675,3535753771864068620),(2676,8602970779167),(2677,13834129844359),(2678,13766481484425),(2679,4159741348588100),(2680,1163827537165161588665478),(2681,19662099986966),(2682,14246448278667),(2683,166693),(2684,17549017048218),(2685,16789579000341),(2686,25855599358008),(2687,15692245060237),(2688,17411174394527),(2689,53303467),(2690,8810068626462874),(2691,1182624606330307719806618),(2692,16999253881998),(2693,23376050819604),(2694,3418733584072218),(2695,47270111824),(2696,23380216818196),(2697,30253334161),(2698,8037527227046089),(2699,27028959889),(2700,14664815956625),(2701,31452124813),(2702,9857678894709273),(2703,66427587),(2704,8601357543961),(2705,4404720226808332),(2706,4404720226808340),(2707,8601357531673),(2708,11841933744778),(2709,6672910397974),(2710,16809247317),(2711,26130210404437),(2712,25855331445304),(2713,8740408159773),(2714,1750498175462418449),(2715,19246962976785),(2716,1173570163732780195902),(2717,4124072169461258),(2718,3416739504468502),(2719,13837221052569),(2720,13027260948),(2721,6672910924313),(2722,19533124090380),(2723,2255957903610245173),(2724,813190148400054809625),(2725,8813030684322482),(2726,2236207379969595496098),(2727,9331087865057320),(2728,16791486152757),(2729,6697905174951050),(2730,16998185658005),(2731,28944873042452),(2732,17479214624280),(2733,4406168443973685),(2734,4477015004049461),(2735,23450420045916),(2736,1589307898740684914220),(2737,7930525620698668),(2738,9857679029449236),(2739,4476399756013588),(2740,12806297577127),(2741,15487425393294),(2742,1173497824663765557310),(2743,12428819459500057),(2744,15696548432533),(2745,16860476164740),(2746,32928516757),(2747,16867335973044),(2748,13696692466830),(2749,17488617732215),(2750,13378667727067693),(2751,15145852572293),(2752,8952316862214798),(2753,12390349482628),(2754,16802674229),(2755,4006810749037784198),(2756,92570137),(2757,2255957903617067064),(2758,30251781256),(2759,8881054493501460),(2760,51035548219),(2761,9856648229431313),(2762,17273063564946),(2763,3138039863450818351687),(2764,14038137640073),(2765,3416739772903956),(2766,185097),(2767,6505733887642307588),(2768,496791068624948602080260),(2769,7984501533204),(2770,8602976021012),(2771,25543392915),(2772,12254120585269),(2773,8989220301000326),(2774,13081841319566),(2775,33746426564),(2776,17062722619),(2777,185125),(2778,10316250283544616),(2779,47270107665),(2780,14175577119366),(2781,15147331820165),(2782,28642218644),(2783,27832958606),(2784,4475095626766),(2785,4530250033173981346),(2786,2328657274910459127956),(2787,29712021162),(2788,4403268670215762066),(2789,4403268670215775896),(2790,4548157707245400724),(2791,8600477307580562),(2792,4547559569832896152),(2793,33737496747),(2794,19248976243732),(2795,10915271776421398),(2796,2129364876976496696),(2797,15147331832453),(2798,8600133714397829),(2799,1163753641891093769170054),(2800,14038138165892),(2801,14045251968653),(2802,3735817413582200452),(2803,24202298040397),(2804,28642218517),(2805,92324444),(2806,14592727393421),(2807,7048372756222596),(2808,1749476389059574297),(2809,3419214217230873),(2810,1792384318899919327876),(2811,24270330934284),(2812,37722793996),(2813,12392635386509),(2814,11704351349261),(2815,16861146204804),(2816,181009),(2817,17556679805063),(2818,5922058382938758),(2819,11084677324422),(2820,1182643179879886269521542),(2821,28494080647),(2822,28494080651),(2823,10749236749),(2824,22860077101),(2825,4404040660925639332),(2826,11704359493677),(2827,7048439730082438),(2828,17416687291012),(2829,8989220301000335),(2830,14252085158026),(2831,3500503850672786564),(2832,24202299088457),(2833,30254885397),(2834,14511451804038685),(2835,30791802573),(2836,60661450),(2837,30252806801),(2838,10280714513697293),(2839,2003297547340237325),(2840,3842391033268749),(2841,10280714513697289),(2842,7507833735439524),(2843,6696318960955945),(2844,12803062398519),(2845,10386619027722280),(2846,4042487288117362728),(2847,17488365600988),(2848,19669758524954),(2849,8740413669947),(2850,14687373664482845),(2851,25854391386649),(2852,20218434833929),(2853,25168269071465),(2854,17475970301499),(2855,2292125372638576154),(2856,27296540937737),(2857,7612424370860680),(2858,17346891974297),(2859,17479753039935),(2860,4477019709549118),(2861,4475092870118941),(2862,8949634923265576),(2863,24471752329),(2864,58553407),(2865,12528184491574),(2866,12798884869151),(2867,4477016615435801),(2868,20218434833935),(2869,4439682292277390471),(2870,2292233335368859162),(2871,58540688),(2872,3321100320225964680),(2873,8530729332986023),(2874,13424742661691),(2875,7472843820673088),(2876,45383720),(2877,29980434494),(2878,11758256690336270),(2879,30914203273),(2880,7048439326118534),(2881,12668302814759),(2882,24471752335),(2883,24460951071),(2884,1995749638349871457425),(2885,12814753958238252),(2886,14177456390159),(2887,12872058743950),(2888,8916104796272287),(2889,15833180768905),(2890,7508108479124121),(2891,4477020783292472),(2892,16802677304),(2893,12242819771957),(2894,16799525405),(2895,51304497723),(2896,25009673871),(2897,26267918565943),(2898,8597655107201077),(2899,469905351694478799687453828),(2900,7444423120399137814),(2901,30253357728),(2902,8949346196026908),(2903,15487425658510),(2904,25924051974197),(2905,4406030335505951),(2906,4477016618598971),(2907,17556665624210),(2908,4477020783280671),(2909,6380006454667400),(2912,3357164578509236370),(2913,6380006454667409),(2914,7612422760247953),(2915,8744170978357),(2916,7516303142908367898),(2917,13484006623175706),(2918,3627310047146880148),(2920,3357022184479686196),(2921,7083486392946823),(2922,16929735394966),(2923,14524547674772),(2924,12252776573075),(2927,16934844335766),(2928,13080635955259),(2929,17345809541696),(2930,34139074112),(2931,25854388240921),(2932,28398205812238),(2934,4476532892384790),(2935,8736112393750),(2936,8143080477519510),(2937,99910200),(2938,8741349257247),(2939,30253355656),(2940,21244223109),(2941,30252810393),(2944,51167416376),(2945,2033040463473044695173),(2949,55465278014),(2950,17350255012005),(2951,7048441742037636),(2952,4088065313485332),(2953,51304494623),(2954,26130198591021),(2959,50633439806),(2960,1026546182058183462818948),(2962,2292234641042865197),(2965,16860475116164),(2966,8809174866932875),(2967,469947991542374593680974980),(2968,4404724662284820),(2969,28642742920),(2970,29043789959),(2972,17350238758565),(2973,6485212740481065),(2974,32927468173),(2975,33887213268),(2976,5921439236297348),(2977,33887213236),(2979,14937676148402),(2980,66175103),(2981,55465276478),(2985,595841864647958124672128132),(2986,7931148401453188),(2987,7825802244214951),(2988,8954181034798260),(2989,4060747981550340757),(2990,8140258944830614),(2991,16655125145237),(2992,8597448279011988),(2993,15692244011669),(2994,15692915100309),(2996,10877042234505),(2997,32926669449),(2998,3915045984511790212),(2999,7189451020506247),(3000,8951423231916661),(3001,26216582790),(3002,8952115276639382),(3003,8670640300701334),(3004,33887192756),(3005,8739634713),(3006,1163965310227572019768466),(3007,7894094072544799),(3009,33887185059),(3010,8952248663047711),(3012,5784807208299803158),(3013,17419642190037),(3014,6556671455029279),(3015,33078201479),(3016,7893819194637855),(3017,8917412483279508),(3019,8952236575325727),(3022,25854115611191),(3023,32791132725),(3024,4060994891174455437),(3025,30254901317),(3026,8597861941203604),(3028,3898195627637019780),(3029,15489718126728),(3030,28501408373),(3032,9998689912501265),(3033,4402105382887316137),(3034,26267918565919),(3036,14183645927050),(3037,8947284611710488),(3038,4159739194014776),(3039,17062721077),(3043,3141858211421273492537),(3044,4566279105339288226),(3045,14871242822297),(3046,26130208823867),(3047,26130210396717),(3048,6450375198845073),(3049,13837221048980),(3050,8742959869983),(3051,7297067871709320),(3053,26130208827963),(3055,7612422758410376),(3056,4403898020556841),(3057,66942647),(3058,2033040465122312136837),(3059,4473440515936799),(3060,6415944570139152),(3061,7049403930017849),(3062,23380213668425),(3065,8881876429210143),(3069,28642218632),(3070,33881683639),(3071,1007758478722810885246596),(3072,17341499894357),(3074,9472100768192556),(3075,11422416413),(3077,45673151061),(3078,73695800),(3079,4477021044636728),(3080,8949208757069855),(3081,10278585284708868),(3083,12389929216021),(3084,3812573751539090079258),(3085,3680292820183166989),(3087,17078452767),(3088,8880637338467855),(3089,19526677969434),(3090,1750497354863099421),(3091,17212540022453),(3092,33881914492),(3094,7755226675778188),(3095,8877477300813336),(3096,16802687547),(3097,7755226675746949),(3098,17339889254969),(3099,98892385),(3100,8744173075476),(3101,5911824375046506504),(3102,38043692),(3103,26335427743832),(3107,25855323565621),(3108,14872046807157),(3116,4406440633842202),(3117,4511425223462327450),(3120,10033600883601940),(3121,1154508851406093693460),(3124,14588969297037)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s41193,get4 s41193 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s41193 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (packedGroup 6 0x9c1e93a2e1a911458c49a124834ea2d504f206a9529c14b2f2bf8a0e2cba0aa412904e42391622ff8b32a266c87285ac852cbcafe36e8b422cbaa7143bd0ee21871271d9a5a99f5caf23588dba9f56d4f030807eb534f630fa8f622178aa23fe8ffe9368f429af8e71c48ce1ea376afb2edaaf9bffcb9e06baffdc47c2ce9c9411f123811d3bac81a9ba420f3aa8eea083711b358ab450ffcf4a3d490424538e563938b420ff7117c118b4abe76e632ed82cab9868bb1f8a8b9653cbaa65371131e3895e74f710b0b28776c4282d70b5841dc43cffe219710b096b107219909a0df710344b900e1dd8865c3fc07e053b0fb00a81e5a28cbaa0b384218afca12a204f3b28488da3ce837d0e0cbb206ca2bd0dde8a20ad837e0e08dde0dd70f72f28b89c3cc3eaa6a662398890f5c3bc40e0d3847a11a70eb0d3847ab4770e76fea425c38c1320f670df1fa87f61049fb5bffee32301426b219826a1d29d1d2d3ce0a28c8d622d3914abed5adf0fa81b22829add9dec78a9de6b073c19009a23f0de2e08b62adeb05aa2382aaac181cebffa649c37cb822d888aa07589c5a46cbcea466ad70d3aad5b82cc8ab8270db12e84b21cc60931038e3220d87f5002cca233680092a6f0da824854a2a670db12f85562a670d736e8e79c33c78a3308dbaaec66532f1a651c32cba6358a5e9c2fcbb638283f6201a5aa3fe8ffe3f98f421f185c210a642f37fa42ea2670bb1e981468b9676f9db8c01c2bcd721e0a92d93ae4ea3cc70ab359a8f9c29c2b68fa70031d9a551bd6c03200f8239434ccd6434583bab09839aa3c4ba12d87fda16c34e11966573828d661de85f636fa6562cda61aaa3913a2a3a859995cdbe1f08fd64f98fed60ee65660e6e3f0628239ab0cd6635c9889a83cc4a19267876b398022019805995cd6260c53c32fb93c197bc35292165dfbd6b002699481f67d980a20799d51efc7be1b599d165bc3560d3883d24bc34a24b596336ea5ed4a3d96e977928e566847e5fc96ce6578e9a65c8e9645499754a4c81a0fa8dfe92e8aa290d528f65b96ce3a599764a3a8c24a4528f654995e4a39956bee92933a699714a3eac25fca5de657878e5b3a602656840e36e84825228c12303836e4a4928ea80882e65ca65637f8bb665aaa0e9e1879a96d8516144a2f6365a53e94c97ce0c188ae65981ee658814eab1c1b203f8a1e75f678762680fa2198ffe400a49e958a786b8b6ac33a5997692b995d977eac6977959a92f8e962ae8b123a6995e65d996a65c80be1e38dba5fcaa62ab0ae3dab1ce96ab19975977cb223058b2292f99663a68bba65a8e96657a5de65d70a32c88486b62709f6ca885dc26c29209e846540ccd629cf90328a570971028465c22c1ee2f3a239b89cdbac1fae25c21c01e19267af9eb9fadc20e1961999fadc15f056196866e829705782b866285967af9eba195c0ec12604dae5b013a39ab9666ef2eaa6edc0ac47a9f25ca31169ca18f3c3b6c0a5c6f0179c6e8f3a231c0ac0821608282ba063e78f9aeadc04cc7e171ac59c01c34e11fad1db8accf27c262c32be8a1ab8aa2c2af36c9f3858402209ac9da92c2caa926ff33308a0eaec6d97385882217dad969d36fef382a27dbfac74e21668872bfa885bf8d5ee21746bb9cf82b617c8d4e1ae6fbb37faf89a1ee87a3176ad711f8b22beeaad5bf7c0e214a6fbbb0f8469ba8cb9a2c095eeba86ab736faab5a19cafea19ad3dbecc352049a2e50e1c32e1db8385be2c7629546f8736e878e92e6a13a848e89892cac62aaa24937bcafa2368dedbe0e51663469872eea516baa633b07481de0135cbb281abcea61908d41ec86e41e50d38ce90d142cca3e2908b722dd90b172ddcba72d8ae1bdbe03a1efa0058f9c7128f96f5f3eb860dbd3c3562c9a7e1bcdccd61636f338d384d5732dcca134683fa0f884dbcadba62849bc9bc3c02a0068151836e17a7e6a0da199a0a585ee17a7e986627f2617b19d865e85e60c700a801a0525fbf831807201e9fbd831df9a01da0c5350cd3235086bdbc0c2a20b9460f34a860d3e9c16e8fe82123bb8fa5bb3cc72134400b142800a162493faf19faa24f6ec70d98d5a2e18475ba8c76296a6acb1d8aac9972cb0a9726e9f2c9a3b6013812624f6e9b02789c5ba2c0c2adc6e6f1018465596cbb28faa0ee0ad8882596841db94c35211e821e119688f04f8b262f188a2ade9b4224f82f28ed81cea234d0316f8d013afc2a22938d2a0b98ebe35e601b0b9a01a2276e4f1a6a235b91c02e00e82395e8cb922e58b9e5e86bb32bfabb1b8ecafea1a630f120a30db8deb6eb8cec020996e2f914a3e9409cc6e24581124098895b84e2c69256c3f0f783d60308082b0f6e0f2918a3a0c56e072c682feb81684f2eb81b2a13aa89b82c6aabb16dff02b8056093810971acc663279c69b7ec582b75c3be0526dbb06185b1b6de64a8fa6d9f9ad82de41b8f521076d7f030814eb5ec01a08e6b570408a1e78c492bad5ac360d88475) (packedGroup 6 0x48692223a6a09a4878f4a4824b4f897aa2e4a283f62d3ad3e4568f420fda6021e2928645da72282692752d3e25ea8b928a2f693fa3a6a09ac6e93fe6938b4e4fa528b4f18b9ea19a75e4a253c745cac86488525b11e834e97e47371cdaa61470cbb69258f52453a5092a4cd920c24a574b392da2a4925a29591e12d3cba22558b4d3d2ed3e456a49e21d8026012804200dad6a2eba4260fe920d295c026012804200d8f4a3a58e9a29591c272eac56c6e93ce4f493c6825c80ec325cbb4738bb672e51c30dba09a470523f80fb1628114a573d28e968258b0a295b192bbda33e120923d825ce963a68bb2255b1e20fd8bda72eb1ba82593ea2d393fd825c9562f6ad3e456ad924ba5cbb21d91d2473880e36ea8ca91f83fa4714a57c6493ea2ec88862954f4b3a58f49410c8860e04f4b8268f4aad893d13d2e09a45f8bb20fd88769c88f3e3d2a4da410ad3e0e09d4674882b64c591d23a6b1b94c5c78e03fa7b1470da4ec6491c1496ca924b38e96ad893bd2a4d2d24b392da4be8afa90291e20fd8a924c48afa3f190a64038a0e423904ab3e81fa4248f420fda722c49909640ba2de2369cbabb19186b3a8afa825a6a2be3878a1e393164d0925a46b847a0455cbb48a8afa9998fc52a4cfc6423a4da385880e39c8a9272e640b4b592da4be8a0e47883f62e78afa30290923d0842a066a40a4c2b062a0b8bc64ba720b07689c9c81eb062186cab2f1aca9c80ca3e21e8b1a4f071ff3a393f5c7ecd62a9887369cf71f70b39031c7cc4828cf71ef748aaea83b6ec720eaec59e5ce52927a795c7ac87621e8b1e24e71e708e8475afbc1aeafb70572baa86db52f056b5271e33858e0a4ff71df3d290420e071db94b8f4e9e2a246486509b2c3b126426aac99b9c3ea949a6e5c75ce26c7071d343d8dba2c3913dc73c48e02f71cba988d62446a49ebed71c72c68a75c70cbf2103a62dc46cafe0adb119c6fcafec4671bb2eeaca9c6dcd4ec60cb1ac60714fc539fd5b00cbf20d9adbd4ecea2e4ec634f2dd8b6a2b84d233338c7e33ea34eb194d1f7aa9ece16f9ef1248ec022484c1f3478c1e34871b32c3878263370c3c30841dc1dcbca94c67c33fd8fa93bcccce3bc62e78b98b269f0697f322a97dbb7c5ca84c6d7b5bc96f622196fdaf5c016b5e672f05caedeadc49e72368886255b0769cb89e5aead04226b65670cb876eaeaa566af568cba118d62a3266130c0a611937ce16a26a4deaf571afa3d8a8aa1071ab2c1a799c69cb8227d6aa7aa985aa312864127cc4662e089f1b54c8160cba5cab548f258d0d0021d9a341c68c2cac41719f252894222aa3b5923e48e9458149c2bc2ca2eab0adc66c2cac657123360b121c65cdba1de927dc64c78e980718f0ada281c62cb8227067c70cb8dbe9cda7c634b65030cb85f6940718737286361ce716bc5aab6d8b1c1b2adba2c610771830c08a7d926cc022a3a499c5fc3ea90d717b0d3884211a6b63203ab61c5dc78ec4c64672c2a465c5ccad627b716faedaae5aefcbf64a362e31e3a2e18e0e382aef716b8b1a7210f8c3e21ff716705cac39c57c18abb470bf25e89f5b93cbce8a76c7734eae4d7ffcb5e3395fcf7ff85527f36be31d5abe1a41c082a416a9305ca22d961c762948c32e9e2a4c7948a5bd8f6c13a12463bf3d0a7218ecc09e23162e30fa8af6aa446832f18681106c042012841a98b616f0b4a2e181ec9a2b1859972ec9add660c80685b58cf0fa83269614ed70faa51d143c50e2839995143d98a2819981060c46206082ebb0e823d016d8ce0169fd5043c0968f6405b81e82ea16db14280fa01e323a35284ca9fe14c856276ba0467fb8c9e02ca0422469c6a42e90c68df8ed614386ca80486927e3837a016810d81ec2ea63385b67f5a03e15da35132dcc9a32d601b8df84a13bccca227782123468ff63bc4ebf025a3be9314ea3129816e02b8ea131eca4e31e82a23af8cf2806510b1ee8649407cb1a94c42eb6339fd60ba853215e856276ba0467fb8c9e2458c7a32dec7612842eb6339fd6c5080928018c7a21b8cd612985b613bae7a193a046814b15e7e38a4e01da07a807868680482a234ab16623fa3b2405901e3eb907e3c5910a70b860e32d82ea35eb0be62a716734a82a201d8a4e31e886ec58a3b2405901e3eb907e3c5910a70b860e32d82ea35eb0be6407163243a041c57ee7a81485b6024a04613b869e377a01d8ecc0768ec715b02c8c9e152850dc55c0c60e98149c54c02a0785c2f0a89c2d900c1729007143c509e99c53d8ce812714b16083b61ed6133021a131c51c99e820c25a546607b377a05180be08280ba079c50e04a170a00550dd4363599451c4fc5b607b634336faf12184458f1638c7e8d08d01c4ec4860466f130cbaf11c4dc47a93bae523c8804dc4cc2ce9786453136861a1e687f21ac8dfa91443770dd895dc4bc482930712b0c0a3e9a71c32ea7169ef2068e75133cc82226a9ee13340f72c5815903bc0f603b6bbb028abb9)) (q (packedGroup 6 0xfe804a478928610d8c560108c3200db1ba366b13a08d8a564e993964658d620819f86282a09a4e24a57c4eb1ba29594aa466b00e358a43a460a46a461a69e4674a57c4eb1ba2c88a5690e8bb66b7a09a4f2933e3589d5e91a9a4d295e09a081802601081e64f38a0a06c9e8128fc61a74a85a9184d1c64fd404b4b38e9a4a18e260fe92da21f8a3e3a392fa2bf804a2b3931236e881a3d986120f98b362d283ea2e2a75aa9c91a245c8bce4ec46134b683fa3a392fa4c4881a2bfa6a645f92864b683fa3a392fa01293123d9a7322068afe9a9aa3e1848a561868436046848e1e7a59ea8b93b230290923d0a2de4b591aa46b9212c11929d46bea16971afd946ad206c119299295d1ee46191ae4cf92964eca59e06e9d6e4d046130fe92da4c4881a2bfa6a6a8f8f661848afe4a1861a478917e46a92d62e793b272e879e967b0ce4ba9246650a86d012d2fa21d804a4cc922237daa824fa82b60b28bca29d8b1a474404b2068cf636e8afe3898026012804200d8a562f292a61dea6a2910920d295cdba3998d4e37a877a4a9486b9a7b2024cbb00e4f746134aba7324c443fb29583fa21a936e3a683fa29592d247c91b24dc86124d9b1764d8461329583fa4b4886a4db8e964de91f246c8b0e21da0ee353913e29583fa4b491b21e393610fed31e48a804200d83fa93093be99143fb4b68a5648a92d24c283fa3a5840e4eda33e54743fb0c7840e4ed848211591be0fe8e32303b1c10fec3fa47391ae474aab21d98816c0743fb21d878e48083fa8cd935a748a0ee36f974d0fec78e2c38876009804a010803618491eac5d913e0fe9341184cdbaa478816b5186124575203009803646693524ff8816c7a814e71093b946fc40e4ed887646f93a64ce920236f876e9739396748974e83b530b48a804200d930a20da5a2a2d93bf12082394c2d22a2fcaeea2c492d248a840e4ed951d4b4d22a2fc834e4b4930a4c78b229e8aee94c7c86a4be530b48aa6764b4d22a21a8a564db8e96295834e2fc8b22b6f847e3158c424de8dda3a69372c6e9366305a4fa200b0c9487c74a9df520b36f832e41c51e794c86aa29d516f21d8026012830abbc8a7d278c2cead1486b48a92862fd921e21a8e9e26acbcac75486b21ab1c237eb1d64c2aa5a4ba486b4879f964b3887e28fad224828b8e48792da21a92d636e8afe4b68026012804200d8fc6423904a26a92ae99181fab3e89e2479920d278ea0227891aa4bab0ae4a949e32c992d126ad2da2bf8fc6429900e447486b21f8a3eb488e422bf886a45b93ea4f492222558a063f1908e4249096412903a8b790aa958a6b64ccaa024d68dbe1d9af3aa4f8df235591d22c99d464ef89ae26a89e206ea389482d21e2bf8bf62fc92da8fb920a4fa93d23f19092425a2de9588bd2488a6b64ccaa02bba935a0d3a93e474520b8fb921e4b68dba2bf8bf62fc8026012804200d8bd24c7a432482920e3f1909642a91e6bba91ee0d3a2f2ab791a1479ea02479877a91064334ba90f2424a2de9ad9096958a432a8092a590ccbf2bba831e0d3a43246a531f2bf8bf24e292024e58fc642490968b7a5629ad931ea80aeea0c7834e90c91bd8fbd21e2fd887e28fad223a7551f547a3374eb93ea4ff9222c5d91d1547cc4e3158c4230c9cea4b391aabee92ad458d162ad6521f3a38e32c708b8e2bf8876300909642aa562547a6968cdac02480921e47ba3eec23af3a468b1b6479633738cb1c22e38afe300a696547909642a8e8e009804a0108036480921e47ba336483551f38ca9125478e8eb21a66646a92eab2a92d5999ce8eb00ac869998836103804200da8ca38cb1c22fd89862f48b8e2bf8c0242590aa21daf3a3538a7e0ada2c646ab02a45f666720d840e010803699991adb21d51e38cb1c22e38afe300909695890aa21d92eab0092ae8fbe25a8fb8385b00cab6951551f38cb1c22e38afe300909695890928b78e8e9a5951ea4fa6064d4551f20d840e0108036547a8cb99991bd547ce32c708b8e2bf8c0242590aa3a3a676473951e46b667720d840e0108036999c34ec0ab1e590cc2cea4f9d3e4ce513f36e913e43d47373588dba1cd90f54edcbe621f8a3e2f093b5902c3ea110625f1d8b01aab25cbb46aaa2e4b453c704fa2e94afc0ea37b528b0ad9d1d4a1ca564af52770b3aac948bc2b68b1521b2e7a675472c2b635391c1471cd624f74f4b3858822a9c4b4f4718d624734a5729592ce4b68b4e3d2921945dcd629e54f4b2c98b1e2c591763d2934e49391ca94893dd45dc026012804200d9176468920e47aaea22e491124878e8e488517743c90924298f42403b12646ba78a4d04b4f2d391764868b1646a922e43c90923d0a78a4ba522f2fd8026012804200d91a24838b92c76a86645292223a3a90e487521b21d887a24e51773d291763a5917637483f6472921a2c593de944b1fd486c78eb00a43248b5177c7a93fac6491c93d2f1ea4864b4f28f887a2c9a25ea8b93c24a28b4e) (packedGroup 6 0x3e69a82bcd8186857533f69393d251291ce8889f224cfa21d512d44a7cd9d867cb9f32326854e24690ad512c25a79c9e7679b8cce154ac614f4d3d251254c75318dde7769eba839a0f2096891a2689519531deb68389dd283a825a26893eb512952a4f4d502c6594c5473c5324378a9b2a69e31459c9a2b9da1be787a1b682f8ba3246ac5d21cdefa87089a286c444711680d2213884a0a19ca212284924f28c0e2c893f6b7c880207e91663a6934e1d287061c3879e1e883be5d3ac3ab14960200f81720618dfa8bd89ce31888c64fa8bf621c88623fe9002090a4da42aa89a111aee260e9c265f5b00e6bb44474738de62578cc2111988121cedc62e8978621c9bdd2e8d3d22e853eb693a89a45a900e21893626ab534f0d593ea17b934e5d3ac5258090de1f5873d4d3d1720d593f64d3adf22b58dd61c8a8ce27b897abb482320f680320c58c5e549c4ea1ac53eb0d593cab7c85e290093ea2b58722a3389ee8f88b7e2e087f94fad3f6b7c974eb6aac5227396028bd88c61f58c92158873d459c45a0a184923a6845a0a1adf2728848a12493caa5c8d4e034884e2c8880207e992e2618da21e795262ec93ea5f991666f757e72ec93ba623a5ea62253eb2ec88724f499262bc8dbabde878a5f993ea416a4daa11997217897e95f9d7e617897f5649cbb2454a40a65c8f5a09085e28b78ffa4fa88621e299254f4cbb2261916745993d121cd9366eb987e54583ea06c8a1e21c59372ec993a4fa905a64d8242178a40a5fe593b4ee988164dd05a41b8242403a40a218878a5fb55272e894565e1979a5f296de2878886178a19e1e296c92e8d6fe549ae162e8905a64d552726195265a5a822b74905964dd3ea5bc592f1168286b7c9ca212284924f2a9723038b2220081fa64b9939034c2861168492303848a2c89ca23a1974e034592f3a5a29e693994264b85e265cb0ca664592f64db0ca64b59436509bee6ed8b0665159432ea9942c329bf22bc9947330878a8c85943459986d64edca21168286b7c8492303848a4f2a9728a796f54f2cb264f2574f2fa8b728fd564b2699d61580c9ee06093a5034c2860609ca23a093a60a1845a27b8b7203451cf580974e473a21e889a1365929e71473d1ce796a156849816a17087dd5d3deca7c89f2e761964b2468cb5473c9a64739dfe857825a4145603884a1627cd91ce88a551f2689d654ffc2860359a82b03818a4e989ed4feca1e876534b4d2a8014fdc03601082314facaee97953df1c2870e8d35167689a84645691668b7a44e11084460fa8a8e5dc977a4c28d625db8a52238a8ad4f4d87e61e8b4e97a53cf287a9cd4f2e992929897abb453bf2c9af954eec3eaae053b72d689ed4ecc912c5153a72fa8abe27a8b894e7cbea1c78b7227b539706182314e2d0aa958a7654deca1e79453537ba93527bc5373193a0da4db86f61ea536f9eba9f67e6866e7f253676ea88866f653636f099066ef9b9a1dfaab94d6eb0a6ef53532669ee54d3c02e00e8231034c0d225e8231034c0d20368c122fa8e862b853433289c6d4cfccceb184f878a4883d1f7ccdab248f8616247db1f787d94cec0ba0598ef14ccc71aab4532f0ab830d4c7c40ea7c530b358afd9226c916226481f9e1881d409c06240952fb288a84d481cbce48151eb2e991e9278caea27843872c38385133c07a13352eb2bdb11d4b6cb12a6152d71d6aab54b4c296b7e4d0331f8d014abcb96c1551cf17091cd227cc8222752a71999c2d4a7caf6653529b25da9914a5c086af751c738d91c502fce4202f4193064af714a4dd7201252874378c3a8f852472f3a65d48af0da8de401321b8011488cbca8b552132c39c01481ea3e9e352032bc964947cc75abc451ef2eba875138c79a13851eb2bcab15478cbc6a17491f2c1891d474cb0ea4d51cf335a345050c14225251c7372a07540ad02a65151bf2f1b05946ccbbabd051af2f2af1520ac81a20a489f01e889d46aca22b8d51a306c8bae3d0a49e9c8841e2d282b6b8b519b0faaf61460c34e843821545fc07ea6c517338da95d3d9e3e60f187b53c4c09a1a784ed3b8c1c23b8b011070c06a26882520704f0f82e854a8214e472f19939302ed423024c5781c89a68194c4f31fac6530ccb2604d83d1302c46e10285a12d3d87a35898712cde5a22b7a545295d7425809a861eb83120b29fad21ace464248f424238fe60fda52aaa2a722019819e06b886a33587cabc082a2bd78f0d21accfe43390d63e68f12162af021f246139909a850feeb4e18ea01508dcbaa06a82da108404b30c8c423158c4e0129cea0fe91e208d92864b3b0f2184afc64c446134b3a43a4ab42370128c4e3158c4230c9cea4b383fa01291e208d861221a8e968cd929291a878e2d3486b0fe91e22ed804a08d86120fa8876748a0ee0ad8d4e109a46a3d190aa958b1123a591d1184c436c73939d08dc3fa01291e24a1887608d939e4fda43a4d3886a4fe881a91a898a3538612c60932d08dd2da))) (q (q (packedGroup 6 0x35ab0d1b6c20e214874e2b98f3648493521148e1a38c8e2a2e18b7e2dd8b5e2fb86de1b68e7e03684526b68ff20ebab0e84053532008b8611a834e4d446d785986d684053531eba01d484ce329e14f371dc820e38c921259f985a37e8af23cd5213214874e38c8e2a18f88023868b86484846a0d383121eb8da2c20a165484c20e38c8dfa48493428ca9a054d0ce3268052131d38e3211f8312484975e58682ca1eb9fad484c3120838e1a38c8d76a9095520b7ab1d2b9caba2e188024d0846a38c820e38a863e214874e4848dfa3048ae65d8a32a5d74ae72b9909e680534338c820e38a863e1dc88521d392122b98dfa59f8f3661652132c687ae85986de1b68ff35baa65a56c485338c99d11dcce326b345fb2ed8dfa2d78f4292784269e08e51083c20e386981e214877238c820e17e883e1e888024d08e1a57383ea3fc45fb214820e4d08e323868e2a2d7981e68283ea202a03ac039a6617e95ce3fcc2ca48448530838e1a6078e32682880a3a0877a85f47730838e1a214981e38698be1dc93622028f673a0a17d214ce323869a0a3d98ff21d28e1a20288523fe824294695cd3d9ce323869a0a1ea835637493423fc874a37e8b762fb880a2148ffa3f9a27e17c8e821d18f6680e4ff30838e1a60745fb0f183ae6b6420f2e19352083836620e847617e8bf69a38e32083883a2e1836611d85fa37493423868e2a2d78ff21e887421cea29abaf801ebe9939e2c6ab9a634539f36885624db4ff33748e2a3868e323fc87421ce80d614aa29abaf8c2600784faa72936d3fcc74a9a14fef1e8a3e53f6cffe21745fb3868e9669b420f4d4934238c8e1a37e820e20085fa3fc9a0a69ba5a611f8fee573a5623f6aa3a2a2a5013fcce3238693424d485fa3fc847a682abe25734ff34d08b9e2fd8e323869352083880217e874e1168e2a18f8dfa1269a0a52c83f617da5a68599f663fc83be3d3a66e781420f38c8e2a18f9362386820d17ece1a67b420f66099ed014c74e7daa1667eb85fa0c2805202380827b89e0e059824e02b820d4d4d3524d8ce1a38c9a094d4ce3238a8b86a4e863e4d08e1a4d4a01217d93623a084694d8c31e0d3960a1dda6614d4ce3238a8b86a4e863e3868b5e80485f66cf8e8211a8aba305534f3f98ff94d0ce1a5c1533f155a0894ceec82a1051cf17da1652e8cba25929d69459cc7ebcc8cfd3f8c79e0f64f9b1bd86493bbc9a674c4d1b7509d1a3779d512e8c99e547457f021857eb75427f09fae812abcabe2aa89491e5cc7214f8c9e331460723f8159135ca3a291b0d10dedc9a0de9c39111caaa2ab444322587ee28a42130949339060cca2b348b3a34640d3277803fb348f8e3bb8211003c45a0a19ca2b7c848a1248b2230393ca034884a21383561b1800e16d85ee9008e9a1e8a7de00f934e368ae7e186a3e206083dabb48572062b1721cf418316daaeab08403f16da4020a18492122aeaa0ea8442bad9a82061ac21003c45a034884a1ee8286122884e0d59ca212493ca3038b224fdadf22008446b788e9a00f8ba20588006003a7debb49a8208cac3abaa803203689765d383ae0c0939e36c8dca3178c62110866e1358d4ea0c8181135edf2baa84420ad884a1ee884e20081fa1e594c6135877a3e644d71358f6a3eb860677797de63193ba5a8466f8daae0a94c4443178aeb6161403f11680d221382861228356728849221287ba111ade228e93ca3038b22b7c88023a6866e3538ba29f7a832baa83ae0c0ae8600f8b7e5d393fe36c8d32b8683aa060c586b7caeaa0ad81fa06084426ab9aaa6318fe252f44434d88f9a1104fe328791cd3e6c77e62a44434d4916686789a686a41832178ffa3ff9002090a4da3d090aa0608f9a11097293e6e6be9028e7262544435f596961de895eb7741833ffa49e3d08ffa9368242a109a4e2eb8e522d2a6be110969900fcba29f78d4e4fd8bea200ac3a06096021f6803e2408dfa32285da65c995e2178ffe9278e522ed8bae5b54ba3b7c8172b0e896a079466f0a1845a1248e9a034884e1228356728884a1ee8446b7893ca303836e8faa0ee99c82b60ea83ae19b8172af1896ab0e466f9f7884a1ee884eb7c88ca8da8c6219b87971e59ef67ba9d767aa9eee21ccc9a0178556246ab6a88c479721c879682d9dc682e91662469ac521cde2686ea1b221c891a82047971e59e227879e1678689a23339ac6330ac611e5c8021e5916609693e91e5e1aa86ba1a6326855671bac5a348a10a3da8d52359871a3eb860b182a16919bc84a1ee884e20081fa5318ba2377866e4cf806a1358f6a3e68796473a21a8859e5e4d0af3684aa94e856479719b806a1358f7e3b18f763f88dde50d854e09693d21e5543779989a2b459e694f4d4364ee945d4cfc66e3779d827c99f2a153ac6634893423da8d527b18fae182871a7b74ba34cf93d22e89f367619f2e326854eb19891aada4ba3268a22a79ca2261538ba14f4d1ce8889e627c8a21eb1693423daa12e) (packedGroup 6 0xbd8558f16aaa0616984162e24ee31718ee154ac78a5a9551f34785c2171a09d531cbcabc9545f1e9b0e1512cdb23a254372eda8394c7c8364c753ff1a5ae554fdc18608e53eb4fa958e56453eb56397594f4eca243a53cb68f881a60353bb31c855688c4fb315280563ec539f09eab7118bc62e352536368898ba68199ea69895ca5c0875e94853530169ea280385ba7f953432f19c054cfc70a2b84c573159e9d484cd9694f51cf0fd8bb66fea73d43ecb12ae450e3bdba011408e9b2005ab713fcc016a404f67b80a73d1dcc7727794f3714587413c6c2de0b2963538ac01aa2c4bfb0d589238e087450ddee529f640532fe89223c683f6014837638a8f662c685fa4248e963cd4f673868dfa3a58ff138acbb638a8e1a2d7a61eb4e914a3d3a4960ad861268743772fe89223c683f62ed805237e837643890223d98425438c3762fe89223c6805238a8e1a2d78bb6987ad3a4528f4e98fa49658d82b61b743773a58375431e4161d143770148bfa2488f1a0fd95de9449ab62ed8dfa2d79aba3cda45e424909617e90aa40ba5622c59aaa3cb98c617a849a52fa0463778375408c2ca99096393fcedc63fca7ba6ae4ff33fc8af28cb4ff39909bd5367cd9eb524fef12b8c8e8d9a7e23174f673d4914e9874f374c89ab93c6c9222fe8bb60148e2a3868e3237e8b5e6a58d66394914a4518f4e903906a42aa6b66d58f1a6158f369909b593cdce326a58e2a3868b5e1b782b63cd847ea3e96113cdce322e1a93a3a09af29fca25a5844f1b6a58bb6c6c83ea584a6d61844db72bf8d66c1ba9ad367c3ae83647571d591cd2fec0525bb42d30b497790ddcb022fe80fe28983752b9c02e00783d6bb683cd295cfee1d149230148e1a68948532e7abe51d3c92208344cf0078151083cb9e43e4053386805208399c9127c78e57c420f0148e322e1820e133849e3a0a7f211f96e267199b266b86db201874d127c4ce08380523a586da12797fd1d3c76699f449f3868dfa0faa43a6a2a45e43c9b3612790911b6c20e014970e5c9a9d259d44cf0838e3201495d61eb8f66133880666c44cf01499ae083cb86083a93a20e8dd238c80523868e2a2d784ce11f86da18499c666cb06267044cf2e1820ea4e836620e874d083c20e01496e1083c4ce2ed820e1b1805237e88523d08fea927afeea438e52295836e94aaa8a183c2a20198f1a1834a572eda49ea438a5655d98321e3a4eab229835295cbb6927a90e02faef6123ac8a57a4853014909243c8e9667144cf38c805266c420f38c8052083449f2c685f9083ef1a5ff405313380520838e1a38a8dfa2d7877a2628d662168ffe927a61a2e98bb63d9849e0eb83c66b68a55127ce1a08380521de8f6637e885a3ffa49e9868bae2ed8ba63598e4e40090aa2628e2a1eb87b614c849e20e9671127cd661de8de6319a1d68748d9eb868cce3268c86830a1c6127886e2279016408907e4318db63318b067f747734cfa1151b8e5f20f444cf0148e8280e40530838b8601486e2a4e84ce38c80be59fab0a21444cf1b8820e02f820e2ed8e321dc82b62e180521b8a93a1338dfa2b98d77359a61a452914690390aaa3e4ae755e8d6647047732e180521b8a93a1339f8e1dc82ca38c957220295b11dccb8601486e2a4e820e02f96711b8c0521b884ce0d988022e1874f11d8e969a346e31338e9612346df2c49ad9133c05237488020838e1a38c8e2a37e8b5e13386da1b78d661848da27f286e21d2877229598162ed847e990874e6e04a575a3847e91797c11dcce3237e8ba68ca82de1dc88533a596911dcc47e5d8874fb79a61d1b9d66e11f96c11b8c77a86546df0838d662028e3238a88020148dd213386da3868b5e1848da27f293420b796e91b6c356baf83ae1ce44cf08380be01484ce2e1a93a0838e3259f8bb62e1a93a38c8dfa986914a94b90f23a5985d133cb86014a93a3868e3238a8b5e20284cebaf8612368aac281446132c69ad9133c80a2e18052a4e835637488023868b762d78bee1ce87461e884ce8148da22c6a3e5133cd4eab0aaa22c68f8a94c4053200820e3868e3238a8b8637e8b5e18f8772014998213386129fc967a359a45eb4e91c2613984a0ad8b226b646131eb95d680744cf38c820e38a863e20080526608dfa1b6861213386dd184c6e235986120b791c1184c6126cc44cf3868e320838e2a38b8b5e2928b1a6b683ae0ea877a3599e0e865a406b86a18282ba18a863891615590e213346db38c86da3868e320838e2a18f880201499822d786e62c49ada0ad8d6647096e51b9d5d61eb8da22958d7686546e35d1a32a5d046df5b995aea9299e91b6c47e9e146d70d3847e11a40533cd8ae6214877238c8e2a18f88023868b862d792121b5847689c834eae49ada1eb874e85984aa0ad8a6e014886e86046d708388521d38ae63cd92124d48e3238a863e3868b5e1b685021b886e61b59ada0eb8ff11b6c8521d38ae648493521148e3238a863e2dd8bee1b6a0fa)) (q (packedGroup 6 0xac1825d0fbcbb60b28d7503bc78e2c3913e3578d5236e8bb621981ae3ff90026fc8f4292790aa958842a107a81ab7383ee0fc82c633a8c9a03b56a71e7a691458c406af6510311ead8a2acafa21e8813a0d5a4ee3c882ee085ae42013871a039c21e03947c720d9161180c60231a87c5426da6a92b98153f5ddfe69a47c735ea01a44042bb36f832e2ed878e0fd8e0a96a88064268fd63fe8ffe40082c60ae86023f48fe63d0a49e42aa5621bc87c6aa2a73e395a73634b80b205a8d5e33596a5785f12e6985dffc649a01776d3622b85d7310d848a02f5d6b25d8ce5759c016c3e5d636b489ed46ac1b246a5ad32df8b821fc5a339278f42c454cf70fdb045302cc0a016486b75c86c66b49d660db8cf675a9d6220e8dd268c94aa2e79dda21a9a65761c1ae0825d7333d99e61b69a1d3c7c7c61f08cd63c7af01759da4233d9ad27589d660d59d723a39dfe1e79e1660586c60db8b9e2029d8643c908e4248fe6927860e6995e170fd8b9e6f6995e9ee90f235390923d09c2e10a842652a819a0ad93c61b0a3662725dff6709ddbac29a6575cdd661b1836e2e79d6a75c864e17994aa6879b66622886b43c8e0a9ee9092357a49e21a8e556d9c3f62e7880a6d95d873cf8f4209090929265d732fd8da2179849275be5de8145d6b3a39d61759d9e67588e8e1b6987293f9bd9758cb9e69aa8666875d47030a7a970bc3f6bd85ad35718f32429900e9bf9a1d33dccf65bf5a5311ea4c133dccf66805a3311ea7f22e18e8933ddad26909a3233d83562e79d466879c2e1e7861a6059a66103a4c2991882e95b90f211ea5b698e8dd642490a652a90de3d0a49e403a45265a961a2858dae6945c2fbf19c2e69a5d473a39a1e6059a6aa808afe43c8dba67090961de90aa37a9ceb3538f9133dda1e33d99e66999322728c7669a04cf72f38e8e8a88d4e6799a6a6b28cf62bfaf396ced9e6a479a656b2c8166795a336b49a426b29a1e68cafc671b5a336879a32186879e9a78bce0d583ea2e7a2a23538afe43c908e425824242aa44a37a878a69a98b6206a4f6b7481fa7089a526ce85ea52a5a333a399c268c9a696b2da1e6b299e571bda6ac3c9a6570bda6637fa6426705ad35bf9a0271b8bf670b9ca220b9ad1728cbf61239a1e60580be6995c2f71b8bf670ba4c29a3a64570bd5c66908bce3a3a2a23538f3242590aa7289c2e3ba9a6970bdc2e6235ca37289bdd72ec2ca1dd9fb1728da1e3ba981571bd5c66799c6e5bf41cf073a72971bcf32429900e68787622195c430ada46557bc8161d895ed70bcdbab2355ef2c095ed6fec1ae10755ef6fe88622cc95ed03be80203b832a8a95c0338286ed183c3f6bfb8bb69cfa496aa2a4b21835bfb933876292d5bf339b878e9aa91696fbc85a487a49519bd1e619b598b87da0ce1719f05653c55678357a314f9de1595c1921f655eb1ca872e8e051e78da91e519bebb619bae566ff559f2c8847e0d383d1551cbbe70153630368abe2e293a6b8f4f1b190a0d90b4c5ea6f59bee1798226a8982d270889f63a3ab7ebb18b5aa81880220d82923c6ac226534f1b40a87b613c84eeaee96563c6adc68654f1b218900a94b97a24d842d30a48226a899c22adf89f68aa88022d68b7ea819546657ac2213c84eeaee809a56782d25c5a2ca57742d33c682d25555547551ac2213cac7d567de8a7f185c27e85547626959e6548862402a52e5519df265c95ea568998a041b1a157ad5ea93a95a5551d5465b696d65b48b029385bef11e9bd55e8d7a2300551f2c0a76d347d51e84f8d1e16ea0bd6f5c22627d89fa2e0aaf16edc04a2faa62d6cdcb621fe5adf2c683b6be05adb34c8dd9106c04a6a58bea08984196b3c01600a81f16b1c0b2327ab416aecab22ad8cad21ec7fa2e0887a8e65ab738987f96a5c87e21e599b189a395663ce26ae9598705e85ad350ce2618a8d823508d49143c50e666998e286998521ec87a27f80496a1c3ea0c9a4c6a2859932dfac529dd598328eb0f5653d95a65496ce56688524a3594700880460c559430b78baa8b4a6b564ef0da4d55937c3692a9617cb1a617592fc0b99c1649c5a2b50818e11958c725aac51617cbca9bdb16ec1d584f2f28a81612f16e94c583300e801e07857f72b18ac21ce463b18f863a312803a16b57eb1e082ca2c3b0c15f9cc26a2957df5f79fce7fa57df5f7a02a14d9fe15f7c53e1519fd15f0de0a14f854a768575b03e95595d3e416b3f465b807a012194865a195a0527f5ae0a7e3570f1faab2a1fd534f8079fd619a9f8d4a9cafea6b4f8f2f2a2a13aec3528c54eb318a8d491bbc806969934ebfa44a336fa43e1dba7360ae8d2e02b8eb23ae8eb63e392a612886ed5a9cc9ea00567b31ba8013c7ccfe3b18f1d592c8ca29f561b2e7af62217affe0f9961958ece8e2124cd33818cd239556372d2aa5d586c1faa0256030f683ce0d38491559cbb655955f32e98dfe1e38dba358a7b6a9855eb2178ffa402a4da94bb1ad40dd036) (packedGroup 6 0x200885a3ff900292790aa3948de6381a186840a1927839f6a15281832778181902e3965758e9690382b6902a4232ed885a8fd8ffa3ff8d669368f42a1184260fa983d271eb76271640f8e595d63a5a3ea353a3f6902dfae4f28b06574982263399cd8fdc85a3fe8ffe4008242936943642aa846257a9e687463972ee8b12a6e916e8e58482103882e9918682248c922396ce2a86a8e5a08e49232ee8be6748a3ea24888b6a72ae860e363972ee8b12a6e916e122a3968a48b861a063971228b122eea9ba45b8be628ea3da8fdab9643e91725f384120d790c657aa15e375a395431c3e237590c58fdc2b63a58d4e29b94363ff915a53388028fbc85aa11a7158f6cb122eea9ba45b8be628e9d228fa86de39188b6a72ae863728d3a0e389228ee95ea8e5c73e8dec5ea1ed438f10589720e354cf2ee8b1227289c2add9ad218c8309248cbba2c48be628ea3ea1b78e463728d3a8ee89211d5d42253994ce1d594f53f8c3563f858f3206877ac65a26ec5f82b64008a8e8fa90aa63c58271d9877a609634f1de99cd8d1c7661de99ad8cac76652554bb1d9877a52e62838caad3d505d41653e5aa36a89b7a7e29861869d0aaaabac46379582b0fbab7a94e91ca0ad8d4e60aa1a68a055671deb1a93d7cf5e89a981d0fbc78e35983ee0b28b4a50d9566446895d8cdc2b6bd189ad8cbcd965f3632b936ac498c5c626a0362f30c18e458b5ca3aade8e4623eaea58b4e1263ff62cb2ed83ea206a46a37f8d4e8fa82b690862c70bca5890ffcbb606e83fec11629b353b0a61094fdb202ac8a3f662932ee8a3a25a95460888412073b0668e661272ed8f42927a126b8b628f4848c5d89fe22699446e3a0386e1894c47a0d3a4ee8e98b1a0c0a6721b8868ea035d6b1669d690b8cbea37582e188ac636295622725cab7a22882f2ba7564b3a388362c6931e824a546b5baa0606185aa00782f286a8c2aba1a99259261b7255a1b51b8c34e11ea4ee1b84a570d58a561ce62230d3847a894621f1eca01d884c2ca1bb61d722889c9632d8ca6e543e38bd83e231761d356082ca60f61c72eea3ea43eab960a9873d870c4868cf61bb86e94a986fcd4e95561bbc5a886986dca02a20477762482ca1dda0662a2504733c81bac2caafa2d1904586cc2fe3915c0353e94ea70094d186bca3a923476337088161d8927d86aee4689c61a750d8f29596c1b2596619f3d0a49e915a7216a6c0ea92946ef20186ee6a6afe985aeb6e8b1b16a85a90920ad8b4a220a49ec248e5185ac1b2adbb16a4248b4640ea23d858cd4e950615f8bda879530cb620f994c149ec2ca1dda01a2a2d27a2a2615b2039a012a2e4ba2168aa22a2a6b9855c786219613f028894184dc8ae29f612f2109ede80e51cbade91ca94e612b6a9a73e6bb59a30128bf212ca84a8e0592f21a99a12bbd92e30549e72bb8a02279528b4a2825d849c2b6107610b2ef89cd7c8df229c2885d28fc79a28f60fb087a0eb121834e93baa26012a0e983cc79abd960eb97c804e0be959d839cbce9d560b72e0a39a339a0b63175f2f7cb86b182fc61a9438732ba397f6166a416b3960bb1668596317804e82dcdd6b3555273639525827e3dabef60870be84e61ab608304eafbd81ddf2a1d0606720698197b7dede67c601b20599e9805c81652560131719e99803cb562735f27205820a7c9885d7fad30e7f9d2920134113ace81117f3c1b2988841d7ecc226c3a5faf205acc57e8df2a1cf5f8f0ad9bf97e1c2b691654d7205880e5354f632068f616fbd15a45a8f424039bed505d416bee94d57d9c9ca27388a6a395f37761abbd7ccc4da74a9f2f9b486ad7cacae2905afdd7c9cffa2d2a579426c8164265f236feabbd7bbc78603eb1057bac80e6825ee72039a057b7c8066835ecbaaa8ae17b1c842085527720595ad296eabe2964af72bd9275426c2ce2bd9099757cb227578356374adaa20eaad57aec47a9c15eb701e91653facaee8a346bb3d08fea1ae49b729389b57aac47e9f2481320483ea761545f0be945d7a8c36620e8dd2755868a1d15e83374883a0d98e8a2e1a93a9a3847579dcb369a39e71755cdd220e9d5579ce54620d8adea2d5e6320d840e1ff41e701faf0e0795163458b0995f0d7c27fb5e5b00b834aa7852df29292dd794e4a2a3d5e170d38bee7858741789c80652646bb92786b9785e912bb18b7677fe4164375bf32de846564bcb6211955c70b7ab49504d41289a94054b9c80656c52df0b7992d426c7629daaac9354e9ea08b804d1aeefee1aea49533ad5c64268cea354848e687981602f8e8e699509b6878cea4264d536878cea3a5909933ad5c63549a1e33a9a623f5eb1243c4ceb3a58e9a2fd8b0e1e392de4b99a6a6998dfebeea8c244faf8667999c23538802785a64618694aa07e80ee65a87ea9839ad23f589ce69081b233a9ee13f5c19a17486b233ac79a33a98b5354cd525714d77089ab7d354da1e1e38d523a5a6866984d533f595c533ac78603e8866)))) (q (q (q (packedGroup 6 0x115c7621d584560fb87ee36e8dfeb68a4b91fbdaa6bbd983d115c7561158d668fd87ee8b2a60255e47ef589880a56047631d883ee673b19266c476312087623918dba2ed87ee91fac8a35995d9391c80e56c47635899a4e57d942606c8d6647342d70918e960b5849e1d88e4621e981e3d7cb0e0faa8da2068d4ec29a51d21edaee6259f8a69347630b5849e0918bba2c4a9ba45b8e9628e848221e8d4e83ba3eaae590fa0ad8e2a59887623914e5b3a59aee54e9a4e706b10a596476369d835a353840e2f98a8a1d8880267b94b269299ca45cb10a06c90c67b68c8e1989eb1391c2d6573487b0b58e9621e4e3f6bb953a69382cac40a8fa06cabf1248cdba1278e4692e8ffe2d2a3bd21ec49e5738b0e69da9fac4099c90b5ce960b5875621e8d4e359a3ea0ada422227f0225ff445711595f521ece960b587568fd887a2c383ee44fb02260f487b3a582d61d5a3f6bdd95710b5c87a2ee892243e8e9609184820b582b62278d6638f880289ca0ee3d788ae2c4ab9610384822ee8b12a6e916e396929a6b489013d7c89e3598bba0b58b12091848238a96623d7a90666e99beab194913d7c89e35995a938fc85a1fb8ffa3d0a4da107a84669381b2534489f0b582b62274a2f45c90c5248c2d60ad84820918e9635394364468f2ac4489221dea7165799fce50349230b582b6353889f50db10d1fbd15a3ffa3ed0b5c40e12082462ee8e968fa86de3538e3634e8d321fb82d620087f10b5c2d621647ef1d2a56e57542d72ed8ffa3ffa4da3d0a49ea118e526938b4a9c894260fb94d1091ce9609182d61fb849e22782b62488dba980927e2069861248daee59a98ca625489f1fb849e3a582460b5a3eaade91e2353889d127c77a127489f3918ffa400824242a895e28ba9e636e98951fbc2d60918e961d587ee0ada4222278d66b6895f66a9983e2c3b0c5227c89e470982a55ea2ca58947ef3a582d61d582468faab7a353889e8fd93ca2c1913e874af76633b0211d5c77a1e3a716115e2ca55d42d70918b122ee8e9628e848211582b61d587ee38fab9643ea53aa4184063d78366478a1aa8728e4678a9c063fe8dfa248a4daa26874a0b5953938fce9609184560ad87ee3538e3e478deea69d4e3f38f8e453d7c8023918ffa3ffa4da3d0841e9af819aa26a6ce7c89539391c85a89b849d38fcffa3ff90029368f4242aa5629afb112a269669227d1c250d911a3cab112576962655996151fbce962c4824612084560ad87561fb83662eea9ba45b8a3a2278d4eae590fa5f3840686a9c06b7889221ed89c615b8745271cad6372a8d1248e63a1cea8ce3728e3d227d1c250d911a3cab11256c47ef20087ee21ec77a80d47571158ff238a82b612082462c48bbaa6e916e3a587aeae895d6861887a47c8756200889d21ecb1257587ae8618ff238a82b62ee87ee200887a227c2d6783a516a41a84a8ae88a295a8e590b5c25a0b547ef2168ffa3ffa4dab229436a118d666a944570918bba2c4a9ba45b8be628e9d228fa86de391ab7aa6d8d3a34ca80e11583668c187ee1138b8a8eb89ba9b3abbe478ac211fbc3661d180e28e0804e08aa2b9115e3ea2ee86de34ca9b6a728d4eade9d220918e965758456abd8fb628b445757587ae11587ee85f487b5359c011fbdedec749275115e1861208a3a2008456116844e216a3067da95463ffad26b229e0e0959415091c9862fd8a4a248848a092824623fab7a22887ee94e4247248848a2c4916e2eea9ba8a4889e8f6824621e8bba2c48be628eab9643e91725f384120d790c521eca6e53342473fc8e2a1228b1245b8bbaa6ea2922f98a3a57a824621e90fa45c97ce104a15e375a37a871487b2ee8b122f98a3aa72ae8629ba9b623eb20a1c785aa1fe887a2e089c5227c9222278e963d782b647ca06a7eb98953d7d5d61eb889e3a5aaf6248a3ea3538a2e42a884e3d79b465829a8e7eb9cb9248cb1245b8bbaa6ea2921208922adea40a248ab7a0ada53a103889e3a5aba28e5a40d248c4822c4916e2eea9ba8a499a220b892299159a310384822278b1245b8bbaa6ea2923a5aba266882b68e5a40e86a90f9903e9b61fc639720091f3575aaf6216927e6bb966a47c9b45668d5d6ae8889e3a5aaf61038b122eea9ba45b8be6748a3ea391a80e22d8d4ea72ae86bac838ea12804e8c180da11d88028c78a2d593cb0eb544a2fb238dea2c1964d227cb1245b8bbaa6ea2922618bf629299a223fab7a228a53a8e5848a09287efa8c902a1edae0a82ba1868608a2e1fb889d8e5cb1245b8bbaa6ea292668ab7a120a396902c82e396a6458e5cb1245b8bbaa6ea292668a40eade62931a08b86103a29212259a38e5a40a668a40f0ad84822c48e962eea40e200a1aa43e830a29bab76272640f5758bb62168ffa3ffa4da3d0a49ea11a6be98699cd668e40a103a396575aba21eb8bb62c48bbaa6e916e3a58be628e9d228fa8e46a0388b6353a9caba1aeb20e399a2a12804e8c1ad260368476) (packedGroup 6 0xffc17a598438f1d995ad091c7666a440ef03b838e09182d7ad89a0903bc0ee18583027488bba99c8d86365838ec6e8b120b5874a1d9878a67b83563f8a5164c098beb4aa5960ff88c9127cdd627142d712782d609146170e3824612798f2672460b8ed8949127c38e03b847e607438f09180ee11fa2ca8a0980609180eec6e838e11f8dba2ed8bba99c8d4e91f88027eb8bba99c8d8636583022c48be628e83561e7861a6bf8fe296d90c694580ca8e6438f091a2ca03b847e0e3877a5ff438f09180ee11f8e9636e8dfe92e8bb62278d6690982bf392914d091ce9669d8e9603b847e09198223f69a0d091c0ee870b1ba3a582460af838e1e283561e78bba99c8d963618b120c08fe294598c2b4aa596baa930e0ffc61a2ee8b122f98a3a8e6887a1a0a15e57aaeb90e3d4b62eea672353861a1e786c60db8a4ac43864e1ee8bb63d0a49e50d8e522d2842a06a8fba85942bf3a5a34e03ba1c23a594b667382be35b436b88e96610afd00242a8ffe9278fc23d080ee09183561b187ba2ed847ec6e8e962ee8b122f98a3a67391a2359a61a69394363938de62d28e0238182b60af8c66bd8842a33f9d228fa8612ade819a43388b6bc1a9caba18d3a34ca7de3eb838e295a2d68e08616200a5ee965867a2629dde5fb435f1d999f1091c0ee3a5847e1d599f103bc24603b836a573b1926824247091835e1e3836a3d780ee60742470d7878e03b824612083fe1159a4a9918bba2c494b24a487ee06c8d96484a0ee0c1abc622b9a3aa428a7203f98be1e69d75115e32e82687ed0ffc0ee67b836a0d78bba2c4a9c6400911d0dac0eec14435f03b95cd0b5c81a36eadda49f885a0ad90026e2a3e903bce960b5835e03b836a8b2b192601436b683aef660840ef120836a1e38b0e44f8d4e83bb1922fd92ba4ac949a03b928e0ff88a211599fd0ffcbba2c499fa29c83e317898a50dac78e219878e3ff9002b2290aa95894fa4689a4e0da8d4e8faa53a0adab266dc436b1e3943625782b6972ab7a6dc435f0b58e965748dfe391a89a456ac8a56c42d70918e960b5849e1228b0e1e38bb62ee8b120d78dfe8b2afba44faf8660092264a48d4e200a0ee45c88820da981241197f2943859a1658a3e0f897d90dae3ea0c1917220092924898bba2c48be628ea32e94e887a4f28a725f6435f2ee8b121d599f24c4835e693836a2009afe0ff9976182a50e83b9172166859628f98c20f8ca724f288ae0f88c5d0ffccf20ff83ea608460b3618d962009afe1868bba2c4a50e166859631783e24f28a72630879a14587310f8cb122f98a3a239893a9f888b28ee436b1e3885a0f88ffe68c85e65fe435f8cb8b128bc875667c861a2ee8be628e860a2009afe28b8d86248887a2df8b8663090c629c836a0d793ca07391bd28bc8026bfa32e2c4a2f22ee8be628ea53a45c93ca21e8a7263049232009afe8cb8b128bc861a2ee8be628e8d8621e98c229c93caa2387f121ec61a1e6873214585128e6a15d182e32e186878e1ee8bb62ee8b122f98a3a21683e23ff900248d8f42927a562182ae2e8498e520ad819a3539d3e45c94c28d8831e857adb6375a929182c78e2169002869a56242a8ffe3d083e248c923a1938bba2c48e02381a6be0ada3eaade8d4e620895e29c8cba32ca2a65fb8c22246879a3ad86091d5e43a608449f3a582460b5875621e8b0e1e3913e353a3ea0ada0ee220887637f84822ed8bba2c489221fb88ae12794a6528904629c948a83c9469127c78e2fd849e4a385e22199eee3ff91a262c49231e38dfebe1afba6778456805487b2c3878e44f8d4e8fa82b683b888221d8dfebe1afba120a32e94e87ee4aa99da805a29203f8f3a67847571208e9609182d61d59a4e1e38bba2c4887a991892246787ee30a8d9683b88aeaf18c8e5488a72521879abd9a3e2347948d248c78e115487b67c8bba2c4a9c63d194b606c91a2107911a0ad95e28964757091a32e82687561fbc40e2ee8b122f98a3a186836620b9afe431876338db04d1d5c4828268e96091875620094b60b59afe8a499f22c3878e906832e68f9a5e97288da2848bda3c99d3648247573a582460b5878e2ee8b122169002a7199f10f8c3ea2ed885a90d8ffe4008a8e2a88f4242aa29a37a42d70b595d28b295710b5c4820b595d21d5940a1e2874a37fb0021038bba2f98a3a4a495be46995ae56191a2186882e991a56e1cc8efa07e8dd637285120f88d969acadb608a95c11d5d40a56f8457468b10d0b5d5d20b5874a37fb002826a32e90b840e2ee8b122f98a3a200927664d8456186836636190c50b5cdfec008dba826a32e2ee8b122f98a3a92e88020b58d4e115449f21981ae8b4445710391a656b861a0d98a2d0b5ede643d42473a582460b5845612787561d89aa2c6488791d8ce960b58246115849e1d584821d8b19253d9b7a47889211d8ce9609182d6115849e1d58b126bb953a6e59a4e38f82ca0fd8bb235393169ec8e5a6a69c091d5d66a9809621)) (q (packedGroup 6 0xb74a9c207eb0427089a490afc32200491520af99c908dc322004915252c83220048d5245492fe4c18235354c0ee0c88fae004423720683eab77afaab7a88620cc833a3558d6a3fe8ffe9368e76b748f42a268c9a07f8236384a80126dc322004915267ba43a004473706c88162ea8af236eaf7a8c888623558ffa3ffa4da3d0903a933b0d62d28b428e289b698c426f11fadf5004c32239a82be09b80122c88d52121981e4c099ca4a4a6921e7ab02087a0ea1cdab4d354c0122c8826e0c882be03b94b2699981e6728baa11f8d529e8a45a68282b63be4d532c8847e92f9a4a06c834e03b9a662bc92920af99ca4c0832239a99eeac0876620581fa9809a0a7048f5e1e998be8c88f063309a5a68e8d5204da4a53d7c3de7ea9e953c1f2069ac47377048841004c01203b8cea09b832260795ce120b192682a4c21cd401303b8cea09b94b24bf8012573473742699ed09bc32209b8f061218b220af80ee3058b623d7b0a21cdaa261b5804a200b0ca4b896a6670473760587361e297d93d7cb221218c162d88e6a3d788421b59842c3298153d7cf5ec3288029e79fad3d7d8162c884863058b62b9492e23ee99c13c1c0ee33ab176c328e463f3927509bc3223d790461b1835609b92923c18736c32874a200880e64daad66014f072c880ee6059a02856847e6fbad3d09bd0469e8945a9e88b2237f8bb636e82be03b98165ff8af21cd8d621e7861a9e5878a43d8a5a5f6914a0ada6fa3c1906abefafa65fc8a5203a980e06b890e09b504737f80ee411b002679a096674504737f80eec0099e66008fc3c3288029e74f5f37f8bb636e80ee33a8af21cd8d62c5db0ca9e5874a1e290f629688023919276561914a0ad92de5029572991861a3c1906a07ea6fa98e8a5256681ae09780ea245ab1a56e4f3b8c7a96d19fe2e25734323c148f5e19f83223a58f3a3f04f5f3a58f5d3f3f12e55c4f5f0c8867e0af8f5e3f390ae2c890fa121912e60f9046619512fb159a4e1218b2219f82bea89804a44b914a41aa2964c282b6916a7626b5512f358afb684a93765a950fb2c8946653494fa11f90477e190313f3c2be41188423f38dbe1d9b1ca6834fcf53a98526a49356121ab02ad3a0f93d7c67e35883222bc82be3d78fce42bcfc219f4fcf3f3af3a44b900e3f6c76621694b66088802c3b4f5f19fb17635883220af86c63f68b229e88356519983eb1584863d7879e693878aa09a5fa6204fdb0c8867e509b12e3f64fcf53a98526a49356c3a9c1283e43233a59a763a5867e0c890ae3f39a0d42bcd622eaad653f3c24a75c82be6739c120faa43a67c861a2c88af2358a4620ad8fe21e783564a4930e02f8baa3f3878a6309f9e965813268f9fea8e690ae03b8c0e8d89a4ea1f81b24f350af066817a082842a2008f521ff914e9ff4fcf219832ac0c8ff90dfc2ce1e3837d0c8ce960c84fb71e79d5d2a8cdbe1d983290dfe4722a8a92d0c8da763f3867e2ea8d620c898210cacfb637a43232c8847e92f9a4e06c91ce683a79e200820aa48885d004c78e0b38baa2bca71e2198aa20c8832a3ff9002a4b8f428b7a5629c38d6a1078cba0df89160045047c5daab258396261d9b1c93f6d582c5d98953f3c67e69d8fc3c5d95d13eedc1283a467f3a580ee69a42bf3a680ee0afb00e19f8faf4549a6519fce9603b82bec039a690afc2be19f4f5f5fbad8a61442bf0af877a03b8dbaa3894aa33a8e9a6058b221218c162d8ac5669086d6200ad8e699467f3a680ee19f8fae1938da23d7847e8144faf35c8d667054f5f03b8f5e2eaa6b698990622d291469868fad3d7ce9662342bf3a680ee1de8f5e36ea8e233aaf7e1938da20af847e3eeaf3e6e142bf1de8dbaa38864e0af4fbb03b877a36ea8e233aa7a26ce4f5f3d78fba3a6877a19380ee3688fc20b78d727f2a0520eba1953f0c64e3f080ee69081b23f3985a60e91ce6224fcf03b864e368847e75b4fc33f08baa9ada626b6790622d281b24519a4e9869eaa6214fc303b981603b9eaa69a4fbb3d780ee33aad9e06c8e966934f5f1de864e03b8bbe3d78dbaa388cea2c88c163a6847e0afd83a62282be43d4f5f03b867e3d78baa9ada6264188b4a451a61a3a68b223eb847e92f4faf3a598953d7cb2292f8e9611f988d19fc77a03b8cea2bc8baa0b78d723f3867e17c8e9a1938312368a1791bbf1263fe90023f490aa1de88061bba2620ada8d625745f73a398210fec5f60fe4f3bc4e94b53c9e7765654efb960ad3d3bccc5e3759dd903bce9a03b4ee3216a31ab234eb7a4192d93acc47a4604e5b52eafd1394d29274b4e4f319ad15226cc6e2264e4b0598ee1070c5c60704e3f1529c6938dce327984e0701793b9380ce363ac4d1f09c917d33fc696b9c4cbb2ea92e9159c0d61594cb72c6a1b1308cb0e9f14bdb6bfb039295c0ba3bc4a2f1528cb524bcad224b41c305981c1271dee669c492332690ad21ecbb64664757201a65519ec766492461750880be50140ef03ba33d) (packedGroup 6 0x39fc0520d3840e3a388361f187f6951931ea818ab62b08ad6b5b8e7e86a8dae5928bd10d7c5b617b42d79d882f28ed422b0af82d643c909208a8ef20d7914e45b9eba45f85fb7ae83f6927ab2252a8b1a17ea91145fce8e52c516f43c90923d08b9e0af914e94a82b61b6835e8b7949611e916eb6191739d798a145bd9ae888a6b62c699e5453c35e4539eba526514f0d790f2429900e42590aa52699d236f87663a392b64a49a0a216aa622008eb2680435f3a3913e45b90f29d783f6c5a914e1e79092927917217890f24248f422e7a52a0ada49e0049972659ab229ee835e64b5173374883a78598be2c6ab2262d514f1b699de45390f24248f422e7a52a0ad86da927ab229ee835e679516f656a75e0f8513f014913ea4490f21b6909292799ae9bc914f3a399ed44fc052a448e8e67499b236d9a093bcc2d63bc997544bc3aa5f74ef39d785e2630435f353a5fd09adede43c90a6403835e216422b0b582be3bcafc608a9a5252d422b99181fa20b86c610390f24298f0a40390929278b9e2bf834e2fc912ea80861a704879eba397f696d993a90580d6437945e44f92a265c804e08a818666787fe2858dfa09aaa5e0c099a544fc79e186a2de83ca6fa7cc8d4e0ad830250d9c2544bd0f2429900e35b99cd3bccef20b550fb3e499dd3bccef2655a75e17898a13bcdca243c46ef3f694e9091cd6e09188650b5c6160b543fb85fa01e1169f690b5c2d60fe86ee3d782be4a385e23bc4e2f38b8b5ec808b1a0c0a28d3bcc79e20e9d563749eba0049e162ac90faa44aec62d78b7e03581fa27b823aadca3623bc50fb219878a62e4ef30048ffe4018f423c08ef20fd94ae9c89a453bcd4f26dfa6b26dd46ef0b583fa1bb8757014a9111bbc0126e489c66ba9c2a2eda669185c012185467f2c68bca46b8ef10fee6963d742d700499ea0af86ee11e82d60fea12e3a38756c498ffe9278f423fe8806193876636f82be11e85e63f983f665c9cae7298bb6382aa8a756867d1d5c01268143fb11e80121d58e8e2109b9227183fa6ba475700499c669b875668146ef0b586ee3d750af353a67a69146ef41187661bb504700499e91bbce8e36f86ee193801252b9a6e681a5aa0fd88063fe8ffe3f98f42927a72219fc3f62ed8e0ac72867d1bbc0121bb8fcf1de87666a246ef00499ea00482be3f399c636f8012a389a066988b1a2f286ed3f3c01267180123ee838f36fa8e20049a6e6819a620e3a5a93eed4f21d595310b5c2be00482d6c0a9a713ebc0126714f5f0049a713c7c76667a4e773559a710b5c0120b58e7621987663914e7763a88650b5c0120b5876663a8e4717899790b5c2d635ac5e24a34d573a39a6d0e3d00242a8ffe0048d66c23838e2c19a35354e5428da42d74a380120b586173a39a710b5c01267a82be0d382d6a2d81fa4018f0240090aa3ff801236f9a7238c9a6e4a494ae62eaa62a5b9a6268d8b1a0e38d4e359a53a6719a46704a6b22f6a4a6695438f2ed943686782b6ade9a450b5c01220d9a710afc0120b5848e3c782bd0b5c61600482d63eb95c90b5c6162fc82be0b58012103838e20ba64607e82265728afe43c908e4249096570904a8b790aa35495aa1dea79a9ada9fa5738cea3538e2628e8bca2e28952a81a0aa1ff95ba2c5ab95354ce6a26dea023a7438f18592763559b2a0e3461718580127a095d1185cd52574801279d42bf18582be35a940a43c90923d08b9e26d42bf35a80120b595a2507957e06b83ea206820a2178b320af4d6b39d90f2429900e35a8e462174d6b39d90f2429900e35a4e77004849a0b595a250781aead8961e930924e581a552204cb327c9461720480121268e765098e8e1854e7735590f24248f422e7881226dc9b6bd883ea55c49b70b59599204c812004849a26d8b9e43c90923d08e769c1942539dc012126a4c20b5a7065699c2e58949b77a09665204c9b635590f242382425048d562e782d656b959a204957126dcd5643c90a640389b6004849a2cd95d10b5ce763d782d63ebcb9ea1995b13d7ce760b58012ad8961d3c7c11a55c4e7735590f2429900e42590aa424a2de2e78afe39d8f5e0b58fae38995723c7881a56a95969c0861a33a95861e69f313ebd57245495cd3d7c2d635590f2423957289095ad3c7c2d636e877a9e6996237a95ce3c1ccea3becd4e3e34e771798d5643c90a640382d635ac012126a4c20e3d2760e342d70b58d6a0048436123b05d0b5c2d635ace8e57442d70b595d255c8d5f0049e810b5c2d6354cd52355c0125724d5343c90a640389b70e392e656b438f0e3885919fe496aa2a73e39580663578f1d0dfc0123a742d717982d50c8c012bfe42d70048e9e004849a2cd95710afee963fe4237a1fa3b256740133a6801103bcbaa0df40130c880124548236c4e881a03b867e33a423708d80120c891520b542370c8801245494b20c8801220683ea3548baa4549f3608d878a1d28af226d82be18698be7cc9d2a9be905a35382b6))) (q (q (packedGroup 6 0x18586ba3d783fa0afa69e1b180120f89a6e004aefe2178ffa3ff8fe63d0a49e681860fac8860d1ffdb6a9de98f90fec3fa0f846bb1ae8f5d1cdc13e25246bb1ae83e20049a6e0148012671898a2008d591bbc01260646bb0f88012bc8a43a6a2898a6cf43fb90e90450f8c012062981908aefe6606420b004afe5062c2be062820a2e7a8660fea6861e2876608a83e24a4949a4ad98a644099d10f8c22a9a187661e290f2429900e4248f422e7a8660d398a667483e265681ae586841e28982b698d43e308aa6862e7a8661e283e1091cbceb938a869f7a976399422b9a187660fe8e6a004822a09188021ae424708a83fa704840e9a187661e2834ea219292091aa024aa98a2c4d9495091d4b269499ed08ac40e9a187661e2874a0fe90f24298f0a4248f420d39256200a8b607e91aa08aaa02389824667787f62f385e2655aa061118e7d1aef0ee26d949519fd0fa67b43fb2e7a8669a1877a66ca6861de83fa69494920fea6861d2a64607e878a1de90f24298f0a4248f420d3989e1789952bff8e7e2898b2666e45fb4f890f10fec3fa43c90a64038b9ea19911e67443fb8d190f242590aa2bfa9fa3538dba99f881666ba8e29e69aca3e399ed091c816628420b06282be004820a09183fa694826a7b992f2681ad3e45a900e89b99c6440a70262e43fb0918e6a0d38012ad89a0699181fa26d801252b85b636e99c61dea8e235b9a623ff90062c68f423c08e7e1e885ed091c24600483f9091c012806834e103824670485fa11ea4ee09aae524bc99ea01387660be8f2230c98ba3ce9a3517ec0128068dba67a94ae1d981ae204a4b9091c40e0048dba0d38fce17e847a93b826ab9492f2671a8e209145fb0048fce80688563fea4daa268b4a2cc903652b420b062820a0af426b01282266a5420b08280124a385e652b4247698a3a68938f1d082c012082824609aaa020feeb62681438f0bb861ea03426b09a878a08282461e780124a392924bc98ba69b84da0e39ee6681a8461ae91590e3c79e0d39c12186882eba387321fa945eb97426b0828246004a60208aaa026814247004936a004a602681820a091822a0d38bf2103a64620b928e389aa8e1e8824a36e80121fd87f216686364a499c6a389d1a19f9a61091e60208280120919df268180120928dba0d38bf2103a646389882e1fd87f2165859a4a499c662e8d6ea38900269890aa28e8b1a2f2891e4d89a362b89b429a68702a0a42472198ffe92780126719a6e35990f5082d28e178820908ac012ba4420b082801208aa59e004822a80698ea67a88623fea4daa268dfaa11900242a80124bd92ee6988af21cd90aea7e422b80698ea08a8861082cd6a0048fce80688623fea4daa268b4a2cc87aa0048fce08283fa094a18508acffa936a84669b418b0af822a0e3834e0628ef2091818a43c909209a94b63a3949a17e94b109ad0f24298f0a40390929278f429d78b9e0d381ae586885e70baf621078a22289886620083e62d282b61d2847663f81fa3a38e7e2c68b2621aaa5e6db424706290f2429900e09186ee09aa32a21646ef43c90a640390923d0a75e2e7834e06b961a70b841e28988660ad87666379f9e6bd426b7899495091d13e09a418b43c90a64038436062824a694b02a3f699f1062cd1610390f2429900e424a2de16d834e2fc80120919c121e9818abf1883638c87c63a3aa8e07e86ee219876646194e668c94de824aa0606185aa9518c2a30e8ab62b08ad634f945e2f1804e52a80c2a68a2951bbd0f24298f0a4248f420d3ac0239f418b34582461e99c1210390f24298f0a40390929278f422e78afe16d834ebf888662008766a2d993a07e86eea80861a96dae8e1458512517a9b239f953a4679a320139a4e06281861ff8b5e37ea2f6274aa5e22d94a939fc1ae4a2841d1bbd0f2429900e219876634590923d0834e10d86ee06b961a1078a260ad9f9e6c9424734590f2429900e4248f4216d834e0048e7e35b824653481ae586841e28982b6be99ad5345d0f2429900e9d788661d9874a4248f420048d16bf187c607e946e7e390f24298f0a40390923d0a75e0d3946e06b961a0978a2603aa2ea6394d179d798c12cecca21428b3a3454c7b01d8c793c7e10e95f438f08a82be3d78f1e0e34ef311e8ef13c7c34e11eb02a3bcc5b6649892b016a0490e3cf5e08a82be0e3892a0d78ef21e99d56374883a16d834e3a285622e1aba611dac2207b9022a6c8dae2ac945d3bcc01252b8ef20048f1d3bccef2453a59e00499ea6819a6220183f62ea9035453c0122198ffe3d09a06aa29a6d24acf5e0e3822a0af835e00494ae103883638ca69616d87a63a28ab63bc80121f1834e517a9b207e892a3c785327af88667bd9ef24018ca23338f0234593d20974ef30048ef10e3cf5e08a838e0af4ef306b94ad0e3c05200485b639fa9123a380123bc81ae3f388663ff8f420e39a9eaa29ae50e3c0123bc8fce0e399e93eec1ee2f1a9bd3bcd4ca3ee94e1) (packedGroup 6 0xc64b19a6a744ab93085e6126422b0ce822910fd1667f543fb681b19269c422b0fe822a019aef6004981a019836e35781a50fec06608ab1923d7422b0048e9e00480660db83fa12382290fec012069a69668141a70ce80120fe99ea39081a60198b0e1e38dbe884832e961b1262018ee23fe90023f490aa95886ea1bc81a21808d2d0fec1a600499ea0198b0e1e38dbe0cbb1262018ffa4008fd242aa5621bcabae0688d2e15285e201980124a082ba65243ef019836e3538d922788ce90ccc32e1e3a34221641a70cc8e8e0cc81a60fb83fa6748e42019878e43c909642a8b0e67ca9fa353867e38990928b78b9e0db959633a82ce32ea852547888267680ea25043fb43c909695880660db95ee90f8af63c19a0d0fbc332019836e0049a7268199ea4269db233a41a70cc8e8e019836e0cc8b0e1e3837e43c909642a81a667c99ae674a9fa6cb8f050dfc0660049a7249e99c50ccc3320cecfd6019433300499ea0df8066004a43a0db981a79d9a050afc06600499c60fb9a6d069d0f2425a5620198b0e57baa3a67341a336f876637c418b2d7a671019c60e068818a019881a2028e8e68340674958065062c3fa17a81a21838066062801212480be6d99a09068c1a23a38615068c5f618383ea01981a60af83fa1e9835643c908e090861a912861696785324a4909642a90928b78f422e78afe1aeb046bd8aa8210a886a0ad82c20689f2ebd284e235388027fc8de210f886e409833a0cca55ea7b8e123838c9a1b184aa45e813a78143334a49a4e0cc94b51aec61617d806606982be0fe87a643c861a178a59e424a2de2e78afe062801265a8a8e7cb45f701990f24238242183a26a67c806617d860d185c1a60af83fa01990f24238242183a26a0628012185a69e67b80be17a8491185c1a60af83fa1e9806643c908e090860e89a83ea42590aa4248f422e7818a00486ba0d5861a9128616204aa82bd882b67e7832271b85f62bf9a7652d9a3e358a87204ea969185c1a6019860e0fa90f2423824289a86ba18682be0fe87a6424a2de2e78afe185a6fa0c09c6d1aed9eea6a99f10fec6ba0fe860e019a75e629a74a3a398c11aec6da069861a0fe82be967879e18383ea01990f2424a2de3d08b9e2bf86ba77ca75ec11842a62d98b20669f2e8d489c91aec3fa38986da069861a0af879e0d5a4d6704b1224a4818a549a0861ae878a490a0ba82d9c7d1aec1a62b382be1b6879e0d583fac48861a549a0be20086b90fec06643c908e090860e89a90929278f423f987fe256878a62f83fa629495b9a18065204d97645499711ffc6da0af81a61e78356935837d1b6c06643c908e090860e89a91711b1d0f242590aa424a2de2bfa48a3789ff20b69679185c61a7cc460f01990f24248f422e7861694a82b6423a4dab4f818a0af80121b698221b18322605b06218346db01986161b68959185c18a601861639a81a60af86c61e980121ff83561868812200b0da96dae8e4a48512517a39a73e4813069806643c90923d0908e9368b9e2bf818a0afa886a268b4a204a59e17897f24a49816761b04651683326044a8f17a856215e8492b384813062981d1ffc6160629fae20446171b1818a60181a60af818a185818a6088e8e06287fe069806643c909642a90929278f422bf818a0af98026078dbebceaa6235398162c683029509812c45aec25fc495b0629801204c06643c90a6403818a21687ff1d998011b1c066062a75e5f646bb99f8065185e69e608460f3a3981d0fec80a18341a7185806643c90a64038d6e069af1a21741a7019861643c83fa0698e8ec0892510c8c7a22c6a09e98541a70c881a5185c18a0fe97fd17dc81ac2741a701981a643c908e090a26a66b83fb17e8065069c06643c90a6403818a609885a7eb81a50f8cdb27f741a706285f606280665ff981e36d9801019c06617a81a50ccc61a70487a62f38b3e8a88d4e91882b682086ae137ae41069c0660af81a60fe83e2062801212483321d986161aea79217886c61ffab6253c47ff20683ea0049d862ea904e6e046c7004ab6265f46bb004ab626be4617062801212480660af81a60fe83e2185861a1e98f620ad83ce15e86ad185c3321d9801201982be06983fa0f8881a45483ea6cf94e29679b322ea9d8639143330af81a600480661e9818a124a01d069c1a61de8fad069c2be0fe81a60f84067019878a00498b9019c2be0fe83e2185a43a20683ea36e818a004a60292e885ab76927e2568b323848e0e3fe8ffe400831e2a383320ce82b6353a9eeb748f4242a958a10a8c6a326806605986ba1e78fbe12493c696687fd185c3e20fe82be0048616069c1a620683ea36e801292e885ab76927e2568b323848e0e3fe8ffe2a383320ce82b6353a9eeb748f425628c9a10a8c6a019816629e86c6c03932a4c9a8011b1d3d64f6a8011aed3464d241a720691520fa80124fb93f26b9b00ec5fb1962569c1e2a382b63538b1a069a54270346171de878a63543fb)) (q (packedGroup 6 0x440df5a16f9f6143ee0ce78d853a84550f7845a08a154a101435e1ea83285c67c050af85185be832509b82285be83d466f2c4866d3aac2a23aa504f0f0839e2b84d4b1a18d49411c02a006815531dc1925958c752cccb325e045a716d85a5197e172832865e7f044970eb849540de84a11d50070219ced3f6c20659c4fd7269962d3f3c6923524fbf7c0a1ea269a1d93ebccce0604f677549d322939c99225cc8201e889647e87953d8c3be8124f5f23f88c93d4c24a08c4f3b01f828ec554f372468a2d3cac0969004ee7030939e2a1a9d93b4c5cea8d41cb0a3807e8c041c73198e4e07290da0018ee607141bf0158166b7f8ed206f4f230ef84993c1c0d64fd450b50b8a225ad400331c8c9e1e590ba42fa37e3db850a000a2313c0eb3a7144ef31c58ae13bacf7e4229c513b8ea9eb7f41cb072a35ab454ed736e832939fd42e55080fe5ac4e772eb8dfe36ead624744e475bd96fa28096f134acd2a55841ef17881ed07ac5b607a4e1301fae8137ecdfab56976a205973137ed7525e188225cd4d7b5bb96ea20196e535bd6ee35ad6ea2039709357ccdeb6e4d57506962a040959134fe7d65b14d2b55ba7d655a420750c82065be4d175eb88865e64d07552876e5b94c7707d85b130cd45606d97ad2cccd625de4af7358ae012a8e3ae8e44a8f36e8dfe45d4a8b0048bb22ed9bbd26dc11a61e495b715986d227cbaa8a5906e4188f52451963610b48132c8881121edb563589b5d216cbb6c3948130d3a7a5202e04a8049fd51ffdee282b85c686347c3563ac211bce0d2194a1751bbc2aeaf64603988887917ec01206b81ba54045f732da27d0f9ec3e11c41a706983320f9801266d8e9a18041a70f98e9a069436b28e83690fbc01268641a706984aa00485fa0cc806668980121bb83eeb7190f644e914a3d383ea004a6eea549b550fbc01287085f653b88260fb45f72ee83ea00486da35990f64528f4e8cfa7226d383ea0048dba35985f61bca47a0eb8777ade9b491bbc0121bb8776b7190f6452906a9adb13a52a4777004a1c252746ef0fa80121bb8776b7190f64528f4e9c8a6ee69047770faa33e28e8b222f98bba0fb85f620083ae184a3ea34ca2291bcc5f62c1874a9e646ef00483ea1bbadc643d914a3d3a6ee68746ef8268cb61bba53abc1a27d1bbcbbe0fa801217d874a733a79917dcbb60fb8d6620090f617d914a0ada4f11baccc23d946dba54ac4917ec3320049a260fa80128a199d5069c5fa06946d71b5947204194fd1b5c0fe03e99011b1cdd61d146bb00499f519fc01268746170049a25069c1a612a86021854637372863695b46170049ac26fa8d660b294364468f2aa3e460fa71915d180c012a309a25069c1a617ece9a0f945f72c68356184a53e3728d3a1ce43fb36ea8e1069c1a60f980660fe84ab00499b50fec0126028012689833211f8b220fb880293e8c15069c1a60f9c01268841a706983e50fbcd660df43e700483ee0f99846615987e9d1982d0f9c84200486d60f99a2a67599f6b6599b50fbc01258495de57ea746590437f2eda5e90cec75aa3843330049a29069c1a6019801287099b6689ad3a68741a701981a6082c01260241a7004826e9e788020699a7a5369b066c59b1a2ec8d6637f8332a2641a79e7880209b820a0049a1666d9a2668a8bb235981a50cce19e456420b004951252f95162ed8d6692a41a7867915aa5540ef06c9aad019d5b6004c0663f580123a38209004c20a00480660db80ee10d848e0c983ea069878e046a436206af0a66a953606b9a865fa8cea76c9ae9082c0ee00480660db843612380be0fa81a665c820a2e790f2424811a3d0af6252c420b00480ee019836e10d848e08240ef0ce86ee0ce80ed0afcc222469d350aecdd63cd40ef03b80120cc82be0ae99ea019836e7a042bb0049a064bb92f601982ba35542bf0cc8e6a0048e7600483329a599ea0af80660dbb17633a8b0e1e38012219a25e2a88ffe0ad8d4e68c9a46b00a5410ccc33201980120fe433300489b61ee806600499ea69ca01a0cc42bf069928d03bc33a03b8e8e0af40ef019801203b877660d40ef019836e00480ee0df85f60af8e2620b840e0698bf2a82998108ae69a2c5a7e23c941a708a8e8e019836e18581a69118cea1e38b0ec128eea17e822a76c9a0d069c60e01984aa0699806c649821069c5fa08a86160fba77206980661e386029b04617185822a004965218580660c983ea1e3a435185c4aa1bb45fb17e860f3a3822917ec60e17e860e12a80661e3889e99f460f00484aa18380662c3878e67182ca3b58a8a624460fbcba06662440ef33a80ee35c99c5180c80299f44ab0ce822a06984aaa808e8e00489c60198602c649a05180c22a019878e0db80126e483f62168ffa3ff8fe63d0a78a33a959637e87c2179822a019836e33a8d921938e4216d80121269536812a0529c88c763418d2a435910635e44ab0ce8012019836e069822a12a8e8e17dc0122719a720198012) (packedGroup 6 0x4248f42004921a21e9565583c26a4654cf733d960a0199f9657dce2657d959633a560b20ba8c533ddf9601980123cc99f64248f42004995e2e783f633d921a10a8d922f2819a68596074438e6557dcf32425a562004a93e67555ef33d9bbd574d29299247cb13786c1067cb022e783f638292faa628f32560aa46353908e42482b606b819e1ad8fe692785f2395aa761f254f30ad86c1533cb9a53c4c7b2c694cd2a5cbbe9f747831e08a9506fc24e06f400314f800121fc87e57445f7a8f85f5199c66631e55d7575a71919bcbba19b51a33199c5138ece3a75a47372c98735230cd8a2304e1315c91a109cc2723844f3b1608f3957ae59e61744a31288385579c4b682e4fef21d8fed578c76659355dba0b9f65574ccb688955cf2919e59572c54a6b153632b293611b7cbba1b755c32edaf61521c012521422b28e8229538cb2653848c3230984d56fd00a94b9739486ccf648655bb67599f62109a2a11c882207e82262cb9a1956cc2ce29643e70d383e69fc55af6c480125d155ab5a6801261f55a700496cd043c9be043553b0c08b1aa628d4e950953954dd536208a5ad568ca166ec4c0b16d8c09561c5b6561559b61d80125a4558b6fa80125f555876498059560ee12a3d55732bf8e0a55cb062353953555fc34e984557bba895494d7caeab3b4e3712e84b638d935d55dc4b642da2b955ccb9a79455673cc89e24249bda68c8869486c86a0fd9219558d292953555b2c59f2938bc51620ea42a1888e2ea44554728e8b9a63d9f2a3cb8b166d2553b68592fa48d55375cd94da6c392fa0c08b1a9509b0554cca262889b9954ad77e02f9691548cb9a01694f126cd322424903a2e68cf206d8a2226c94f1547da3253454fb33c81ba2ed8bfe424903a92789b2abe411f10d811d53dcbb6afb932153ce2564c854eb2c5a1350cecdbe0ce54e7309aaed538c79e0d582fa04d83d9419d0662d1aba9537d4de39f810255654df0db80fa39f54d737f8e165d948674008865534c01268554cf0eaaf814f8d3e221954cb1009751530d7ba0049bcd52ed87a004969520ad84220a54b7a45a8a952cdbc2a279b4d279dbda6ea9bce2799bbd52bc0ce8ac53db2e993d9529dbc29d39b054f8d3e23ff540f004940d528c2b68fa96fd262c0125c8898a51b53ef00493ed525c2eeb6c549300496e9523c0125b8548b0ad874a20454871d995294b6cbe674892da24ca3a151dc0125bf546f61c80125a3546353b801250f542b518801250a544761a80125a14a8f53f8012511437328c8ba64c08d62296936a2a3837244e914a41c906aacb54671e09ab1073c1ce27248bf07788bd516c3ea6154af72bd936950dce166c8482b20a9c4a6c6542352a8d7252f482b20a9421509c3260fa8baa0b3a52696f5423b1c98453d5c0123d54d6b0048d69507c0125bd533f1c3933d506c972074a109505ed0e0faa289504cdfe36ead627f7540f57c96fd501c0be4fcc01259c53efc3296fd4f8e49ebe753db2eb9a41296caf23588ba629653d71e3801298096e94f4ce9a4ee53cf00497094f1d5b603f9a11432d0ca4fa53bb00497054e7c81a59c539b004956a75c953d4ddccea5de536b2e9aa5d4d5d56ec3295614d2c012552534728797994c5d31627e532b7669d9214f9d8d4c9c05a76e531727d8ab22d68c154c4c0125a7530f00496f14c1dba26eb9baa4c0cba63588af2b4b52ff2bc8a8d4bdccc268452f34bc9e860969f813bacc723ba8e053dec91a3de8e05071c9a207152f3095824e7c752ef0c98b02a1a52eb28894753c6c01e0238f194aad17a4aa4ef31c48ef14b9ca026ee45bb16e9d79280ca022868a066e7489b01888994a8ca0a2889bc9485d2a248552e319aa185117c45e2e252b309cae894aae1e678c891687645bb77e85ba77252a300493994a3c35ab9b528b00aa4d1280dba62809bc94a0cac60f6527f3098c2a727852949ec48e812500702180ca401af4e05452779f0a27549ac016c5445ab16d85a9495c5e265752533338b39493cade49a45d305e85d2a94524b03f9dad490c5d6a7f4e3f851ac1e7c04c4f313ab6638f523b175aa5148dd49e004943148cc0c6921428b0a2a049489c2127da41e316d81e1482d5120409ba947ecb62c6251f376b9e9a096a041478cf8a364a06d443cb5e44351d32d8a979473c34e11d51c3124892946fda220049701469c492c53437b0de9d19468c28e01fae1d467e13a86385be82b519b23aab7118fec2618f51870a4b14d13fcc8e02884fa17884fd43dd0f643ea18a14da0cd460e0d616fa15145fc0d64e7517b45ea1de2469e2d45ec90e2449e3545dca1e2889921441d10687d51730a3815945bcc2636946577729e3a16f9df9194c65282986567e64653194866a7e950fb43e90f542bd0ae87a5153454a0ce772855a82b5153454854e1549e35454d94e86250fb151853e82b477343e8771453c5c67bf513f148852600a9ce5426d09a846510783385be85250fb43e853e1529dc9))))) (q (q (q (packedGroup 6 0xab398d9085c0126ab83fa6f0414304b80669d881d60ad8bf6004898621a90320508e8e68941431ee847a9d8834e1799926004995ea8b8e9e2a9aa7e4588141075c06604b834e11e813e9d88b2693b89960be81d6252a3b630d88d225041d7019812e9d8925a1a98b2604f847ab2982b61ee8012261886a40c81d64e88e8e9dc874d075ea2e278412f075812e19f82d20049a162bf8b9e2fd801228089f1075c12e0b480120758e8eb718da287ca30a68441d71ee806611e834e1799926004995e261886a04b83f62fd8e9e12a994206685ea050cbce58184f2b08412f0198012050812e12e8c3600884ae4cd93924df88ce36f82160758b024e182b64ab8d4e1af41d73a381d5085c0124e482be4e8874ac7e41d71ee91fa1d3412f00481d6089812e0ad8e8e687801240c82d504bc06611e82266f581d60508afe2e78bf6004ad861068a02af3908e4258fe642a812e10f9b0e6e8a96e643412f11e9bd64a4834e93b801203a812e97c8216101a80e200846617c81fabfb8e8e279441b6c199061da841910fc06611ead860899bd605083ce1d28e8e237441b6e69b066418af66ec42270758142019834e11ea4ee1ee874e2d88b86101841a97c82260be9ec5089c0661ee81421d38b82004adca2bf847a2e78bf6b6183ce9a2874a089843e280abce423a4da2649b0e9d39bdd264cbf60048a02b728b9e8ff8d4e9dc88dd10fdb9a6c19bb26f08a0e3d2422708989fd075c142019847a1ee8012261886a07592926f58e8e10f82b6264443f019847ab6188de1d2843e0f348df2e780122379b166ea99166f38af736faff1237c012382b1fa2bd8dbe742443f0d3847a93ba5f2101826b0a08465075c47a0d3a4ee1d3884209a8b82101821697c82fa07583ce450874a56e9305050c0124b180667ae88de0ad867e40c82fa09a838e1e7834e11ea4ee1ee8bf6004ad12085804e2ac8802087ae522d88b822e189fe05082d63998d4ea88905a8b7a4da42494b2280aa1d0b5dbbea149ba9050c06609a838e23782fa0d3847a93b804eb948b862e08b620ad83f62e78986273886a066903210b8f464188616a888d4e99e40e73ac82d603981421c1843d278c13e496a7622c9834e11ea4eec2e82fa0bb879e2784b034dfa8524e14aa7651847a1d388422d88b821018216af6ae9920ccf4220cab792a7c0126ac833a6c24a830049a1127ccbfe424a2de9ad99b5278c43e039499340c9a25237c34e11ea4ee1e7838e09a83ce8e3a5f121edac296c9a791ddc3f6004877686e82de66d48532de815d1ddcb9e109a49286e40e7013a3b6039474f11eb1791aec22627c445f0b7a85510fcbf2b429bf2bab42bf12e8c3612b8c5a36686b1067ec524374067004845e0198f320678b0210f419f2fd819e126a4c20af446f28e93410b2cd0aa0083422378aa5067c45e067846e00486ba57580660b28852a9eab360c79af296888360a1a8b51aec19e1d5846f11b801211780662c08f3210fd096958843d11bc3660678bf22e780120198f324239092412a2de0af840e991882e09a81fa08984aa0b2846e38986ba6f4aa5685bae222a79bde353a81e6609bc2254a53a82a9bad1aece263cc909642a908e4128b021ae9d2633a9982254a0aa2f291c628e8e26aa382ca2e78012684ae229a68b16353ab9643146bb0049466a7e99623538f8e6f1446f004ae6268942bf01980120af845f06784a910fea3a67542bf21499f506aeaa65c3419f06781aaa8095f6019422b1268b3506acbf67e59e76067c01267d845e3a3806608a82be2fd8a82126819e1db85e2887419f2fd849a3cc9092927908e2c083f616d864e2e78bd60049b165368e0aa9192fa06781aa3959ca61ec8cd2136843d117df9608a8bf6210845e2a0849a21eab4e33a8d92565a7723878e2211b864ab6e90e1117c22a2e7801257e9112590422b1ae877611783662fc8bf600480662a0849a21e8cea364a77211a846620081fa26493aa4eb951608a874e6eb49932e7a4dd21ecf32424a2de3d0908e0fd8b9e2f5801228c89e20b3a8a232e8d4e0668882a46899221e9a4d2a0c5e60af499338590762649a1521ee632545445f0af8bf61179f951ddc2be2fd845f1798f2d0afccf62fd9e7633d8e8e004995e019887a28e8f324248f422fc8bf61dd8a822f186160af849a34b94ce5488c0a561aba68d2845d34bcb4a38295c25184a833d0801254795450afc012657887a2f186160afa34a73189cd0afc012657887a2f18f32425a56242a90923d0908e2c08bd62a09af29cd8d2e90682be6d247770198cf62fd87763cbc49a9c14777486883a3748012657887a3cc90923d08b021dd8f2e551d5ee6d74f2f3d080126579a326d38a822d78e891ddd21a004995e21e8f324248f422e7877617a9b5e64583f63cb8426af49ba9486eba6a444777004995e21e8bc637483663cc90923d08b022fc8b9e2a085ea55198f67a88f2e1dd4a83560a7baaa28e0a0ad8d4e5338a82725abf921ecf32) (packedGroup 6 0x54094be2868dba2ff909642a842699194da3bea9ad109cb9e00480667ec94fe103918e1a095022868e262fc8bca9678b1a28e834e4e98ae23e38d4e362a3fe1278e590fec0124b1812e0128e6a019801209a81d50b2cd0e0b2433b2c68a7ac1d82b6220a8ed075c066075812e0dd9fb20ce437700494aa52f9422932433b019833a4969a523b0433b004833a52a94be045845d0cec066004b0eac3b9a5207e880219f8a9e2cb9aaa0ce9b01075c066004812e075806604b9f96012837627892350ddc04a0199c1210380120fe82fa527834e11e83750fec0122e7aa020199a12686ac4248d99d6425847a42aad86a5b98a90b5c0126868ef668542bf2c680124a49a120138cb65179a1662a8102956429bc679bbd098c262545426b5278263103834e11ea4ee694a10e8e9ae523c7804e04e9c121ea42276d89fb2545420f2e7a169075dfb252741430049a1e66d95c6689412f00499f6039c3f62e78012039814204b81d646390f2c5a909220c9385075c20e04b8142019821e08990f2423a4da07582623a383f6004b16a529426304b81420838066087822607590f242590aa4248f422bf83f62e78e8ec5a80126ab9a4e94a82b6be98a7a0989905075c3f6004b16a4d681d5098cd4e94d421f21fa651083c20e04b81420198302adea59e2bf801268592fa185420f004812e019a59e03995122bf953904bcafe03980662e7801204b84ba12b9392c1890f20af93a2424931a8b79f2e1e79336a998e8e4ea412f04b820d085db069ef990504bc12e08580123a3821d04bc2162bf80660508b2603983f60d38b9e004879e0e394e23a3949e43c90924298f428b78f0a70b995e09a9a1606c8a2298c82b63f88eba03a826207e92ce04ba2b909acb9e261aa3e21a826a00a8eba19cae9d09aea3e71caa3e95d9141085c0e60fda1bac188615075c0126af91ca6ab414305080660a683fa0858b1a0758e8e43c909642a90923d08afe0fd8b9e004b16a10982b60b5ab0a6c59bbe858a9ad075c0660858b1a00483fa2e790f24248f4242590aa423a4da0a68afe05083f60d3adca075887aac2a52ac5a842a09a82b6529819a2f28a7a29da7de3538882a6b8dea6c2874a7478ded0fec29a05080e600494be536a7464b595163a395110a6c0120898b9e43c90923d0909640b90aa01982162c683f62a08a260a6ab0a94ab16a10a82b606686162f28a7a29d8d4e220a58e0fea7debe0afbe64143fb0ad98aa68692bebef42d70fd80126afb16a9eea1626ab42bf43c90928b783f69ada1b90a6c14212a4217050820f0398775050c0e60198b9e004814212e84ae463937e2be820e42490968b790aa085a38e7cb83024e442171e787a64cda96e49841430fd80660048216967829a0b58142c5a9bbd050c0120b58b9e0398216019830243c90923d09c2e657909642a829a05082be2bf92fa9ee95726e68d4ea5baec264142d70a6806608581420af80e60c08afe2928b9e0048a8e536950254282d6286a2c23538bfe6579096bb090aaa5b94710a6c06608581420af80e62c6a59e0c08a4a2e780129508d4e0b590f29ee90924259baa6c58f4242a82990b5c066004a7ba54242bf2c68a3a0d38bf21e78dd27558e2e7ca414303980662c6a59e0c08afe2928b9e00482d6b7283fa353b182950a36a0af86c2075826a289953605043fb9ee82690b5c0660c08b1a1e782d6353b182950a8050b5c066967a7ba18542d30048a8e52a9502a2495110afcb9e0048a8e54594da5408a1a3d2421719f82260048b9e4d78c024248f4270b995e425902e01983f6085aa6a0ad9a124ab9132353aec262a42170048216685422700480e65274217004935e261886a08982150a6dc2ea5b995e1789915089ce8e2e78c02425902e4248f420398012c189baa5448a2670b995e178a411085c216089426b0049b16a999be9089c012087da2aa9999d5085c0124d78b9e30090928b7898621a80661e7b062085896a185ae4e45088828d9a97653ca725085c0e60048b9e30090923d0949e70b995e425902e6849a1a9abacf1075c0126ebaa666c041431d287a6aec8cc2646412f200a4de68a411796ea5f5039c3f6019834e004847a2bf812e045a7621ae82b6039938e59793863f190923d08432c1e40e79d882f204f925aa8b834e11ea10e2c6a4ee0394117019847a04582d204b8b1a28e834e2fc8b9e004814200c84ba311931a4df938e23eac422838ae24258db242a891e498ad8ab4d9335050c06611e81160b4804a04b834e93ba3a63ac814220e8ec1050c06604b847a04582d20128eb2200834e93ba3a62c68afe0fd87ba2e7801221086f61b882b60ed8f1e087829a066842e3cf8f429369092a278bfe6eb8a0e6f44117019834e11e812e8438b1a0c083d204598d22d88269045c47a55f874a0c0a59e0458b1a0048bc6b2aa5428948d4e4df92621ba93a104bc06611e834e04ba76249686ba0ad874a075814217a87aa1d58012687801208599b635ca856)) (q (packedGroup 4 0x10bca3a39a896ab489f950dac12e01983fa0d380124d7836a54c842e991a8b62008a822e78c02424903a0049a1e68599d622181b2370a23e2d0aa7110bc0120fe836a04b83362e7935e300909640b8a8201980124b192926879a1610b91324aba85270498aa35382b6af287a61f2442f0049a1e68599b60b7a8510dac12e0cd842610392050cdc12e10383fa092801204584263898bf20cd998225480669678b9e301909642a908e412842e0da9a1266d8afa82a8f8e07e8d4e991a9ae675436b2fc83360fe824a04b801204584263898bca0198b1a0da840e66089522e78c0642590aa424903a6e79bb22be81b23e389ae7a78d4e36e8c7aa598de110bc12e10383fa092801204584263898bf20cd998225480669678b9e301909642a908e41283ee68499b62bea0aa07ea6466759ceaa6b4337004935e2e783fa0928116301909240e9a1e0cd83ee0049a124109a150cdca320fe824a00481161098b9e301909642a90928b7908e04b8dba9ad83ee4b092ca68499b6976aa023e499d635383420cda812a7e8a5237882da1b4888a32c8b2eab6aa720808d0a383a801109ce6a7e543fb04b840e39a80662e780120fe9fb2583918e53f9f9607586822bea59e) (packedGroup 3 0xb2433b0cd812e109833a2f3b1d610380124b184390cec12e0cd81d6261886a89190928b784260ce909642a8aea019834e004a6b666daa023e499d6353a8129ef82b67e798a90cec0122859a19075ce6a00492c6075433739a812e0fe83360da842e004953210c8afa0ce443f20b9afd0cecb9e301909642a90920198b1a28e840e0d38bf200492c64a49a167e581b20ce8e269678d4e3628d7e66099b625da9ae31782e267544332e7801254c8c0642590aa42480662c68a3a103834e2fc93824df9b9a7e581b20ce8e269678d4e3628d7e6609aaa25d8afe317a9ae0b89b01))) (q (q (packedGroup 2 0x80c1d6019812e39a80127e589aa4b18269075c33608082ca07591aa07ea2a90b2c33a53442030049a1e075a246424a2de40e908e93690962ba8a32109833a04b80660d38bd60049a1a68592c24b2838236ea6b6223889266daa0267582d607e8202a2d8802a268e7a2d28e0ea9a82c2) (packedGroup 1 0x4b840e0cd8b2607582021098e262f29982254826aadb8a2206c909240e89ae220922e29d426b019812e103833607584265348e2671185f5)) (packedGroup 0 0x75c0662fc8b9e))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,7225220288037),(2,5378642594998538279),(3,50152079),(4,33309),(15,1025200829231714276358),(18,105667),(20,66975412),(22,22859012653),(25,21380514333),(47,21507637791),(52,1025254872427242722310),(57,21366076957),(59,3681274887943758349),(61,7649668580319369),(67,2309849608514916398221),(68,12706511501402121),(69,7261743898468928),(71,30104691231),(75,25006227997),(80,17345809531421),(96,3912760448536079),(98,17281393715865),(100,27702433451),(103,14252087791247),(104,25852504998455),(105,34138538013),(106,1755815795472032408714),(111,1371630314052131337),(112,9436913024114189),(113,1025761565459673522189),(114,44898953),(115,3699861184733323910),(117,21373960733),(120,9914565593133),(121,7191378387868297),(122,7187526471714861),(123,27424792717),(129,14175547701263),(130,41434141),(131,3898612952276941329),(132,3912966606691853),(133,3471669238269514651712),(135,14664815953049),(137,2346471082698746131472),(138,8987433185915024),(141,4060712797184802457),(145,17419637726925),(152,615141973133661341524459536),(155,30252809881),(156,11565310745225),(159,5922058785329796),(162,19498603116),(166,610320501067331333663004736),(174,8140671397221014),(175,88404299410421817146281294889755150),(180,2328115997146567948816),(181,7262012450284046),(184,8142461599575702),(186,13902578523786),(200,4042732135767421588),(202,8124490613304),(204,66649117),(215,44113965),(220,600895666743897316692505),(221,7471475741440528),(222,14524544520217),(223,8744181201949),(225,37595394580),(227,12599999410835),(248,13246314416472629),(249,1995749850968336973465),(251,54041629),(255,3970782161131085965),(262,974692672661480820217920),(271,25146771103),(272,923799119578130554884),(273,17209454072986),(277,4060748048527878815),(283,17208511928986),(293,7894034101643920),(295,8706235780656802),(296,62574494144849226687923917537771525124),(298,47212573),(307,7048439057683078),(309,28359862925),(312,3501491216687911589),(319,51734693),(322,3680858179090272284),(323,4042487292436193836),(345,13150294198927),(351,6520469196968582),(355,586580703632099107424778),(361,31455794733),(362,31451845677),(366,5992632075442696),(372,22994559117),(381,8916310954427545),(382,14038112418317),(384,2292234634722556433),(385,11565311005257),(386,3898193289025228932),(387,13490761841798681),(388,4548158189355479700),(389,66123805),(395,8813030826404499),(397,16723979890335),(398,6556824359491755),(399,4404040660925638308),(404,12254117392949),(405,11704358427144),(406,12668318597173),(407,12254117404725),(409,2111524470667882517),(411,7931148401463461),(414,24467505721),(415,55617565),(416,3844364161122124954),(433,8140671261691030),(437,7048438634000905),(438,4060742680054611485),(439,8883122134673556),(441,3032094160474618908),(443,14592735259277),(444,12254106907189),(461,27029746321),(469,34273585311),(472,16727470337717),(476,22323204137),(480,16799525401),(485,24753123380773),(495,6556808622396967),(496,1182753896725520504133677),(497,8987433185910926),(498,8597655511181445),(502,4006951489216804523),(503,2001149307240846345),(507,2106989571695502518943),(511,12666432155693),(514,22053722157),(516,15486620086932),(519,25012288575),(522,17479759379519),(532,8670225960351367),(534,4477020766745612),(537,110133816),(538,14581570246685),(540,2003299476452690441),(549,3699591431343653),(550,22279225379337),(551,8601350711308),(559,4132521965469634693),(560,17416819386501),(584,2003440556874684456),(586,44646445),(587,2309813013807095421572),(591,3898301529181986445),(598,3826243861036171294),(610,3825396545462764094),(620,8602973919761),(621,8877478127138880),(625,8952248663048767),(651,3912694287584777),(655,2254724738321367257738),(661,2003438902626491914),(662,17078462996),(674,33876392477),(675,26881331216),(676,4566277651749479556),(677,30253357708),(678,11429480538153),(680,4241209726851438234),(683,55415432),(697,1700132513764657407632),(699,7931348643556494),(716,17345792999452),(717,34274623647),(718,4440872982695430),(723,8881051532558366),(744,28371360269),(758,1182449019988034451743881),(766,595841864648240012910748825),(775,49156775502),(776,3816035923155428339225),(780,4582844745842440205),(787,1007241916823841294857),(789,13490529017933),(797,1182753896725525078048427),(798,3970675989000041097),(813,28642194053),(814,23376048437785),(826,28494047261),(831,33887184549),(832,12815647305127461),(833,24467501596),(837,4582848594143644188),(838,64071352),(839,23123008137),(840,2237698376816675337),(842,2347283595326082005016),(847,2327320646501743480860),(848,8918370117568660),(850,4512271783120169637),(852,4403127724828609172),(853,3608801141111926793),(855,33737496207),(858,34140095039),(859,34140093980),(861,27832958609),(862,25012239900),(871,8597240910524981),(877,16802672181),(894,17479759330844),(896,16937804199605),(897,20080191621641),(900,26887395977),(906,24199113355),(909,17545385771066),(910,31595525805),(911,22853754925),(913,14183645094428),(914,3840668213714445),(915,12814753959548972),(916,14246713302148),(925,8744170973721),(927,3608801141105637385),(936,7009926146103710212),(938,3662869445675231742980),(941,2079102966554844799113),(942,13837351069831),(943,1182643179879544151154829),(948,61429389),(949,8742965903928),(952,970295055908102478345),(953,14110078868105),(954,2003297547340237321),(955,14526144879117),(956,4006810751190003367),(960,9331500584570920),(961,14179207291023),(963,3320501209032574985),(964,12736232770197),(966,2254868677379134655029),(968,15418035347593),(969,4565750925159393954),(970,26486054541),(973,3912694289944073),(974,24869935753),(980,10876906703889),(981,39879225),(983,15695472822345),(984,24870457964),(985,16795923720277),(990,496596367879752055524356),(993,33201943710),(998,8527768478639762),(1001,2002345645007969798),(1003,3912966606966287),(1004,3699312110344713),(1005,8987501374291609),(1006,4511425430014730381),(1007,26343415885),(1008,4059830089179527765),(1011,4512271783119112853),(1013,3680292820192604173),(1014,14177456371727),(1016,7612424369023112),(1018,1533938090377750545),(1019,586227181937647821808028310),(1020,24199113351),(1025,1092918035609064217845897),(1031,16797136160921),(1032,14179335478925),(1033,1894190602793263113),(1034,24203309113),(1036,8601358580244),(1037,1792762621682010100868),(1041,13766483842697),(1043,4439367421643797129),(1049,6146152361876272652),(1054,539329297475363698656260),(1062,11704634202662),(1067,22860046381),(1068,15836136690850),(1074,24471744569),(1076,1967161272925441551),(1077,22048448557),(1080,13080635981883),(1083,3418391465720888),(1085,24739661865),(1086,12666706907689),(1088,5992632336800270),(1089,22860058669),(1090,16654587995195),(1091,65903244),(1099,3320501222080057897),(1103,12530075127975),(1107,6694666069629477),(1108,24739123241),(1113,1967304210646059524),(1115,16868813154484),(1116,13766483843721),(1117,4042273696305664017),(1118,26342367817),(1119,27692703373),(1120,11704351644205),(1121,11704360835629),(1126,7261820012273293),(1127,12667243753517),(1128,12674016471191592),(1129,7893003712143405),(1130,6676131619342),(1131,34022738645),(1132,7931148401453197),(1135,114784),(1136,15416021295149),(1137,17418698454711),(1139,13078081647246),(1140,53819020),(1144,8918509842419877),(1145,3970782161138707109),(1146,8605794601016),(1147,13378805566839341),(1148,21511606289),(1150,53840027),(1152,4159741348588052),(1154,4546675211071672841),(1156,8072368540183188),(1157,58803808),(1159,7610840062128661),(1160,17414669806220),(1161,1699662412336236350989),(1162,586227236880787430946968708),(1164,8670640303837831),(1165,73744),(1166,22183746186),(1167,51462217),(1168,30648912525),(1169,2338024973927742794402),(1170,11013389038097),(1171,16996028190855),(1172,4440873385348614),(1173,44335148),(1178,23123270279),(1181,10527769230595599),(1182,30106267756),(1183,15759890534567),(1184,7614348917024904),(1185,11842745355919),(1186,13764334261897),(1187,21516592782),(1188,195),(1189,13766353039497),(1190,61710025),(1191,23380213643801),(1192,7895466451959825),(1193,25854117965365),(1194,51449929),(1196,27686410889),(1204,12734748232836),(1206,4439473181720914057),(1207,12389929204245),(1208,12655135050261),(1209,4042487292416270912),(1210,1847705899546810028072),(1211,6669957607950),(1212,9776985022985),(1213,26871103529),(1215,8744178071637),(1216,17078463032),(1218,23381421627977),(1219,52465729),(1220,44073512),(1221,30253334670),(1223,34274632863),(1225,11703821556232),(1226,2996170166026640392),(1227,14592593963652),(1228,13150431831719),(1230,6891571705206554138),(1231,4006810751191577271),(1233,4582702765372094481),(1234,39879192),(1235,12666437445685),(1236,11704364767277),(1237,4583126770445203480),(1240,8811238056861839),(1241,4547101271830858304),(1242,51035567189),(1243,16792291452981),(1244,8598134801377333),(1245,28494047296),(1246,3535612483677987336),(1250,56524821017),(1253,11772274744966),(1254,8877339882586648),(1255,10874740047388),(1260,3681984076846471689),(1261,58040006),(1262,66123841),(1263,27835847321),(1264,8986886527348377),(1265,13764313227785),(1266,8950595631219263),(1267,66649153),(1268,59045953),(1269,24997823001),(1270,28507699805),(1271,8846147426546359),(1272,4406440639098925),(1274,12529533219368),(1275,14585607520830),(1276,41452062),(1277,14179201261190),(1278,13479371376657),(1279,16860340898436),(1281,21516319297),(1283,14585607520793),(1284,4477017561006645),(1285,3283097343602997782),(1286,30252817035),(1287,53516353),(1289,5848679856665),(1290,21244165136),(1293,13484350220555290),(1297,26885001246),(1298,34291154039),(1302,6555159491000859),(1303,7612285319457925),(1304,25002275856),(1307,28495620126),(1309,55617601),(1313,24471700025),(1314,15483263021589),(1315,47219252),(1316,48792122),(1317,12462156493459),(1320,16797773346837),(1323,7930736203600519),(1325,1040815063454715232980101),(1326,33864349726),(1328,33876932686),(1329,17416820206228),(1330,12790420748315),(1333,17342305990172),(1335,3608801141102486025),(1336,13837224194693),(1337,32944007348),(1338,16798344123028),(1341,4404718347760657),(1342,2255218755849443869),(1353,8917407642248365),(1354,7892315703394332),(1356,7191368841854993),(1366,2272956226264746774166),(1368,17557215627426),(1373,1792762938340823075972),(1374,2742593294481255964),(1375,7506939974074009),(1376,4404724126988820),(1378,34157427836),(1379,4511848055746156715),(1382,30106239006),(1383,15483263068296),(1384,3718150381540245521),(1385,45122092),(1386,34132786206),(1387,30112530486),(1388,8744173058585),(1391,43139514908),(1393,8602976021021),(1394,1895035233745506820),(1395,2273100658525167760019),(1396,7506731262612614),(1398,4367591990727361676),(1400,1173496520982939841041),(1401,153668442904573770420959734998148),(1402,17414661163673),(1404,8744173077017),(1408,4042837755453055112),(1410,12875151530143),(1422,34007250078),(1491,4006810747158736009),(1494,3608232679766499849),(1512,1700095637231528856072),(1520,11429486858281),(1527,12666706935849),(1529,33887211220),(1548,23124058253),(1554,3970782160059717797),(1585,60661453),(1627,25684423319),(1632,8918855859934362),(1633,16105367230093),(1634,22048460845),(1635,34022971563),(1636,8918925383140514),(1637,5439181568529),(1638,17205419666067),(1676,28672819223069),(1709,17411173078170),(1710,60666534),(1715,27425577607),(1716,27296102066),(1718,17487963212982),(1719,3970675989006332553),(1741,17209580414122),(1773,33612203674),(1790,19522378803217),(1808,9861873191365649),(1837,4439155489703537726),(1842,1025597568283200200196),(1873,27836879495),(1877,17548210687135),(1880,14251556697778),(1881,27418237575),(1884,10464720618015),(1919,4006810747158736015),(1948,34274623118),(1949,17553580441240),(1952,17553579392664),(1965,1967304212929861669),(1970,1050361397559745684778133),(1994,4439367835573112470),(2024,1163753641889579661873302),(2027,12528184492607),(2028,14250072158865),(2031,26349742085),(2041,11152187264132),(2047,31599203498),(2051,28373783692),(2059,32797442156),(2077,1163753641889992114262166),(2078,3842391704357389),(2081,6486386625819269),(2084,34274628767),(2095,300133809801981360538639487126),(2097,11565311006345),(2102,16791486146613),(2105,17419636415130),(2114,30252831884),(2124,30646815369),(2127,27021086853),(2133,42966733337),(2135,300138674135202012910626620570),(2154,14181755332240),(2155,595841901650059670799327369),(2157,22962928652814),(2159,14872049150485),(2165,28642218636),(2194,7436363459012744),(2223,11757019067589134),(2225,14662395310739),(2233,13837352907400),(2243,15491462938257),(2245,12874877315219),(2253,1569904771330367199652364),(2254,3699789372880132742),(2291,24869412489),(2297,4006810749443854503),(2304,23123008132),(2315,17078452798),(2359,8740416814139),(2393,6678151705108),(2436,7506939974070934),(2452,28642219209),(2489,1660424740075221524),(2497,34273575071),(2507,7262022546824845),(2544,188203),(2549,8744173075512),(2575,8949980400266382),(2582,11016497345166),(2593,17078469182),(2606,4006951489215751851),(2630,17418830579852),(2655,17350247147173),(2673,14827767981174297),(2691,16174089332370),(2692,8989220294964366),(2724,14038809517709),(2741,4060078514257870489),(2773,9356202758673),(2776,33325627),(2805,27686674053),(2845,32931145365),(2855,17061143583),(2898,16792295131189),(2899,1792546660211482237577),(2910,14595961948700),(2911,7261744984563337),(2925,2254563524284368098438),(2926,31455794831),(2945,7755220623109253),(2946,32927468181),(2947,28367202948),(2953,4476400696325663),(2954,9637524167180),(2956,24268717169676),(2958,6669957606414),(2961,27687461007),(2963,34011454148),(2966,1182384384219665763208324),(2983,1857435438436982527108),(2993,34273574542),(2995,10281059184822788),(2999,30646553225),(3011,13766481745545),(3018,4042487003575779345),(3030,27691655311),(3041,8743765179417),(3042,8743765175833),(3052,13837352907399),(3064,6678160376382),(3073,15487022740110),(3076,20080727443981),(3082,17548607042193),(3101,17418833472196),(3105,16655125669509),(3106,2338024550336445880971),(3109,11016496290955),(3110,10947105727117),(3114,13248582150009364),(3119,54336651),(3122,17078463038),(3123,2291247827745276457),(3127,4512232880379357354),(3135,7191376240384649),(3142,20031259221),(3144,34020880053),(3145,42966742583),(3146,16797807241881),(3148,8601357793817),(3150,30239171103),(3151,27418237485),(3152,22859028525),(3154,24877542025),(3155,22860087341),(3157,6520674013221508),(3158,20217633197577),(3159,13971298000521),(3161,7297067600912013),(3168,16796192172697),(3169,8562884265209494),(3171,19261468982809),(3172,17062721049),(3175,3898336708722758792),(3177,54343310),(3183,16802687508),(3185,15146924716692),(3191,10032985236584977),(3195,15490522110117),(3196,30254907025),(3197,8601358580249),(3198,4406166833360925)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (packedGroup 6 0x8f9a5162a68a3a2c6835600680220098cb62f2ab76aed82fe2308a7a35f81ba1ae9b4210e87a21b8ae06007a59e1f2847e11ea3e612781160048e45127cbca28e99921278b8a103844ebbe411704592e51f2cbca0d5ae061dd85e606e46bb1ae8c5e33885d91f1cbca0d5ae061ddce9a124474f2bf832906ec2fe2f29b420d58b1a10e87a229e8d4e1d2abb6adda51632da59e3a68e8e1ba998a1d381ba00496ca5b08afe3b541bb5ab9912641990206e8a1a7c0474f1d380128e180121309dca832876a2469b991d3c74e1309dca832876a24697891dadeae83489a283246eb6579df262696da5b596de1ba96d11d3d6a25c9972e5c797165c686eb2e58a1ac3346e32f2835610e87a21d2ae062f98bf20bf8a7a3538bca2c6abb6add9b4232d84921799c3e2fa8bee2f99df214396d65b796da2e58dba8ff46bb30e82e226046b71f8874510ecb1a10e46733b781c113cc186a81a2fe2e2412f1a5812d133c05a80b446f9bd9849117ccce459443b0bfafc9105c4161659ab510ccbc6407442f2c68f8aaedae56407442795890aac2a441b2a885b10e1dad2270438304aae690acc2f20ac43774db96e10d0c6c20ab86b1029c15a09fac0a029433b2ea92fd0cdcf82acc42d736e8d62c1fa8450b2cb0624242bf1a79bfd0a6cbf6069426734f96c9098c5261488c3e00b8641010c04200a801a00e8141089c8e27584217a508385083c642b5241d770483022c6a672c6086c21ad8b5e21d84e604b8eba050dafeb96412f1a48d5229f4037186873204b8036bb9412f943859a165861a1d8812e1ab86b20c182f6365922904be50e165a5066bf84e613aa3ba82f40e72bfa98a86f9581019c02e13340534cb86c1012c0120b28e8e68982ca04b804a0198216014840ebf1814211b80e600481d60898b1a08342277ec822652f8e8ebf1833a544404b04b821601981420398b9e2fd8012012824a0b28e363a387c607e83ee2858c06423904a0a68262087826601981422c68b9e01283ee2858c06423904a04b8bf609282ca1f181fa0a680e60048e360858e8e098821ebf1820f0839aae36d9b050a6c3ee04b81420b28e8e08580521038a3a2fc80122d089522558b8a2f19aae9909bbd098efc682a9aaa6c08db66ea404b012812e085806605081d600482623a3b02a54494be36dafc653642634ea8261085c0660508b1a0d380e62fd801296783027e58e3604b9c12c0a87c682481fa061821608ba5460a690f24298f0a0af929a9b192929758b5a484429b050812e10380669679f9638c821611b8bf6c0a87c682481860d388369a79c12039801238d8b1a5449196536950243c82d2424909651c9a3242aa96e65794fe2f6a4a5085c142019a59e7e58bf604bb02a1f1a09206181fa0d38e329a79c1210380e60048e362fc8b9e012821643c908e41282d20a683360b58a3a640a2be86d8952c2d84190cdc142019a59e7e58bf604bb02a1f181fa0d390f2085829a039801238d9c12824818601282d2425902e9a783022c6a6ae0cd82d701981429679f9604bb02a039801238d821e2fd87c607e82d6085433743c909642a8afe2e780126c0a7be46a8d4e95084190a6c0660d3814203980129679f9638d812e7048bf6c0a87c6824818601282d20a699090b4cb1a404945eafa429b0048142019a59e7e5812e9a79b0a43c909642a82162fdb02a1f181fa0398e36a5b91aa6e7821e6ec421705080669679f962fd812ec0a87c607e834e8248e329a7840e039801238d83022fc951253695062bf90f2423909641290aa0cd94fe7e7821e51c95029ef8a0653e8d4e65794ea4fd859ab01a545050c1423a382c9050c1420b4812e2fd80667e5b02a1f181fa08591aa21a42170d0812e019834e7e58bf6c0a87c607e82d20a6a5462b58dae2ad80e60048e367048e321038bd26edabca517a69e43c90a63c2909642a8afe0048216099d1aa6ef42170048d6208581b2099434304b80660d39f962fdb02a1f182d20a6a5462b58dae2ad80e60048e367048e321038bd26edabca51790f242590aa36ca69e2888a2654c886a6ef81360dd429b0049a1e04b8bf60199f96c0a87c682493f6030834e004829a1e9a5462ad9a26c4683d90a6c12e2fd80667e5b02a1f180c202a834e43c909642a908e41290922bfa092061931e17ca69e70482d207e8e3220d80120d0944a0a6991673f9266497a872c6f8376378807622282c232c83810a6d0f2425902e42a80e60049f9638d80660d3a6ae0dd9baa46a8b260a64377c6faa620ad874a8baafd50d0db0a6f3952e64242d304b8bf60199f96c0a87c607e8bd6004918a46494aa0dd95122bf90f228ca69e358a872c6f908e42490964c794da22080760ad82c241290aa17c8dbe9ef8de251c8c6e25194fe0b4890632c90720d083825418dae0fecad6951438382a8b422588966420436b1a6868e3ae433b36d94d90cdca3a82aa1b6254b0b654043330be87c90b2c1d60cc426b11b88f29d04203a3c88bd) (packedGroup 6 0x3c7c5b6a4941ab16d81a90e4c5b60e44f13506850d3c2c5b649f4efb16da3d53bdc5b649a4edf16d9c8d3b5c5b67304ec316d913d3afc5b63ca4eb316da8e938ece3a1434e7b821850d2a0ca821434e5b549850d395c5b670c4e4716d9acd38dc5b6c7b4e2f16daa51383c5b65634d1f16d8d1d37bc5b660c463b16d8639377c5b67314dc316d902135cc5b64a14d5316d8f1134fc5b69cb4d2f16da401348c5b684c4cfb16d8ebd33dc5b69bd4a03280850d334c5b6ae94cb716daa05324c5b6ab94c779b3850d317c5b6a6c4c4716dad41310c5b6aba4c3716da7f5302c5b68f84c0716da351300c5b64284bff16da2fd139c4e614345d7175850d077c1de14345cb172850d173c5ce143459b166850d074c1d214344db136850d13dc5b613d44ef16d84ed168c5b616845e7179850d178c5e214341f316d81f116bc5b616b44eb13a850d177c5de14341db076850d2fef0967f94bdb0a383912f4e18e377a1f52d2cab22b68ad67e846e3136879a1ab440310086e12d0cff2b0b404f4a4804d09ad29209a4b2f4a4a3392c0d292af242d34a482d1050d2920504af74a495750f9d2920f94aa74a490352a8d2928574a9f4a48f251fbd2921fb4a834a495e529fd292ab54a774a4af91281d292a124a034a48bd924bd29224b49f34a4ad4d279d292ba749e34a4adb526bd29249149034a489011a0d2921a049ab4a4a3b9138d29213849934a4a8fd260d2928e649774a4ab85253d29225349674a4a775258d29299349534a4a5d5251d29248a491f4a4a2f5241d2928ae48fb4a4a2f9237d29231748c39f5979522fcba6b2c465b196a572b1d934d224c5567f441cf4a481cd0e5c64e4dbad4a0ab830a0e5936d223d86e00496890e5c39695c488b4f29a1121fc5d68d4487b17585627304877016a071209c4b612e882521ac01247548334b1801247748271039ab51f4c4b612e88021fa880e4ad47cb2d7ab5d1f1d29212d90b512ac4aa5b847c38fcaebe3518e651dde4764c246bb2439e4d176c5da1ae473b601acca68346e7200b1851b8c82650da89d1ade8f2c67460fbdaa8da4578d4e958b18e8fa45ef183ad45165c93224d8ae1142dbba00497a50bcc0125e742e336288b632442bb1c387021fa42b34988012476404f12daa99009c0260d58b1a28e8c423118dd60aca7e22da8b6e0b8a2c60ae87a20bc849e165804e14786b5127c7f61bd9ab50bcc8e60bc42bb0ac88e60ae95ea0bc851605185850aec2e200982b228e8b1a0d5a7e22daa2c60ae8b6e3758c4230f8c261b8871a1ad42bb2398dd631083560ae874214781420bcc73617b42e30ac88e61cd8a3a2c683569f88bee2fc884ab30acf50accc3e967849e0bc82b20b8850a19180661dda7e9142c6e60aca59e2f282f210b8dd63118c4200983562c68a3a389a2c6142871a1f386b61768ae288ea375142ce263758c42050851e23d86b62b842e31b98dd631080260d58b1a28e8bf22b888f60b88e268b1882e05042e3009835628e8b1a3758bf22b888f612782f205482b296782e230faebe191850a0f646e70bc849e17b450b1bda1a90acc49e0d58dd60ac874628e8b1a0b88bfa2b28bf21ce9cdab30877672d42b30bc849e17b86e61c18dd63118c4200983562c68a3a3a386b62b888f60aca39a9d088490acc0260d58a3a2c68dd61b987061ad8ae223d8e8e3118c420ac804e105850a21246eb46f804a5b8450b3118c42009835628e8b1a3758ae223d804e0bca59e2f2842e30986ea176a23a8ce8e5e14246eb30e80260d58b1a2f285ceb6ea3ae45084660eb98d11b9c2f21278dd63108c3e30980260d58b1a28e873e9058b6e71e85ee0ac86e35799ab50bcc5e23a6849e1e88dd60d585161cf82ba967a7f60bc86b629e95ea2c68e5e3ee86bbb08850f569995d0bcc49e3108c4614595ea1e885860488dd60d5873e0aea59e9fd8b1a28e82e230f8c260098bca0bcaebe0ea804e38987d21adb08a2e289722329352657850e0048c565b546b72b28cad127c5ea9678bca10b8b1a28e8dd630e80261278a7a63486b639786ba2b28bca28e85e6563ac2277c96cd1aec3562b88b6645046b70a4828e9b2449f0bca59e2f2842e30e8c260098a3a3a385e63a6849e23286ea4078e5e1ad9c3e3b49c3673846b770c87c1142c8ca407449f3758c463108b3e013851ebc7447b004811a59c42ff5f8801259b41bb4c498a9045c04a46f4027045835628e8b1a1b88dd60b88c3a96780220098bca10eab76aed82fe23087a229e8d7e06ea3e60068cb61ae8bca28e85da39785b22e28c761ad411728e8b1a0d5801a008802632d8bcaaddabb60bf88c229e8d7e06e86ba1b8ae06005a7762e2811627d8286b0341172c68bca0bf8a7a06e80222308d7e0098c5eaed8cca045835610e87a232d85b6945ae0639085e63a6847ab1e80121f1843614286e511ec47a797a2168388d22886447b78ca0ca31c8e063df8ec633ea1e9045ca3a9678b1a0d58bca10eabb61e886e2)) (q (packedGroup 6 0x27086da05e86df02581e11b6ccb6842447b6f08a1e6eb40ef3a680ed0ffda422879ba10e1dbbe2879ba903bcbf63a580be1b980a6b718da203b838509ac7b640a826903bc0a60c7847e0c48c0e02f8be60ff85ca17887b640a936e5c585ce9f780ee7be43ff32d89ee27d8abe23cac0e13c438702f80a6b719ae109adfba4db92de5c540a70c780be3a58be62fd8a3a2ee8b123a6a33e11f826a0ff847aa3383861d183662b88dca1b78e2a3fc85aa16ca6461b685e2ae580a6901adee40a870206997725db96ae330a1a11d1ce9a0c7838611ea8ce8cf847eae889fa1b6adb91b9c1a651046db27b89fa1169ad10e1c47aa338b122ee831e09a83fe8cf847e28e80be2f984b61b689fa061822eb03adba13c845211695d227889020e19ad28c59d22ac386968f48b0222c808a178949e1b992f615046e75ab990264195924faa5c11b6cb122ee84b648482f60c18b0227e447b2c48bba0c7826a8cf847e02f8e9612d8ada2b588f223888ee11e8b7e32d8ce227a897a8eba8b699187ce14b86da574aa9648488dd1b6ceb61eb85e22fd86e619b876206996ad11ec8ee23888f22b58ada2ee831e8cf847e28e80be3a58be62fd84b611e86da10387da2e284763378bfe1f985ca17890de05687461ec89621b998aa1d8ccc215046e7069976d1b6c5b2337ac1227d447b12d801a00e8186394426b2ee84b625a89c2b13ac5222e8dae09a8cde24785a63c485b10c7c31e25a847a00aac3911ec96a4e589f50c7c0be0c79a1e02f96ee02f980a2ee8e9602f8e9a685847a2c88bf60fa9a2668a905e1b68dfe67599f6c2c8356b7881a6183c3021d89212013431f3a680be689847a3a680be3a59a2a36e8dfe527980a18396ee0c78356505460f37f8dba2f78d622bc8a4a68596ee427a47a41783ea12a99f6675898ea70861a1e78f5a45682b698286e64ce447b1dd80be1228e9a1789316122a33e4dd949e061adf283faed2b7b88c611e8d62183986e5dca46e58b460f1838c551ddc48a1dd81864c5477732dac391a0cdba47a460f2879a1111edbaa6ef936654499164829379080e2aa0198e5102fc68208081863ef847ab7caed239d8e961e0adee1838bba23188c22eeadee3a68e96303801202f95aa5a5888e5a394461dda84502fc01202f97965ea8a1e31548c33a68012514942a30380bd183c68206182023ef847abb4adee08c80daa3385aaa538e9ab7c8e961e0801217885ca18388c6230942e5b196b659b96b25af8a1e22180be003a205230c0121e08a9a24288c228796f5230c0125e3878a230490b004878a242460fb7c87822c4a33e634800e122830218380121deac6e5a84fbf39d8a9511ec2021a0828611e423700495421e382353d5cb5aa644e771a082020618e7625aac3a09dad5539dc682080818683f827611e498b004898a5f1499b333899a7ad46831a08d1732d89f52e9c01209996f650cac565524aef0c0843abaa4783004939e5c246831a0a3ae27d468327e8ada2ac8ad62f98abe1789f2a2388e9a0808e961a0878220087ce2d2874a183c60e4f347831a080121d0874a4f3939e183c60e44f468300494865c297067eb860f218ae163fe426700496725c2970618380125c1970a5bfacce59c423709996bd080ce9aa8980123a593ba0808b2211f834e09b8aee305a33ea7a8b5a2d8a7f2200a99244482361a0867a5159a4e5e68d164fe468300494aa690978e2878fbd19ee7d6487b071080ce9600482025c2954ac6496e9080d3ba3a5820219e868200496fe5c296e6205a7d51a0c0122ee8b125c2954a17bc5ee5b942031038e9612da646061822e08086820e184e7004970a55296f639d84a90e1c9e236587ed080c82e00494762e98af23d5820236e941247a84aa220861a9839ad20e1a992b5e42033d58d62991822e20b840e00484b655b8782978972e0ad8f26186a31641d859a9839ad21f196ca240ac52139820243786be69390a2321a82695a979944fc01252e97d65b1afce5e5490b2a3942e51594522c18cc237f8909230c8c25e651331ed861a1ec4d87361b129444cb2292f8c167eaa22e2d6afad431c04a5ab50b726087f9428cab69c450832aa928141dc61a143505b186879e1ab50436c4804a5cd503b543804a510503740d94b6053503703094ad110da2a675980a4179a2501bc90e01b8c6e11050230ea8499110c99e110474720b8745098c6fa098501f0b3929e8b39bf93f9db5a00497613f1c04a5ba4fbb6ad87f620b9fb53e3ca061194f838c5a8362104cff30e896e26441cf17985ea30181ce33f91fac264cff17a835b30189c9073c5ea30184ae0d8835a073462fa66862e23746ab1aa8cfea034f4b31b89165724f472208f3f9209ff12f6cb9293745b716d8bd91b8c5b6661450f1b8850d3cbc5b66634f2b16dabf5105c41614344f316d84f1013c04e143446f16d846d080c2021434b2f2cb850d010c0421434143050850d075c1d6143403700d850d3c9c5b6582410f16d810d) (packedGroup 6 0x69c21e3a58046092812e0d78b1e0e08bbe03e815e078897227088a610280b63be8be6348ab1a2ab8ada2398cfa241891e20096ee2178ffa93696eab4f9709057ce9a47489ca44385da9b788a622a84ae34884fe7f9ab1a1aa8ad6239862d02dc0462c7824a02d897200881e102dc012011812e8ad821e3a68e9609b84362ef89862fd89c2994888233a81a602d82ce06b40fb32d89ceabfa301011ce9a087826e178826a3c48b1e04b824a2f98022097a6460d980fa09f8046175874a0ca40fb28ea1d622886e5011c21e097836604ba6462c78f120088e9a3a5826e178826a0928be609f85d60ca833a05786e603e88a60118c5a366830e1af415f2af8a42135893a1af88a636640fb0d9824a1b988a605789067f98802a0382b60dc801208d886234a900203ea7510dcd3760dc955697897810dcc3724dd415fb05815e1af8dca366433b0d984ba1bd87022a98852241432b20c832a74586ae229861ebd4432b135ac164cbac0a2d2894909fcbe684289ca4438b7225ba3ae1768feea37862237286a27e8425f2c78f120088e9a087826e178826a04b824a1ec90ca097836223a893a22888a6b059d1648e91d211d880209f93760dc96ed09fce963a680124f38d2a0ca9705008c02200786b5097c5e20878e9a3a5826e43287b209a8f1204b8b1e0928bbe2f9814a250894abfd88822298ada2b58abe23988322419fe6200844e2108f821898aa20ad88fa38085ce1728d4e117825e004823603e8d29097d376b7291eaa4b8baa5e0412f0ce85e2087826e092827e04b8c1216e825d17cc53e77a45bb2a1919a252425f304821e3a6826e09f812e06681fa2ef841e0978efe06e84ea5bc938a55244eb00481ba13a95b6684837229c937513ac1ba11bc78a1e495b50dcc01256db132689427fa3c827d04bd10e087844a0928bbe04b8b1e4d8894904bc33a087826e09a845a0dc89ca1128452107a3662c4812e8429ad22c4821e09b826a13a84ae25b8b72443824a2ef8be61729dfe4d8a30611bb04e37588dd11bc7b24329e0277d9de21ef9e110dce10a25b8bbe9f7821e09b826a3c4824a17684b6b9185b26b4861a44c8372107845f09b826a19389864329e2275d9dc6787806a11743732c7b19d0cec21e09b824a2ef846e317833a09f835a0dc85da16e84b630e8c4a57645bb3178c0a17643730928c5e273a36225b8372107c24a1b58012537437316a85b90cec24a087846e317844a11683720ce8bbe30489ca273897232d823a17683828d941af06b841e8b38cb902dd55658c964246d91ba02d963d11bc33a092abd50fcd776284976d0dcc33a092abd62c48a3a3a5824a2ef8be631783722e2896e0fc87f61768e3611b8c06228812e850856215d8d6e1cc81ae7b09ed61ef9ed10fcca3a2f98e0d0dcc24a317910d0cec96a0928bbe0ce8a960d1c096270433b25a8bbe31789cd087c21e0928bbe9f7896ac599c210b6c96a2ef90350b0cdba37f8bde2c2837102dcd622bc8a4a28c8dba37f8bb606b833a4da889e0df9302216913a45291460ad82da0b0874a2d183f2936906a39b8a523438d0a31b80b641e8d2628d85f298240b7412a5da8af80b61b48ea60d145bf051ab19115d7960049ba9087c4563a6821e68944573a693ba087ce9608793ce3a5821e1e0a42d087c24ab4685be115980a5bb8e960879a29180c126a3c9fe5087cb2243f905e4b199d667d821e6878af2358909e12a94e270487621808f111d8dfe61a0e3b60498949115da12092ad1a686823e11545bf092848a8cf85be17886824dd95b6358901e5bb468375c93f116fc48a9fb8e963a685be4e6832a4f345bf056823eb4686d676245b77d89f767df9f7a33b85be7d6857a1589d9628b9f5d130df621309f7a16f9f59130c57a13f8941115ca127dc44275ec8a125e3432b099931257c8dba2c387861098dfe004826a980a156be2832a4008d4e9588456528aa6d109c426130445750f94aa1159439130c0122efb1f28c384c257c96bd130c01257c978e0418cc278d42673a68265109c426179a8f205280c6ba08dfe004af86200880ea2d96e9109cbbe10987620a3a0c616d44272ef8c0627289c225c85b509ac7ae09a829a109954e5a887921eda0ae454a18a86390fa1719cf27b844270a6826a1eb8e9a40a87b61a0a0ae22e84c20ad95425b196ae109886522ed36e7488da109ac7ae3a6902a1ed826a27284aa1a0c6829018c868dc9be11a0d36eb5283120abab9d09ace9a1eb8e961ed902a22e888223088a20c48da24db826a5ca97221a0972d09acda20c4801233aadc609a48c3179829a23088ee39f94020418a8d0a6ce960a648ef17994de230c5e605687b640a9e0d22ec7ae17988ba05687b640a89862fd8e96069a18682ba1827838c824148e7e244975922ecbbe2708b721798be62c786e51ebcf8a1dd8f12179923a27247773e28f2a27247632738cb6b0846d71b58d551d1dd0675285be73746e7250893a9f48ad648c46db2ef8cb6))) (q (q (packedGroup 6 0x3b487f916ec63628e8a4616e927217b45bb2908a3a16e46371a786a217bcb5628e85b68d98b7227485ed16dc63616d8a3a81b8b722d5887e273460b2af8ac218246372af8aaa15e894918bc02212646236ef80125ea460f0049b05182ccae42c45ef28e8f6616fda4216f8ba271d45bf3bb9c5916ecc8a36945b72af8aaa24e451752395dd0d0c4560d082aeb5284a913adea67a386627a444e78b981463b744c3aa884a9127c6be83684a9115c6c2115445f4d384a9115d36e12a444f1ac84a910ff122251443b3a2a9a6334440b27b93f50fcc0ea268825a45e95190e2e18e1709ee10ddd23205243738638546846433b31f9fee8139cca7d143334409f790cae1f678e855a8634307384ae1e02185d90bdccb61f681f732d8cd207d85a10b6d48e5c542c3289ae32a51427f092b13d09dc022c4f426f30a8cfd09acaca2d24267389849d097c24a3f6414f024814d08dc0623d2421f20c897506bc276aa4407b01eb025069c7a60cc419312e8d3a237415f2ee946d053c64e3c640ff145900503ecebe17340b70118e9a00880b62c880fa03fb12a0c08d4e8cf847e057814e06981aea56821e0d58fe24b68db200494d639a87820648e72456a49ec1aaf9a1e296a9087c1a600880b603e80fec4aa33e0c08d4e11f815e05381aea56948606441af0c08d862ee8b224798c7abaa86ae3f8b085069c0b603f80fac4a8d4e8cf847e0c0815e053874a064c012beaa60259f415f004a38e475874abea414f01193d237f80b603e9c1203fa33e11f8bba28e8b220088be6053815e7eb81a6aedab76a11915a92781aebe783a21768e7a02f8192a2e41af2ee843a1d2a4b5069c0b603e80fe2f980222c88bba3619c12053815e4f4a33e0c0921228e98d22609fe606b88e616f894a521839e06941af247897e23741a702d80fe03ea33e11f9fae0c080224b68db2c07415f2c883022ee9212c4a8a3a0088be60d5879e186905a10e8aee260a95a9f884f618388f9053c302005802a1a098d103fce9a00480fe5c1412f2d79b3503fc0b603e80fe4fb8e6a00488021f4a79e29f879e37e40ff39a878237f8046004a846456916a927900ebe7b0ca9c085e25af40fb02d804600493d22eb80fa03f812e3588af250497123f0ad7259d412f2eb80125c8975e359ad8eb5c88029e7946d03fc0b62c88bba30580464f480b611f812e053881ab6380fd053ce6a00496761e0ad8d04bcdfe00493e2c0f877a59d40ff02d847e4f4801259d881abda916a403a70217896a103ed3d2203a42d02dc0123a6970602d8e6a00884e502dd34a4f580b604bb1f203f801210f882e03e412f39a826503fc0b64f48b122ee801217b40fb2c48bba1fba6469438c2a4848d960618a3e0c182f6ba0860a5a78a725bc40b74f493ee00488165b980124f496fe39a8d6a29682b62068e9a004861a57c930254f874a18da609011c0125bd8023008804602d949d011ce9a02d9a2603e80b6011836e03f937656c80b65bb40ff02d96ee03e80fe011832636e8bbe37f83ea8a28b1210d80b63a59c5e1e48a7262b888903fc0b6011836e03f9376c7c80b660240ff02d8e9a6898bbe03e80b60118be603f812e120840e179a4be2aa8aba899ad1e20084f201688bd04bd5b25a040ff03e8bbe02d804603fa30e5a0b1f661540ff56c82c25db40fb03e8e963a6958903ec0b6011836e3a58bbe03e80fe5e1991a2ed879204b987e8c3b1f26eb838a4dd412f1e497862c3836e2efa6e650982b64ddab7a2c48a726eb40ff02d80223a5951503ec0b60088e9617a951502dce964f38e9a3a580222618ba63a680125c180b6c7c940e01140b7004802250c404701180223a58e9a26180b609b8ba502dc04600480223a58e9a26180b655a956e2e98482c7ca4be03e8aba200880e899955102dc0460048022500404700895b6b159235008c21e09b804656d8046008a7ee8cf8e9a3a5821e09b937602d84565db95b26eb40b78cf93769fb824a03fa04276b8a120b6977653095b26f44047087826e00880b601140fb004935502dc0129fb824a4c380b6492954902dc2dab5f4047087802292f8aba119840a2e0ad5e200ad1e4a3a7ee8cf8e9a3a5826e0928bbe01191d2270826a056823648eb0d202588cea5c86be4548c2e3e640472e085e247486de270402302d812e70880220878e9609b80125be970a552b19201140b7008821e09b80fa02d93c678c40b703e8e9a087826e008812e689824a02d841e09585e21b685b62469f7503ec21e09b8022092815aa3c814e15e85e23bd86da17640b704b824a02d853217886da1959dfa78f9d961588cda0609de502dc21e04b9c2200883f23048e9a09b8bbe13a40475ba96f25c2954a99188da36e95e25b940232c780460068021011c21e04b8046092835e2c783822ef80fa05780b63be8e9a09b8be6078897210289c299488a6b0681a61d18cfa06b8da213090ae0958656160837506bce963a69d16160879aac68ada23989062478841) (packedGroup 6 0xa6984ea0538ad61e9840a79d848e0ce459f127845635187d219144971769c3e0078e9a43583af3a5802232d809e02980bea6489f6527838611e83fe358837e311880206a437f0df8785027c0221b7809d06accb60c789ee27d840e2b68abe13c8c0e11a409f527841e1b88a0a685401f1768cb670f801e06a865202785a23118cd206383ae3a79982b0691ce18d43afa8487bd027c01e06a8496027868a17687e20ab8cb60d7862218d834e06991ce2938af63c180c2161409f17681aa12587e21f9801e0ab8cb670f84aa13a8e9e99e998218886360c590d6907809e02089420eb87fe1de85ba52744ebb5b8e89125e60e8a88e9e4c7863506ac35e17681aa16887ce113998a23085aa30a8bfe0079c3e18886361c287a620d84aa3a787ae99e8962ab890d625084ea0fcc91a2a341ab007835e176818e06181aa0fc844e8ea862218da85a40885850fcc79a1e88e2906ac03a006801e0d79c3e17681aa11383f2125896218887a60c5449717685a6113801e3a7931e12588090fcc5da00e81aa1138186063801e167883e188870aa1641ab1f3aa0e169401f11588c20d7849e1768cb670f862218d834e1e987a212a8c3618ea7ce1f987e2a2d8b8a0618c0a06a8c2a007a1aa4a690d627b8ad6a698e9e839ac3229e83f1113ed4a11346770ba896a08f43f30fc86767c44a4f12d89ee39488f21f145af1bd87ce1928c4a16b494f2c6ab7624b470b0eb8499150c94e119870a21044d71358541290e0b2841853e86645431508a425e89dc5290c5563c3489380a889276a44331569fd10c2c30a10c8315048c07e05c812128fc28e0d74a378fe89de9f08c1d286d2768fe49eb30f8c2e259a679278c05e3de49d32ada99d271ed2212246777ab86767a249a700e8cb607d8bfe1048b8920ac82a208cdfa004804a4109be62088fe5263c6ba792a206245a20d1aec6ba791891a88246bb24486b925fc6267f9433b8129fd67ef833925dcd7e36288dd258ca3a2f282f5247c31294e8b41242e06e9fba365241cfca16c49033198f35198c5e21ed440b32d840913ac4ea0969da6768866276f44d7150855213548fb685a7de68648ef2719a21236c02eadc928d230c5820d748bf02c8ecec5648bb49598a9227da22222c04a5bb487b21e83f6516487b532968121dc782687486f5cd97523f796810b2cfe65f4979238582c9219c0b6515485f6b68d3245b485b7f9818e8c948533628d7e00988dd20bd91200496c1205c1b22ec8feaa858886419471f23d871d1f4c79a19247bf2008d5a20747af7729e061989e411ade2a21f0453b14e86b51b6cade2ad83923ac83d91b5d1761d48a1a52045fb021a13d107c5fa1b6410710786d65028a8e004810639f479361598f653b9b4a8db9b511e1d7822cc97725e193dab92475f095875e19547630a886ae12a475f0efb14d087cd36087875b0098da51d4d9224ba991d1b9d2a214246e36ecae2a6f346df3a5802200480b65ef945628297ad1b6d44206d97711b4c79e1ac46cb1ea820f0d0820e12a45f38619ee2864a18e489a101151c54640e453b17ca12214e9e4d17cc55617c46b71ada0dd0fcc6ca78b83f287846cb4ec899e7909d9e2939a411ade08e1529dcd1a7d18287f46837b09f0e3eb9f09199cb5a7ff4653873914e83046371248809188c49a202460f5aa8cc25d545ef1de87521d698e1156dda21569fe1170c5be124405b21d805a4c982567d445bf431991116ed5327434547bca8a26974442710994a9135c5461569dc10e2e18e0e285c284e438b0e29ecd0dec4aa0a8c6526f84207b46801208141230309fe5026c1227f9407716d82a201d857a0a3af0e48e40770a885d601d809a16e9081026c2a2135809a01d8a3a16da36674c9c3a0de9d4224596450a8c09a28e85b68d98a3a2dc8b5627485bd026ca3a29182a202682a228e85b68d985ee1a58f6517bca3a16da3663d98c8a964409b02686920c542a37528b722d58a3a16da3660a889d22dd85ee158860eb828e667169d32158ae0a26986223589d51183cb722d58a3a16da366274807618d860e7164637275856201d85b60c192960a5adad183ca3a16da366420860e74c837ac0d460f28e85b68d980124209d320de8fd517bc5ee2b08ac601d873e2dc8b5628e85b68d982a22749cf67449d1a1b29c5a74c9c3a2699b1e2459d4117bc5ee01d857ab828d1917bcb722d58a3a16da3660a889d201d85ee15e9d322b08ac61cf9c5a2699d1a7449cf618d86ca18346375ad97721d7973d17bc2a271682a201d837a2d590822dc8a3a16da3662749d32269955e004962d0a8c5d601d82a216ecc4234642a3175809201d8a3a16da3662b08ac67468f6674c9d127508c8ab9eaed6324887a8929c3a0de873e73d89161b295fd01dc5ba175809234b9d4a16e85d615d809213d8c2a3ca868617b86e27418d52b9e8a3a16da3663d99d527449c9a7509c8a0a89d3219980760db917270e407721b80762268ea240545ef2de8b76)) (q (packedGroup 6 0x87a805e09682567c29f7a0248d2d03cc03e017806203f403f87a80d601780627529d4e0449f0a00f80f20969e3a81285ca048857a02180c215f800e853ae82054a18e8738cda05a8b260e7858a77f8fa28468eae14140f301780f278e80d6018857a51a40f304ea11a01785ca03ca14d04ec0d60178062158946900fc1127c2a1ea035805e0189f7a05989de094803e846813a78e80ae3e985ca853413b12b808615a8139044c5d601740ff15e835d03cc0d601785d61f7816a7c240d7017853203c81ce7c280d67de8112094a1e903cc05e14c80d67de822678e81be7c240d703f9e3a017824e7c2805614c806287d832a152a11a27590de15980d68538c2685d87eab7084a6336816abb2949a16492ba7f180f23aa8fa1093c532089c0620d785d5086ca86acc41cf28f85d503fc53201780627529d4e03f805e14c8062021ae823d8837287d40ff43780feb424123326a1f5038c18611887da106406f0258f1d017c06e834806287a805e78e80c203881228f385822309fc687d807231c8c9aa058f7e4228cc623f890e054808a878412314ca0d20189d4a753a3ce87d853e84684b2437ad0a3148caa1c186fa3bc89f20f285da0568f06089adb9038e0d286380e2154a1f5038c12283480e27f1807201b805e78ea18e07380c287a806287d8c72326aece12a8f763df86c23c5908a33188fe243a1e20228c86233a9161f18a4a0db829e0b9412383480e27f1807220c806e0179e3a86381ce87a8062176807e048829e87d8c72326aece12a8f763df86c23c5908a33188fe243a90a878836e32188ce29282e5038e1f601b805e78ea18e073a1ea8348c72326821a3df908a3318bd2038a201086e0d213284d201a8d1e7c241cf030a0d21bc866a20c9fc602082ae1f1812217640e323f890e455a1e1017e0d2017a1ea87d8c7221c405f834805e87a806e018a1f631c8c9a155891a33190be3db901abb3864e0d781ce1768f3605ca11a15b80e286341cf87d80627529d4e0618c0a3118cb630a8c4a06982ea10384f23988daa2928a66226a1e1038c66a3ac9fc501be1ea0389f7a01b85ce853a3fa3ea8ff689da1f5038c1ce78e806e7de8a3e14c857287aa11a0608cca33680e1073c06e7dea0d201881cec4f9f7a018a1ea70882562779506004944d073c5ce853a3fa3e88f72381a1f501be0d201b85d906fc24e044c06248d410b23f915501bc4b67de9f0a059806287a8252277810a78ea1f601ba1e202281128638552034a11a15c813b080947d044c08a0189d4a7538582c55820251f853e846974e24dae1d042df7a87a9f0a87d8c7232685562468ee100fc0ba00f40d302e80d1035c686098406304481ce78e810a878a1ea2448942018827a7c2899e6e680125e2406301885ea035a1fe14a810a073894278ea1e287a89127de821a04e40e33b4a14d035c1ce78e810a878a1ea24480620359f7a038894287f89fa04ec9de68b410b0739e3a01885ea044824a04ea1f6179887e09ea0d27dea1ea017855631c80ae246810a3b6908a3318c96391852904ee1f601885ea04e9f7a1798c0635c85d904ec1ce78ea1ea2469f0a01585ea09280ae1798c06834855631c810a3c0a1fd018e11a01881ce78e4063018854a87d406317a806204ea1f6246a1e9018c0620178056878a0d221f9f0904ec0b217a824a0428eda422a1f608d879657288be878a0d231a80a23e2a2021a893feb41411306f81ce78e813a834a1ea008824a87fa1f6326891a1558c7249e8cc60db811106fc13a83481ce78e805e179a1ea0088986092828a7c285da17aa1f6246855631c95ca16fa11a0048d7206f9f790a2c1ce78e813a834a1ea00885ea09ea1fe7089f7a87d89de155993e01296b9073c296812413b17981ce87a8022261824a04e9e3a17a8776301a1e227280622448ed649ea1f63098c620db95ca409a11a0ca879e149413b07380220a2813a49e428b0a28359043cdee1b6a3d2043449744896bd102c6d61d4947a28999310fcc91a1739eae1daa0d20968e4e28a905643641c709681c505fc35248c83d9043f13e00881a617480923178e2e05d835e15e8576133849a0d3817e043a2ea5808b1a8d983f1043d1ce0088bf20ec810e25083f34aa91be01296f1043c076008809212b84fe323810e0c088ce3a0a3ca2648e9d069c14ec538496c4f802205391a6126834e2fc835e1d18dee069809626f81e2317817688e84760fc849e1f5859d0fcc49606980960788176c4f802205391a6126834e31784760cc89be2fc874688e90ae37b870a408844e19587d63518256518864a40e883a004ab6251541a705390ae125b13e008849a46987ca47ea67a069800e0cc83f2115919e4088656095903a1d980123a7aec650e43f342b849a3c8875e19589420fc9105069c496c4fa67a053835e00891a637b91ce05c8c5e3ac81a612784ea3a7414f0d78532125b13e05e8bfe99e85aa3128eb21278dde37b845616b81e202580223bd856e3a7afc6) (packedGroup 6 0x45cd9235385e203d82b646f804a12580f617681d207782b60198d4e364811603d85da0198b2e05a81de02a834e1a686a607481da397a99a29d816e0609022180846645591f9060c8f603d85da077806602a834e3a384d68d7851e45591fa6ad884211d416f45f92b2135416b25a88f208b89fd045c032485804a448920d03fc8021fa881d03dc5da01988322cb81da00884920778bce03d80fe04580aa1a9afb245541172f3806617681da008849203d80fe26e85e23a38832074a67a3e489ea388884a0ba89f60448116438873a059e05604edf4a816a00a286a061045c5da07689ba07482ea077868a18f80e225188a6043830610c854e1549db5044c84a0bfacba0819f49043d7de06e40ff12aa39e1adaaa103dc5e220c85da0768022124806607781d203d83168f084aa0c282e203f8107214821ea6640ff1ea865903dee4e08f85e23a384922f387ca27091fa99e896e71f963a02aa3f21a98d8e36090e225189e603894861e440f3b46820621a40670088e8e01940e380ca02a809a0022869f41019c2aa0ab9ab60a98a4600b85da07481da2618e4202b8bf21788066038823a86a928e210870a12683b27e883420bb8db21cb8d4e12a84d620b85be1de874d038cbce17681da3908986074802e0ab82aa6ad80ae29185e20199c06397844e2a1870a03882ee13040e30419dad034c82e5e48cc20b2406700b9022019928e2a1ab7102ecfe6518804a0b0975502bc49208c884a438873a8029fda8179f4a335816e16340ab2a4830d026ce965278012219406b25995623a7405f0458d79000ce6a001801e00280020d7805e8329f5a8358a3627780fe828405f0d7806a0179e3e7659e323338c9a28d89de77e8d1217390e619c9d79017c35e1558e063df908a0179f7e7dc891a468405f155835e02b809a017a1ed026c35e3818f6a4218cceb25406b31f9f7687ea1e63338a3685285ce7c181c2268b009017c25627840033a3801e0178002002801e39a80068229f5e0d7a116847a1123268cce28d89de83d8d1217390e619c9ec1017cbeeb2facfe3748c2630f8caa0178e8a2d78b7601a974e3bc93c21c9844e86b8d9901ac0ca01a80aa5f9809902acb1a03d406b02083ba052405f032872a1c1871a1d8844eb40a3a2366400301a8502002801e3a58e6a001835e0178c9e02a80027dfa1ee392868217390d285440030189f7262e946a289800102adf5a018a0d501ac00a0078e6a001835e017853e8329f5a8358a36084a0a21739ead017df7687ea1e60848a367c185ce852400b3a5800a01a85020078bee02a80c20358e8e01790f6176874a8f3818602e9396a4487b20ef8b3622785b28eb8012312929aa33970635e80662b58abe215864a24180e23ff90021278b8e92790aa353a50a1838de502ac5021dc406b002801e001835e01785da06180ba02aa08a847a1127b0877243d8cce01a89a2bb49166a44864e1ea405f03c80d21dc400b007835e002805e03c80d2822a11e844a116779891a3ba40d305cad0a4379a8245fac522dfa911017c00617680ba01780abb42a912a53405f822a11e84481127b0400b0178e6a001813a0028cce02a8b39002c05e39a8006043ab7217389da04e80d243a90e63ab8f9e002a146828a14a3139df904ee0d687ba1fa3139e3d043c05e39a800617693f627680fe0438f6a4218122034a1ee313a1f9034ccce034412378f9e3275e8113333a079043cc7ec04ac6675e40ff8329dca83583f2833405f0078e9600180c2017a0ca83580fe23f80f2833876a248405f030801e39a8006017a1ee3338ca203c85da7c093f6c0489da3da9086344405f030801e3a580f217681864fd939603f929a9b185b22dc8b36017849903fc152a3c8409017c34e02ea91206184b60308bee2c9929a238893a04d859616c805e1f18dc63219c121b240f305c92b2086a9d9035d2b203093f617640d33288d1102ece32357409b12786fa115406302e9251017c5b2254a54500fdc12026401f017801e14c8e9617881a6018817a3b48dde30eafc60788eb23bd8dc214b803e3a38096735ae861938339018c5e2017801e14c8e6a001869e42b91063338c9a018865624691a242e908634489de3708331018c006333853215c92b20cc8182426405f007805e70881ed017c5e200789da14c8e9639a80060178c461a78cce42b91063268d1243a90c2468891a3478655017c172bf1803eb7c81e100fd31e9518b360438499007c5da1788cb600789f627b8c4606183fa0ba401f3a585e23a3801e17684b600f823eb918c464fd81863028b360d8ae7eba182d2126403f3a585e23a3801e1768cb62fb803e1698cd2168ae7eba1803a0638a3a2e2862218d8a6a1e9aec6b60403f3a59e7218d400787f8062017803e00185620d7400784680fe03c9e3a87a80d687d891a0449f7a06080d23068006572411387a80f278ea1f624680fe0448fb27c2411300f805e03f80f278ea1f608da1e20288d2d03fc0f278e803e)))) (q (q (q (packedGroup 6 0x2740d3374843902bc29272c407b0d282ee0f6407346f804a341406701c806646185d901cc06600891a620c80660698e5ea66807200880d242b407325aac5225d8245019ce8e17880ae99e8b6a2dda77201e807201985da07781d20768022127845612e874a0369cd612683a20f18f222a99dfe038853a35b804a23b40e305a882e170a60201296c9036c0da2818469036c0ba19d816502bc5e202b40bb35aacad02bce5e01e807201985da07781d20768022a6680e202b8bf20d3810e02ea27211d9c2203d8b7a47e87623c883c604588328f9b19e03641172fc8d921e7a976208aeaec67853a0ac40bb008819a2f381fa11293629d592b2bd6a1aa45fa35e03d80ba1d8874a044a976036879e208898e14e992a98085bd036c4aa19785460048d6a14e80d9044e59e21487a9043c34e9fc847247e810ea76a9722c683d1043cb262a192b20f440af0388e5ea66802201e807201985da07781d20768bce2618e421248676708811202b84ba24b80f62b9868e0989ffa043813a35aac99043c73a80e40f734e80f502bc49202b90e2a75873a1e4a05a004860d038ce5ea66802201e807217681de07481da126816e19d80e27089cf20528112043811600c80c61ec81821b18a7505bc02217681da1268e5ea66807a01c81de074ab4e05b90e23f18fe505bcd3a060864a8d58d8e10f40e300885da076849a397a99a01e807201981de074898619d9c22044816e34e8182038902a4328d8e1878945060c68e1ed416f1268e421d880ae43887b61ec80321ce8d8e36088de147853905ad8f600496a9050cc2630f8759045c7b612297dd03dc64a8d58d8e1a3843d03cc7061c68761034d1be48d804a28596f901ec07201985da0768bce0088e8e178963a01e84aa4dc8e5ea6680d20a8a3564cc84069d588da03c90f620b40f301290f6036d6aa170ab625b240d317884aa4dc88323a388420d9802220081da1d286f61c187b6a03865e2148b2e091ab520038f22b6985460048862034900a94ba246109407b3a380722109c7a58e85e2008806617681de07680da1ab849ea03879e1c387063978d8e126807a2cb814a5f082b101ee99a00c8079036ce8e01c884271e806617684ba18786f61c687222cb84563978d8ea66807b26b860a6ae80dd01cc06617681da3e480da01c807a20080223a385e2124849a10388263e0aa026ad8b2e0da91be48d804a5bc96ee289948643b407b3e48d9238981de076999a1fa81421fd8b7a2e089c60da811501cc0da3e4806601c868e6ad87ea103807a4168e8e213407b38980da3e480721a387ea008a99a6ad840e17681da2e08b7a3638d920198d422b3807a2ad8aba2ca88fe2a18e8e178831a719823e6ae859623782b203c9dd6782932a7cf8cbe28b407b3e480da36480721a39ab610385da0768b822de87ea2b38e2607781d2a6685e21ec82ba1c1824601e83760ba80f20ac9e0a4ca85567ce407b6ad8b7a38990b60378a7501ccf920368d9201985da077898639088321ab86261868b2e1aba01e7f5864e03d807a01c853214d90ca0f3836a032a9727fd40f73df8ec60018d028014073131926e01c9f91037c8f62b880de32b40db389806617681de20c80da00b90b618c80f611785e21ea40f703d80da389883217681de00b90b618c8f9234e8bce291841270187f601981dab378b8a26eb1c605a83c64b48da62508c265738e86217416b17680da1048e261fd8832077802e42d863205a80f62f3806617680da1048e2629181dab378b8a26eb1c61fd8832077802e42d863220486ea20085e217b91be012889e56f886103dce2603684121fd883217681de00b90b63e48066076a33218b845d036cf92353806617681da03680f605b848a198934e0b6851652394be33aa46e60b416f03d8f9203685da20c8b2e01981de07481da05b8182a5c818e2c8849247e8266117418f0d491fa09983d60089cd5060c3523aea9d62c9a3b609982bab37aeed05bc0f63e480da17688322cb8e260199fb6c379ab60608eba2c9816e1ea41833e481de045e97247e40f73e480da17688322cb8e2601981da03d9fb6c3781162c6816e1ea837905be98e05ac84e3a49cd5045c48aad484a903dc5da20c8f9201980da38980f6a668851041d2e283240f7076848a12a86624d340db389840e3ee406717681de01980f62fc80da20c83168f0ae0e0418f92103826e6ad8852b1d410703d80da176806600886ea07783168f08b1a0b88832b838e8e178816a04585be1df81062fc805ebab87aa2108a4105ac2e220ca67a27a86ca0098069045c5e23978e8e35a86ea1de8832a6688521ea884285f40db00880f601985da045883299e87ca9dc8f923a381de07481da2818b2e05a870a150868a11a80da21086d24f78a620c3416b2cb816a07481de281a67a1f28e1e3888b769dc8f921788e8e2fc81da113ac2605b88b62988a9e1c7894505bf0d205b882e16f804a35a96be5b28bda5aa416f05ba85a11d90221c684d5) (packedGroup 6 0x885e6178809a0219d6606e852a33080562a69dd6774899a79940773a6af5607b8e96008807617985e2026808606e80923309e6e0369e5d021c09a08881ed01dc07217681a609e82924c5407301d81ee01c80860088bba81b92a9021c0722d689f6030857a01c808601d81ee2ee8bc22e38e9600881ba05581523308092c4eaa262d3895a56a9cbe05740773d58073008807602c807202c807603480aab7bb15ea6440ab01d80b202680aa17880d2b7c81ba12b8e96276802207b866e0078092ad588f9034c0aa17880d203dc47e6e340d302c8076034adee17eae81034c0b200881ee8da815a4aa40b317980ab02c807617a8282301adee02a40b30d7857ab7b80220d7857a8da80ab4aa81ed024ce9a00480b6011878a562afc25f2407702a84be3a580228ab81ee02c8e9a01d85e617285e2026866e06e8cc20408092034b1a671f40d3c01a64605687b24329e19024c1ee02681ba0408cc23a584aa1df855e3e59126024b00605687b67864093379a07eb718876262407701d809227d809e32d8e3d01dce9602a80b2008a2ae8da81ee01d8be6a8985ea03480864aa40d312b84f613b8c2a3839c7e2e081bd024c0b201d80222f9809239585d502ccb7e27d40ab008a2ae07ba36a02a85d609d828e4aa40ab008a2ae8da807602a8be607d8e3e8ab81ee3a59316027aa260a5884a02e86b902ae2ae07b807612b8be617985e202681ba330810227e8ab22b68ad67ca80aa021820102ade6a7979e667669d820849ded01cc092af0405b2878169015ccc2795401f05480c2080400b17881e5000c002015809605d800a0078c05002c002015817602581e20008056025800a2e18b6e2de8b6200888820a3829217a8e9e99e806635381f60bd89a61f8811a10395aa5668dba2bf805a1d28dea446a2de7fc946e5658a5e29ba6ca1ed405b06e84d61d88ec202aae8ea6540574748001002c00a12b84b61768056016400b000800a474405b461835d015c00205d8096007400b0008176025800a007c5ea078400b0d78292301b14e02580022e18b6e2de8b628c081f60bd80d203e828e17a89823a28ec2493400301685ea0018002323805a14c800a008801e12491c28109e9a275aede7fb9dae47ca04681380b2015891a03d401f002910e0008cf62b3823602884ae0168022007a67a450826e29d95961a88c421a589728d9a80e2819fe67e7812a1468072274873d007c00a44380023238cf601680223a7801ea4488a215d856234889d23a28072139834e7e7845a0ad85f222780121d9974a56bb1be5d0407312680728074003016800a00885da17a8cb645080023a7405b301800a0168022176998a32d914206e8e9e33081ee093915227487723a287063b0424f0d780af0a58809016d10e002c9be02b800a2cf805a30182922ffb14d091c4b2bab89aa7ca423319590ae2469105016c5ea002c0ae008800a12b8c8e01a800a301802232385d208c8cf60258576348a3ca8d98c5e0168302580405b126805a48d42330028c0632384ae02b80221589aba01a400b025a30208c88a20198022469800a3a7423302580ae8c080660698d363218d9902bc9ba02589be11180ae2af8a4628e82361d1823212d817a069835e7f9a97604a894908cc23202b423728e85b68d942330a49ca902bc9ba26f8b8a02b8ace33d8096738a30270d422f04f81ed08ad2aa089c94207b41a305181ed060c96a017e99207b401f3a5800b00281ee007818206e889e2c18cc201781a256b405f3a3889e00481ee2c1818206e878a007800a1ee82265d2805e9394227227818206e81ee3308b061e2800a201a31e9ce418308988020078e8e07b8b0622791be00496e60609705083c7ba22780120839705089c01e00281ee1ee85ea017a1ca46f8a2648d401f1d5801e1d581ee374883a0d98bee06e8e8a2dd8b86a4e84760a1849a1e7a0760f08b1a454a3664aa401f1e69d5617a856200741a3068a31ac49400b3a38226004800a5c142273a5889d088c10206e400b002821f3a591bd086d49267d400b01296ea222821a07b8afa20d8bf608a932242590aa002a9a60f8948d086cb9a0128bd607b8fc6c0a821a283ac42552908e42590aa958afc65b99d36308421b012883635d96f9002c34e5248e32103a0924c7a9a679c8ab60029cd217286860d7857a0f6420f00496ea5b9957a46f41ef4c39a11070d032522b1f906fc222260418f17a81b9060c766939416f2a681b905ac2ce20541672ee9b8d04ece323898e9d045ec26083410f1b98a2256840ff3538f4503deb3e46840e33a58022038801202d8c327c040e31079f01027c09e0268e9a3a5802203d85da12b835e15d857a158adee8da8e36038841e0e1847a036810e0df9f1227b8802a5f8da225e873203f84de1aa9fe608b89f9038ce96038410f23c8ad62b684ae107838611e80da0df88021d09f12a5f8da203f84de8b686aa7f940f73a68be60eb40e3004804602d9345036c38635883fd027ce9a)) (q (packedGroup 6 0x1658e8e376acfe1e7912e02c405320c801e022805204c813e049ab327f985da2918156399ac320518c2e1b386ca0d083b696241579dc8b5e2da8e261064133007a87e2f29ade04c8a79014c0ae0268052178af0d014c08a00e801e01483160ed8bca04cc6b61134053026808a00e801e29e88d230b84aa4dba0da19186421bd8e26280401f02b803206e801e04ca7e603287b643d403302685e1007c132022809a2b38032232a832a1f91ae9dc8a3a2f28e2600785dec3f928a10685d9007c08a2328c2a411815a16c801d00ccace04c808a24d893200c8b562f2ac32363805216087b205a86beb0580ae052403304c808a00c88d2055817616087b105dc08a04c893624c803223481563638e662dd8ace1e6816a1af80aeb05a7e505ac7021bf4157363805301486b100cc93224d8ace04c8a3a9a695963648e26387803220cac6ab0989669f88dd61c98cad00cd5969a68a3a24d8ace16080ae02280320dd87b2375896500cc032160a7e5053ed4a0e59ec904ce36a81b8b160228c8eb0c823612b857a47884fa399a7728a89bfe2b3801a386896602ba0c6ba0837637590ca04c8e9a408413312b80a63e3882a211a021026c13202b814e05590d632d80ae026a3020d1b13d055c066c4fac29053c156008815605381ee02b92362848a2602680028a7809d055c14e07b80ae48d815605381ee02b92362848a1e00281630bc9bb1053c0ae053415f12b84b6019414f05380020c689ca25089720e4414f3a680ae0d7b13e016923602681b62828a220278bea4ef929a1269c4ec508f2e383409b02b8bca2f3814e81b809a2f0923605581ee0d7857a25041572898a1e142414f2f380aec4f85da398814d026c09a06690d604cc01615e80ae0d7409b2f380aec4f90d602b835e2f3b13e2f2a06e15e9f1675f9f1a250809904ac3020c84123185970503ec48648d40bb1ef80b902fcb2607b40af17980be03e80ae08a8296c5040af17985ea09280ae275801600182960a08ede30a85aa058a04e8109fee2959f4502bc5e602f80ad03ec5e602f85ea30180af02b801500fc13200f40f72e4a861038c1ee8aa80d30fb96f9005c22a03880d20d780f600585d903dc0e2034835e14c92360018cb600590d603e85c603d812103edeae0969dc9005c532158801503dd2360059f067c0891a03d81eea648f0503dc2560969e7d038c002c4f80d302f85ea301800217680e2034877200540e317a81ba28e85ea3019c3e17680021dc91523b08c023c287161c4955a23240d33008f0a234409f6f280125ed406f3868e65006c6a20af401706381ba08a85e2000801607ba36a006809600190d6662891a03d401b8daa832069401708a85e2000923602780d201b91f20038016b998b1622c823eb9183821148af617685760e240170388016006823a00293be12640e381b88d232181a5034c8fe034800648d80fa038812a4bc40d308a85e2000b13d027c74a027818e48d822a00180d20d780021618cf681ba36ab998b1623f894a2b69012038815634f80fa04a82567df415748d849a47c40e378ca11287ba1e63198a2d027c18e00881ba178b13e02780e104ad2360959f5e2409f7503edde678f9e323eb9d9503dc12277240b302c86c103bce863a740db2548e9d02fc2920a385e624a822a05e809600081f102ac34e02a40b31c086bd02ad28e2fe40a78cf8909026c91607b409323881ed021eb0a12a408345f856e01dc96a06740735ef80126f4405b5079a15015c0220119a15002c00a02685e6002809a01c80560078cb60a089f5007c28e176400b00281ee238824a0158072008805a176831e00793b603d405b2c788e224f8335007c24a01580a600784b600281ee2c788e224e808aba08201007c00a07b8b1e238824a01c802224eaa2a32181a6178400b09288fe00280be007400b015807200885da09d8009007c8fe092801e0db80560568076178401f2c188fe092805601c8e96008805a2c8807617881e606e85da33084b603b831e11f80f62d6801e27b8082235a45a204adca1d28df2449a3122f88a1e685407701c827602790d5016c8fe092b0fe056962e28780a9015c056b7b81ed015c05603e8e9a01d80be021831e03d93760268e960088be602c8dba01693da0368d622008092adf8cc206e85e206a8c4503ec056021831e03b809a01d80be12d8e960088b5a2d88bc227b89f6a648ab22b688f206181ee303846a20080fa4dd80da016d7826ef805a58f40fb56789960be9fe5036cb064dd8d6202c82d60df8cc2034c5e206e40b35e196420169a4d02ad0d61784093a779202221962e0b39771021c08630380862d6a99207b8bc2a89805602f8e96008811a26d888e56a815e4c2906245191ee1794087015808632d85e5021c9ee27d8ab20a18c1501de33e01580a61798286345405701c802217680568cf8292b7b91b206bb0be88b405701c85da0088056b7ba981015c072bd581ee3a6807636897e608c864ebd581ee01c85da) (packedGroup 6 0x688889e60295b60339a160059a1e0098b1a086a74a68a810e00980e6086401700480ce685889e60283ea6888bd601295b628c8aea891908e42590aa00580fe12a803e2ae80be0f2804e01b8f3e03899d6935821ac18810d00fc012688889e60280ce685801601295b600f8e4201099d6110a24642590aa4238aea28c8bd601b98eea1c81ba03881a1010c03e0049a22227980a0fa80ce68580fe12aa246424a2de01295b602b81e6c05a45900fc012688889e60283ea0339a1603f84aa005804a56d812203d82b600f99d691681e606b403f02683ea03f84aa891909642a908e0908aea20c8012b2da94aa869a2a0868802386806a0108d4e00fa7be06e40f789190923d08b9e03d842103fe2464248f422e782de571842204880f706680f5005c0122279a2289190928b7908e0339a1601295b6602801607980fe0589a2a89099d6b29a6b612a4163891909642a8aea0048df6080806e12a82b6b5daca606ea7be67540ff004889e00581e6688a246425902e42a80ce685804a56d80be0138a26080806e37d82b696384aab5d81b9038c33e36fa8be41c404f0049a22227980a01295b6891908e68aa24201340170049a220339a16005809a2f3820606f910e03f8e65005c01606f89ca0049a26220a871033c01268880ce28880ad033c0ae004889e027c1e6810404b46f8012012980a4bb83ea0db848e3cc90923d08b9e10a80ae094a04101fc0e2287807e027815203389f9015ca16282805646f409f289809e008816105cc0160768532067857242b869e05c80064268fae0cc417301f81724ac81ea25a8002270424b289809d06dc11205e406306d827e0268062072c0223a7406339a81ca06d81da14c80160678572347909a001869e0188331072c1ca005423f28991bd08ec11a48c8179013c04e675423300481a65c2422f0bb834a0f542231be8706084d0e21fa8219024c96a024420702681be272420301b912107fd2322b8815205141f72c681f507ecc8606340f744880f63538882a4641f70c0807ab6041770448175014c112014409302489fd054c24a054414b092814907ac24a07a41f3092823907bc24a18141e70928491078c24a12641db092835d073c22e48d41bf076923506dc29248d41af0a5923506ac48248d40af02b923503dcaea03d41a702d8e9d050c142a7240270128025067c57a073415323f8151063c8fe233417b25281ed05dc93a07b415b22881ed055c8aa07b414724c81ed04fc8ae07b413722981ed04cc93607b412704981ed04ac13607b411f2c581ed046c8ea07b411323981ed00dc83223740270098012675980a00d84aa9cc8db668a810f3a3812100dc01260292ca4b0802667587ba04381229678035043c01260283ea00999d60cf92c6390844238c810e70481124c8ae3a423909609090aa9fe8802010a9a607e8ade2b582d206ea96e07ba2aa1cd8205043c012009980a4b292c267587ba00dd5b62fd8f32425a56242a908e3f492ee0cf8b9e959811e0b1923607f84a1009c10e0489322425a56208281122fd801200999b6186803656d811e9ba92ee0c9923620081fab46a6da6b4a89606e81ee710907500dc20a043811204883ea2fd8b9e004a69e1e7812a68a8036200acd9009cbf6004864eaa1802656d411304880160fa94f648d8296046410f08280123a39a2a2fd9db212aaa8601395b5041cb223a6867a04840d73a6812102cec16745406f3538d62048806b2f3806d013c0263a796ee9d299f61e7b1220d5809a2bf84363899c1218684163968e7a2a0812e71fa2a22de8b820358ce620c850e2379fe609a8dd61478cad009c4aa02c8e9e009804e5cda7325e1404f013843643c8df64259d0242a8bca8a88d4e4a999d5013c43621e882a21b90f242382429fe9b1aa549af1009c4aa00996ee37d9a1d009c0b23a7809a12a88322bf84362f2802601a8e26471a2a246b804e2378d4e38e96ee43c9096035832206e877e02b82064f9ae39035c09a0ad9a7e06685da178ae0901ac0b23a780262c68bca12a8832035806a353b07629e8e661f089663238d9eaa840d7445912a94b90f25d4a9525e1406b02c8e9e0268e4212a88322bf800601a975247f91f65e1ae26100ac9e44d8c66335a27a17f8b96433977241f85f632c81ed01ac0262c688322bf843643c9bf642382b6090832253181ba01a877e25780baa7940b312a8e8e048ab0a67dafc63a3812212a8db6675401f81ba36a2c580a2323ac3212b801e00c91e2399a3ca25940532fb8dce2b8401f022801e0148c8e81ba36ab0ca59e051842d02ac1067f04053007808a014a2ee321a832b0c88d224d8932397813e967883205181ba48d8a3a0498e9a02c81320f5ad9a04493c2050a8ce12a80d6b3f80aa7feab5204386f605a8782b3d413328e8ad2253834a21685d902cc13e05181ba28e839e0efacde5d390f5014c0522d58b763994053007805202c83a60e686c102cc01e022805296788c605181ba2348c2e3098ace))) (q (q (packedGroup 6 0x1ac00e00780ae01a81e20058e9608c40473a5800a01e804602d8a0a01c407b6858a0a686406b136800e0078c8e0288f5e81b823602985ca06e846e0478ace12b8e9e807abfe1a1801a1eca54a08486664cf811223740673398951017e9123a7400f00880ae01785d600381e247c402b04080b278c400f136805e07b8ace08d8132028814a48c80c2024802a00384ae44391d20788f8e03980ba3e19f49017c5d601e805e07380220318c8e02880661368ace08d84ae44389ce474896e25c8042525834a1a581fe99e80d9017c0c632380a2063a67235384da0198106967802201e8ace08d888206e8122330806a06f80fe03aa36201740eb3308b0603a904e235892640b909603d40ff2c18db2378912a94b80f74c891bd01ac1ba32380a23308b060198ace08d815248c8db201a8de101ec02232380a201984da01e818e0c081060f383da0d381e602b407b03d84da02880c6323806617585ca273a99a25c807903dc5d6443407b12b817a06d8ad604688de7f980f601e40c732380a21368b5e2ef8bc62f3818e17280c632380a2019a99a12b80da05e81b62b688de03d83dab828fcd03debfe35240c71728b5e26f8bbe2f18bce02b8c8e028818e2d88b5a0198ace08d84ae051a99a03180da0658ae20d28041031e99a03689ee2b8834e718405f32380a2019822e042400f13680a2323823612b80f602b80c601985d617281262d68b6204b8bc6ae386861a4861a0639c122b3aeae003819603f8042493817d003c00e0f5834e0179c61049c5ca0319c1232380a201980ae03d84da2b3823612ba6e27f9810a0d48022079840e1fe86861a5869299c83da0638041042cc8e028806612b9fe60d4810a010818e041a611042c3d2bb283dd031c0c602b80f613685d617280220288c8e078810a0638bc69f780b201b410ba6684ae474a0421fe862a18688de06d9dae6ae8256096ad0a79e40c702b80f61368ace028823607b814a04c80c6030823a17585ca47487f61fe861a00881e23a1a83d041ebfebb2a54103fd0b69b7897d03dce3238981c9032c0ca052400700181c5039c00609740e30019529037c00635e40d700196e5033c00655240ab0019709025c0065bf408f0019671012c13a1fc403b12a8c3e309803600e8096490804a0238daa4db849e02a822605d85820989ab902ac0ce2d58b5212a80220128c2600e924230f8036025808e36a849e4db8c3a3b480ae63180b242b81de178826206e9aba02a40cf12a80220128c2600e924230f8036025808e36a849e4db8c3a3b480ae63189c205c8b722d981de17881ba0989aba05d80b202ac0aa0548a9902acc3e00b88f605a8641023cc3e30980362f1ab89012c03a0258c2649080ae12a803602380aa012822902ae9cab52408f0238c3e0aba2368f181420c2404b02a858201240abc528225025c03a12a8c3e309803602584fe02a80ce36a83121bb818e02fad4a04483b605e40cf00e800202580aab8385e206e84fe02b802263184aa0568a6229b80b20409e3224780ce05483b623d80de375814d02ac00217881ba02589be02b98c60088c3e00d80aa05680b20409e3218481ed02ac4fe12a8c3e3098daa063936e12781120988cae3738e9d00ec9ca13f85da00085e2443802212a8c3e30e8036a728e9e1b2afc63738e8a16c8c764dc803a2f1a3dd00dc0ae00f802200d914200994e648889ca05698c612a809a02c806e05085e213f87aa02a403700da67a00f910d00dc02212a8bce20c803600f89ca450a7de321810a25b819225d81fa028865e02c80ad033c0062fc9c620979c9102cca12092406b44aa52ea5191bd00dc02202685e200f80ae272914213f815a05581362dc8b6625b8972064803634c883206e806a02f824608e9fe60d281fe1dc403f026803d01bc1e2810406b00182da0c481e2ad4406702f8b1a063404b0ed81ed005d6ee001c0060a68015001c0160088005010c12a01240132b6839e05e4007005800a02b80060049a1666580d100fc5ce1758065001c20a00f800601a80163a6812200499d6010aa4e56d406b00581aa8cf867d013c7b202c404b0499fe500fc01600f847e059800600499d6687804300580123a6812236f8e960709a2a3f0821900fc016008800a001801200f80428faa0ee0ad888256d9a1667580d22828215010c0160088e9a2a2800635380162ee8b12008800a00495b668599d6034832e28281b2255876e36fa9c698a903e8cd403f00180160048cea56d99d60cb876e97380d5001c04200f801256d80160019a1e0b3b1f6981821a41b8f269308eca06aaa6e22e400701080120058b122ee802268580063538d961fb821a0fda73e4528f4e9c881aa305400700480160089a1600280d200f95b6012801200580226858bba2c4800633c8a7222e404b005a0ee220a3ea0ad8bba2c4813e30587ee06a821ac77a495010c0d6005403f0d980160048b2211f8fb61e7a792687883268a83e62008105009cb5aa4c40170128012) (packedGroup 5 0x5f0807645f403700080ae00a81e200d85e217385d600f9cf2088804606e403700080ae00a81e281085e206e85d6004803670880b200f9cf214885260898c2600e815a013403f00080ae00a81e281085e206e85d601297c100dc272b4297c100ac0120488e9e00d802a00f879e0499cd602180e100ac00217881ba010802a00d80123a78bee17580520d380561dc800217880ae020852670880b206d40572a685263299d3a7ca402b02b8ab202f8dae00a4053010800217881ba175801204880ae735809e0388a265f080be06d8525010c03600080123a785e204881de02b8ee60ef83ca3ce804202780e2285807d010cbee02b84721198e862de81fe47e403700085e206e85d60148036b2f90f500dc0520048e9e00085e206e85ce17581d213584b2b4285267088c2630f803a015811a00d8041015c11604e8d99014c0120008e9e17585e206e915200085e202b8ee6bb1809e012c05601f400302b81da000804a08a857a15c802202b89860789fee80f9fd648f8896811404b02b8002076822a06889ca000806248f403f1e7875500dc05202b40273a780da031401300d815e2f3803e2738972009896e29d809a00285da029801201085e200891d202b81ba078846e03297c2224868e1a987b203c8049032c0ae00880360578bce00f89ce25c802625b8a76026800a17680a6004804207885e206e89ca0558b722b38132032814a08e97de37587b1010c0be03e804206d401302685e20088bce00f89ce009a7de27280ae004808a00a81b9012c04a086413b1ee81f5045c7ba045412f666821904ac1d608640df1ee80dd049efc6086411f1eeadb9046e0920864113a2d8219042e5b60864107711821903fc7ba8eb40fb704821903dc4e208640eba228219031e54608640c338c821902ec40e08640a71ee85b1028c7ce0864093186821901ae50e086400b00289c9019c59a086405307980b2810404776b88921538559007cb36086401b3bcaead004cc8607e8f5e3648035003c18603081f1002c4fe00285ca003806a136a06e32380a23d7811e007823612b8e9e02b8012aff868600680929528b5a2d786660198e8a237996e01440130078e9e048a06e32380a23d7801606e83020478ace1e2801255f9405004c0a208d81e6004a0920f6814607f93c23a180de85f400b003a06e01a830200784da2ee801a06ea33e20480fa005878a3a581a6002804656aa9627189f6d024c68604b801901ec83608640734c78219)) (q (packedGroup 4 0x7c0129c18e8e004801e0378016048821e2bf8b9abf8401b3a5801202b81e2007801a0048e967a0401b0438e423a5820e004c01602b8e963a381220799405003c002016400b46f80b608780a9001ce8e0488e96ac291bd000c00600085e200880ae06e809e01b801a0409e32a3c8152751834e000802a00285da17891d2443802200480ae003a8f20548466473802e0ea83be1d884560288d3a0179109006c0ae0088006027800201b834e2fc802a17881ba00285da474818202f802605e800e119801a4734027000802a178800a2728ad62af81467ca8a99006c0be000802a00285da008801205e83aa0ef876202880ee03fa00e4134007000802a178800a272802202b802606e81e600d9c6202c80e67d49c867ce9f4e7d59c8279e8006154853e7629f427cf8132051801900dc00200a800a17680ae7088dae0618035009c02202b802670891be28580d1009c00200a85e206e800a17680ae009811e03f8c2a30e89ce4378bc600e8182003877100ec00200a85e206e800a272803a063402700880ae009823e060403b0228771009c00200a800a176806612d89ca008801202b80b204d802500dc8f23d4402b008800217580ae17881ba00a81e200d8272) (packedGroup 3 0x16002800202a8006004878a06e877a12a878e1d2800ea218032048400f200880e206806a03d810a024808e14486ae03383660e382fa2bd400702b800eadb90a6403800644780d5004c0ae003a682adb400702a80030058e8e048800212a877ab4c821d000ce9646f8002016801e3a38122004800601e801a0d3811203080ba03aac3604b811a061810601c801602b8a2226c8afea3d909642a80d636f8766bceaa62353809604a82d20ef868605b40073a381220068e960058012382800612a821e2bfa8f691790a63538d62403b1260358096062805d))))) (packedGroup 0 0x0))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s8788 : Store4 := (N (N (N (N (L 69253 33093648 69253 69253) (L 29031214216 55639124 29031214216 29031214216) (lf 33320479) (lf 32815645)) (N (L 43851399 14176646372376 43851399 43851399) (L 41759886 87082 41759886 41759886) (lf 29043820680) (lf 61707947)) (N (L 6047408653 41483294 6047408653 6047408653) (lf 25009407114) (lf 25467409) (lf 210207)) (N (L 28628560531 14183076237356 28628560531 28628560531) (lf 33065624726) (lf 56988313) (lf 10878086295568))) (N (N (L 99979 10878110940184 99979 99979) (L 41760403 12806282834998 41760403 41760403) (lf 104131) (lf 120549)) (N (L 9804456457 26862440476 9804456457 9804456457) (lf 85667) (lf 27567687820) (lf 63555764)) (N (L 4165213703 48788520 4165213703 4165213703) (lf 11818533) (lf 55937685) (lf 207763)) (N (L 12389946041476 27674057772 12389946041476 12389946041476) (lf 28185) (lf 113355) (lf 41434128))) (N (N (L 43324037 12389920561176 43324037 43324037) (L 49100427 69640 49100427 49100427) (lf 52792967) (lf 124647)) (N (L 26879528068 64540 26879528068 26879528068) (lf 30648912546) (lf 54367430) (lf 128635)) (N (L 2285640201 24452820008 2285640201 2285640201) (lf 32662973107) (lf 126681) (lf 207209)) (N (L 48050839 47250484 48050839 48050839) (lf 25145726619) (lf 104091) (lf 47212560))) (N (N (L 51714693 26883428376 51714693 51714693) (L 19528687039500 75796 19528687039500 19528687039500) (lf 37385) (lf 60132005)) (N (L 40705675 41441310 40705675 40705675) (lf 30913938566) (lf 25468489) (lf 65918651)) (N (L 7121154581 49196 7121154581 7121154581) (lf 24340154516) (lf 126615) (lf 211867)) (N (L 19244814706696 48822330 19244814706696 19244814706696) (lf 33603544218) (lf 32817757) (lf 63504)))) (N (N (N (L 71301 20411594776 71301 71301) (L 29031213192 64636 29031213192 29031213192) (lf 36419) (lf 58043085)) (N (L 43855495 20434188312 43855495 43855495) (L 41757838 91186 41757838 41757838) (lf 54368971) (lf 32807469)) (N (L 37033092 12528183700510 37033092 37033092) (lf 31455794850) (lf 45658188356) (lf 206151)) (N (L 28628560517 26868748332 28628560517 28628560517) (lf 33065618582) (lf 63069) (lf 39858192))) (N (N (L 6836920372497540 39866392 6836920372497540 6836920372497540) (L 41760395 12806283359286 41760395 41760395) (lf 28642218693) (lf 124645)) (N (L 9808650761 22556 9808650761 9808650761) (lf 87715) (lf 29581743244) (lf 63547572)) (N (L 10611335695 52465704 10611335695 10611335695) (lf 11818509) (lf 15147331848340) (lf 211297)) (N (L 8139287 24474840116 8139287 8139287) (lf 27177) (lf 128733) (lf 21238922256))) (N (N (L 51712645 24199063576 51712645 51712645) (L 19520230533132 22315813896 19520230533132 19520230533132) (lf 60661447) (lf 118467)) (N (L 26883461766 24192247836 26883461766 26883461766) (lf 30644978820) (lf 27836124302) (lf 33356411)) (N (L 4463113 24460160040 4463113 4463113) (lf 13919781) (lf 111255) (lf 215971)) (N (L 41758355 47773750 41758355 41758355) (lf 33737762475) (lf 128667) (lf 47737872))) (N (N (L 51726981 39909400 51726981 51726981) (L 19528687036428 22323153956 19528687036428 19528687036428) (lf 29043821764) (lf 64868007)) (N (L 44899979 24200636446 44899979 44899979) (lf 21031) (lf 20746769) (lf 51035567196)) (N (L 11416121877 63532 11416121877 11416121877) (lf 28199) (lf 33074285718) (lf 99856)) (N (L 20574709896 48823354 20574709896 20574709896) (lf 33603540122) (lf 25475613) (lf 64528)))) (N (N (N (L 71303 20434139160 71303 71303) (L 8141339 12806014923828 8141339 8141339) (lf 101059) (lf 92324444)) (N (L 70153 41434140 70153 70153) (lf 21381065870) (lf 53843595) (lf 124595)) (N (L 53549706 22568 53549706 53549706) (lf 31451858058) (lf 45658188308) (lf 212309)) (N (L 28635902613 14183613110316 28635902613 28635902613) (lf 28213) (lf 47643) (lf 20434137104))) (N (N (L 37032581 20426280984 37032581 37032581) (L 49102491 14181209775162 49102491 49102491) (lf 28642216581) (lf 117443)) (N (L 9808654857 48788508 9808654857 9808654857) (lf 91811) (lf 15145852569740) (lf 59877556)) (N (L 21243958406 64552 21243958406 21243958406) (lf 11815437) (lf 89689110) (lf 213345)) (N (L 14433815 25011713076 14433815 14433815) (lf 27161) (lf 113307) (lf 20496))) (N (N (L 39131781 24467500056 39131781 39131781) (L 9998687764228108 26342361096 9998687764228108 9998687764228108) (lf 19172933) (lf 124611)) (N (L 26883461764 24997557276 26883461764 26883461764) (lf 24471487622) (lf 20748873) (lf 32831035)) (N (L 40708755 47737900 40708755 40708755) (lf 13912597) (lf 126663) (lf 212349)) (N (L 41758343 47774774 41758343 41758343) (lf 25145463962) (lf 33612207258) (lf 48788496))) (N (N (L 37556871 13764329508888 37556871 37556871) (L 19657937923086 84004 19657937923086 19657937923086) (lf 14870436743304) (lf 60657319)) (N (L 53302923 25005945886 53302923 53302923) (lf 21029) (lf 25468433) (lf 214297)) (N (L 11422413333 64556 11422413333 11422413333) (lf 24608590998) (lf 56994505) (lf 54101582)) (N (L 14863981684872 55623764 14863981684872 14863981684872) (lf 33322551) (lf 32815701) (lf 26876088336)))) (N (N (N (L 75403 21246262296 75403 75403) (L 15481371 24192284724 15481371 15481371) (lf 102083) (lf 118501)) (N (L 5509489161 24172843036 5509489161 5509489161) (lf 84643) (lf 29581743300) (lf 63555796)) (N (L 53549700 47737896 53549700 53549700) (lf 16105366963338) (lf 58043029) (lf 210263)) (N (L 28635900549 27405621292 28635900549 28635900549) (lf 28201) (lf 63003) (lf 10500112))) (N (N (L 39129733 39868440 39129733 39129733) (L 49100435 14183625169996 49100435 49100435) (lf 11475475102467078) (lf 120551)) (N (L 27017941639 63516 27017941639 27017941639) (lf 24202527876) (lf 29581740172) (lf 64874167)) (N (L 27686409350 24184383528 27686409350 27686409350) (lf 25146780339) (lf 111303) (lf 215393)) (N (L 41759383 47249460 41759383 41759383) (lf 21017) (lf 128715) (lf 26862440464))) (N (N (L 43326085 25004373016 43326085 43326085) (L 19528687039508 71692 19528687039508 19528687039508) (lf 37445) (lf 117413)) (N (L 44898955 41439262 44898955 44898955) (lf 30917873314) (lf 25468493) (lf 33355323)) (N (L 76309 48788524 76309 76309) (lf 47532693) (lf 102039) (lf 213919)) (N (L 48053911 27429214266 48053911 48053911) (lf 33603544234) (lf 25475669) (lf 52465680))) (N (N (L 43848327 14039207417880 43848327 43848327) (L 41759894 85030 41759894 41759894) (lf 27029768328) (lf 94408744)) (N (L 72205 41482270 72205 72205) (lf 21001) (lf 25467465) (lf 212253)) (N (L 11422415381 14045636759596 11422415381 11422415381) (lf 33065624742) (lf 56994457) (lf 99936)) (N (L 29031214228 55638100 29031214228 29031214228) (lf 33322527) (lf 24422941) (lf 27412961296)))))
set_option maxRecDepth 524288 in
private def p8788 : Prog := (q (q (packedGroup 6 0x2a40b307f810610040ab0da83d5027c00e11f408310481d2121403b00e816e104403b0038039010c3d2003c08202c8042003833202a804200383320274083043800e02c80de0bd80820e9839a0ce812e02b80fe0af812602f836a1434083010808102cc00e02c833213d800e0cc80de056812602c84f2002c36600240b300380de0568126152839a0ce82f60da83f208684b502ac50a0728515027c09e0728211027c2ae14440830db81fa0df84e5010c00e007c55a0b880de045814607b804200780aa0c3400f046817a00383a60e6833a02780b202084b5027c09e137417b00381da05e809e138417b0e9839a058c3aa0bd8335046c00e076809e0f8400f058817a046819a0f2844606483a60df81260e68362003828202b843e0c180ea06f843a09d8441066c2ae10d400b00283a505ec42e0da8435058c09e10940c306881c1027c0c2034809e10d81de07484a5030c09e12d809e0e9839a0ce82f605884f1027c09e03080d207481de123409f03080d20278429002c00a0e640c3030836a0778491030c3c605c839a0ce82f610b821a107409f03081b614f404305e809e010801d00ec03a103401f01c801e071403b02d803a05c416308683f1032c0ae03281ea0eb8125002c3aa002415f01e82e9002c2fa0dd40030008009054c02e057412305d853d029c522029852d016c16205783120e2404f013805a0f140e708b823214a40530f384060148451016c3ee01683d901dc19a14e401700582be01d40c3054812101fc302039406b01f8245005c06a09280ea08580c200540c7085825101dc0c601d419b066852d087c2ce06c41c30d781c107cc2de0b881f1049c12613e421b0438261049c5020ab84fd020c082049418f01b818d040c10213484ca09f84c1084c4da07e84d504ac17604a417f05f8521023c08e08741ab14e81aa14c420f082800f0c08289001c006003420b0e683a507bc21205e41570c3831e08840e7042826101dc30608640130558006004807603941af06b8295065c0b60e1418b06782a505ec3be0ed827a0ee416f0dc83b105ac30608240570628539013c04e1058052125404f013805610c415b032838d04ac17a14d412305b824205a832600080e5040c10209c8269040c4c609b84bd018c18a14e806203c400b002808503cc52e0658541028c2fe02d812901cc15a05481b901ac306083405f02880f1007c2a200740170b08122005805e08e403b07b8069007c10203f803a0078071009c2be03180250aec4aa0ae8471041c54a04184cd0aec20212e404706e83220d78045026c07602642a70a981b10adc2f20cd421b08682950acc3fe09e851d064c2b2152418b0648541059c02e01b816606242630208131026c042026420f085824d05cc2f20c241230838121011c17201181c103ec1de10840630cb829100fc03e018402700980f9082c20a0ca831a0af82960328351084c2120838261061c1b20d2834d060c1820618006059c312059429300b8165090c04205a4227112846207f8459087c03e05c420711b849a080848d050c29206c40ab089826101cc0aa01c801504dc32e058412704982ca04d413f081821e0e8833d03ac2ba0ad40e7039814605080ea09041130b7824d039c112039813d0d5c0ea0d5438b001818907ac2f607a42db06782d90acc38a0ac43af0ce85550dcc1ee0e9434301b81890a9c32e0d3407b0d0807a062413b0a982a20eb409702581390b1c0e2040428b0ce83aa0b141eb042812d02ec2fa02e828903bc02a02140d3046819e03b81f207a8372088400f00380d10bbc0d604281390a1c2ee152838a0a1435b0bd830a04283960e081390d5c0e600542c70b183750c5c35a0c58355133c302157439306781b9009c01e00982950e1c2ee15442d305582d1087c3920e1821d088c156088430f054830d058c14e05841670538165057c14e0574183055818105cc15205c416f054816d05ac15205a41870558185063c156063418b0558189091c246095406b0c08069052c302052436b0da837d0ecc2fe02d806909ac26a13342cf02b82890b1c2ce0b1812d0acc0be0bf82890abc3660df414b02d828903bc0ee04681490aac2ae0aa81c106fc2460ba41bb06e82b206f438f0af80fd0b6c2d60b681f10dfc2f20df429b0ec838e0a643a70bd83090dec3a60de406b043812d019c0660008069158c19e07a455f0da8375156c0ee04f43af06781c10eac3ae0ea45570e68549154c28a0e285490dfc3760c2810704183a90cec3ae0df43370d983750ccc0de1534117045813d0adc3060858295023c33a0cd82b5022c08a001808d088c07606241230888015047c12204780150c3c04205c425f05382d2059830e0c4825d0b4c00200181720c78189097c1720028189094c25e0b4825100dc14e00d833205943830ec83810a7c06e0214243045801508fc2420a7823d0e2c39a0b9c3ae0e241ef0df81070eb839903dc1060a980f507ac1ee0b981e9153c11a04f454b0bb8309) (packedGroup 5 0x488205000c14e000800a022402b0188005007c0f200140131538012007401b05d8525005c01a00a80f5000c002021801601b81f500fc41a07484a100ec0060638061009c5620978391007c1ee0d5401707b811d002c2d60444007115800a0ae800612c400b00384b1001c00600e8015001c00a06782aa1588392034809a07c82660b6813a001825e06c80ae0e1812605080ce0a7825608d8041002c00a005c006117400b00184b60028006137801605481aa14e828e069809615140070078006049800a0138549007c0260078006049800a034854a0e682e60ea82b601a40270bc80060498026152839a0b980de0028225009c316001c026001807e04e82da024813a0e4856206782da0b4829e01e815605082aa099825a08d8101009c00600f802605c804f0e683aa0ad836a11a40270b6819e04e809206c80ce009856100fc00600e813a06782da02481b202b820d009c29e01d400704d800612280820af80e212282c60238129001c006017401701d805a018400700181360228075001c01600980ea00180ee031402700580660138521005c30601c80e20af802605a80160b1803e06e809701881e6078815d024c03606b408307580f901fc03a115406b10280ba119405f00e845a0da845d011c046002849e0768419011c406076844d010c2b20a0827e0fe403b00e809e010803a020404313c803b0da803a0d184ad00ec4ee01084f2010805e00e800a0c182ae04282f60e9839a09e833a146806a04c40430da80a100ec3ea0da80820da809d002c126064803a137812600e800a138403b010803a003847e1398202141403b00e807e06780e203082a602b8386049404302a810a01081260bd830a0e5838201180da0d680960248286073829a08a813d011c0aa01182f60c2839a05884e9011c03a01f819e01180ca06240ab049800e002848101fc07e13c807e028c05e020c1fe141407f049810600284f5017c00e11f800e0da847900ec03a049854a010805e10d8126010854a0e6833a01f8126010854a107805f0e7837a0e6833a0e5838204280b603582ee01780a100ec03a003847604982f60c2839a0b980de02082f6049800e0c2839a0b9814a103403b049800e00e8479010c12606483e204980aa02f804203f80b20fd40ff03880c206280ae0e140bf03f80be0f9820207483c903fc2f603782e608240df0678392158825e08740bf00381960f04083003808102cc2020f940ab0fa80aa02c812502ac00e)) (q (packedGroup 2 0xc4803200582d2093812a0c18186011400b00080760014003002800e00d801e0a4802e000831200e400f00d804a08f81820168026004801a00f80520038205006c18201680260cc8205004c04a05f400b00a81660978036002823e02980e600683dd002c05a0608026097814e0088012) (packedGroup 0 0x280020018056022807a01b83420a780ee)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok8788 : (runProg 5 (evenMask 217) (s8788,get4 s8788 0) p8788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h23 h30 h60 h64 h78 h87 h88 h94 h120 h124 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zl 11 1 [10,15,3,27,43] (by decide)
  have Xab:=zl 14 1 [15,12,6,30,46] (by decide)
  have Xac:=zu 9 1 [8,11,41] (by decide)
  have Xae:=zl 9 1 [8,11,13,1,25] (by decide)
  have Xag:=zu 7 0 [6,5,3] (by decide)
  have Xai:=zl 13 0 [12,15,5,29,45] (by decide)
  have Xaj:=zu 9 0 [11,13,25] (by decide)
  have Xak:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xal:=zl 11 1 [9,15,3,27,43] (by decide)
  have Xam:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xan:=zu 9 1 [11,1,41] (by decide)
  have Xaq:=zl 13 0 [12,15,9,5,29] (by decide)
  have Xar:=zu 7 0 [5,3,39] (by decide)
  have Xat:=zl 13 0 [15,9,5,29,45] (by decide)
  have Xau:=zu 9 0 [11,13,41] (by decide)
  have Xav:=zl 11 1 [10,9,15,3,27] (by decide)
  have Xax:=zu 9 1 [11,25,41] (by decide)
  have Xaz:=zl 6 1 [7,4,2,14,22] (by decide)
  have XaB:=zl 13 0 [12,15,9,5,45] (by decide)
  have XaE:=zl 14 0 [15,12,10,6,46] (by decide)
  have XaF:=zu 9 0 [11,25,41] (by decide)
  have XaG:=zl 11 1 [10,9,15,3,43] (by decide)
  have XaI:=zu 9 1 [1,25,41] (by decide)
  have XaK:=zl 6 1 [7,4,2,22,38] (by decide)
  have XaM:=zl 13 0 [12,15,9,29,45] (by decide)
  have XaN:=zs 9 (by decide)
  have XaP:=zl 14 1 [15,12,10,30,46] (by decide)
  have XaQ:=zu 9 0 [13,25,41] (by decide)
  have XaR:=zl 11 1 [10,9,15,27,43] (by decide)
  have XaS:=zc 5 (by decide)
  have XaV:=zu 5 0 [7,13,21] (by decide)
  have XaX:=zu 3 0 [7,11,35] (by decide)
  have XaY:=zc 4 (by decide)
  have Xba:=zl 3 1 [2,1,7,19,35] (by decide)
  have Xbf:=zl 5 1 [4,7,1,13,21] (by decide)
  have Xbg:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xbh:=zu 3 0 [7,19,35] (by decide)
  have Xbi:=zu 6 0 [7,14,38] (by decide)
  have Xbk:=zl 3 1 [2,7,11,19,35] (by decide)
  have Xbo:=zs 3 (by decide)
  have Xbp:=zl 5 1 [4,7,13,21,37] (by decide)
  have Xbr:=zu 3 0 [11,19,35] (by decide)
  have Xbt:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xbx:=zu 3 0 [7,11,19] (by decide)
  have Xby:=zl 5 1 [7,1,13,21,37] (by decide)
  have XbA:=zu 3 1 [2,11,35] (by decide)
  have XbE:=zs 5 (by decide)
  have XbF:=zu 59 0 [57,51,27] (by decide)
  have XbG:=zu 30 0 [26,14,62] (by decide)
  have XbI:=zl 35 1 [33,39,43,51,3] (by decide)
  have XbK:=zl 20 1 [21,22,16,28,4] (by decide)
  have XbL:=zu 39 0 [37,47,7] (by decide)
  have XbM:=zb 14 0 (by decide)
  have XbN:=zl 26 1 [27,24,30,10,58] (by decide)
  have XbS:=zl 37 1 [36,39,33,53,5] (by decide)
  have XbT:=zl 57 1 [56,59,61,49,25] (by decide)
  have XbU:=zu 21 0 [20,17,53] (by decide)
  have XbV:=zu 41 1 [33,57,9] (by decide)
  have XbW:=zu 27 0 [26,11,59] (by decide)
  have Xca:=zl 17 1 [16,19,21,25,49] (by decide)
  have Xcb:=zl 38 1 [39,36,34,46,54] (by decide)
  have Xcc:=zs 60 (by decide)
  have Xcd:=zu 24 1 [25,26,56] (by decide)
  have Xcf:=zu 28 1 [24,20,12] (by decide)
  have Xch:=zu 35 0 [39,51,3] (by decide)
  have Xcj:=zl 18 1 [19,16,22,2,50] (by decide)
  have Xck:=zu 39 0 [38,35,47] (by decide)
  have Xcm:=zl 25 1 [24,27,29,17,9] (by decide)
  have Xco:=zl 28 1 [29,30,24,12,60] (by decide)
  have Xct:=zu 53 0 [61,37,21] (by decide)
  have Xcu:=zl 20 1 [21,22,16,28,52] (by decide)
  have Xcv:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xcw:=zl 26 1 [27,30,18,10,58] (by decide)
  have Xcy:=zu 33 1 [35,37,41] (by decide)
  have XcB:=zl 37 1 [36,39,45,53,5] (by decide)
  have XcC:=zl 57 1 [56,59,61,41,25] (by decide)
  have XcD:=zu 21 0 [20,5,53] (by decide)
  have XcE:=zl 41 1 [40,43,45,33,9] (by decide)
  have XcF:=zu 27 0 [25,19,59] (by decide)
  have XcJ:=zl 17 1 [16,19,21,1,49] (by decide)
  have XcK:=zl 38 1 [36,34,46,54,6] (by decide)
  have XcM:=zu 25 0 [24,27,17] (by decide)
  have XcO:=zu 28 1 [24,20,60] (by decide)
  have XcQ:=zl 35 1 [34,33,39,43,51] (by decide)
  have XcS:=zu 19 0 [18,27,51] (by decide)
  have XcT:=zu 39 0 [38,35,7] (by decide)
  have XcU:=zl 61 0 [60,63,57,45,29] (by decide)
  have XcV:=zu 26 0 [27,30,18] (by decide)
  have XcW:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XcX:=zl 28 1 [29,30,20,12,60] (by decide)
  have Xda:=zl 47 0 [46,45,43,63,15] (by decide)
  have Xdb:=zl 14 1 [12,10,6,30,46] (by decide)
  have Xde:=zl 20 1 [21,22,16,4,52] (by decide)
  have Xdf:=zl 41 0 [40,43,45,57,9] (by decide)
  have Xdg:=zu 27 0 [26,25,59] (by decide)
  have Xdi:=zu 33 1 [37,41,1] (by decide)
  have Xdl:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xdm:=zl 57 1 [59,61,49,41,25] (by decide)
  have Xdn:=zu 21 0 [17,5,53] (by decide)
  have Xdo:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xdp:=zu 27 0 [25,11,59] (by decide)
  have Xdr:=zu 35 0 [34,33,51] (by decide)
  have Xdt:=zl 18 1 [19,16,22,26,2] (by decide)
  have Xdu:=zu 39 0 [38,37,35] (by decide)
  have Xdw:=zu 25 0 [27,17,9] (by decide)
  have Xdy:=zl 28 1 [29,30,24,20,12] (by decide)
  have Xdz:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XdA:=zl 35 1 [34,33,39,43,3] (by decide)
  have XdC:=zu 19 0 [17,27,51] (by decide)
  have XdD:=zu 39 0 [38,47,7] (by decide)
  have XdE:=zb 11 2 (by decide)
  have XdF:=zl 26 1 [27,24,30,18,10] (by decide)
  have XdH:=zu 30 0 [28,26,62] (by decide)
  have XdM:=zl 37 1 [36,39,33,45,53] (by decide)
  have XdN:=zl 57 1 [56,59,61,49,41] (by decide)
  have XdO:=zl 20 1 [21,16,28,4,52] (by decide)
  have XdP:=zu 41 1 [45,57,9] (by decide)
  have XdQ:=zu 27 0 [26,19,59] (by decide)
  have XdT:=zl 17 1 [16,19,21,25,1] (by decide)
  have XdU:=zl 37 1 [39,33,45,53,5] (by decide)
  have XdW:=zu 24 1 [25,26,28] (by decide)
  have XdY:=zu 27 0 [19,11,59] (by decide)
  have Xea:=zu 35 0 [33,39,51] (by decide)
  have Xec:=zl 18 1 [19,16,22,26,50] (by decide)
  have Xed:=zu 39 0 [38,37,47] (by decide)
  have Xef:=zu 25 1 [17,9,57] (by decide)
  have Xeh:=zl 28 1 [29,30,24,20,60] (by decide)
  have Xej:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xek:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xel:=zu 19 0 [27,3,51] (by decide)
  have Xem:=zu 39 0 [37,35,47] (by decide)
  have Xen:=zb 13 1 (by decide)
  have Xeo:=zl 26 1 [27,24,30,18,58] (by decide)
  have Xeq:=zu 30 0 [28,14,62] (by decide)
  have Xes:=zc 11 (by decide)
  have Xet:=zc 2 (by decide)
  have Xeu:=zc 3 (by decide)
  have Xev:=zu 6 0 [7,2,14] (by decide)
  have Xex:=zs 30 (by decide)
  have Xey:=zs 18 (by decide)
  have Xez:=zu 35 0 [34,33,39] (by decide)
  have XeA:=zl 53 0 [52,49,61,37,21] (by decide)
  have XeB:=zu 24 0 [26,28,56] (by decide)
  have XeD:=zu 26 1 [27,24,58] (by decide)
  have XeF:=zb 7 3 (by decide)
  have XeG:=zl 14 0 [15,12,6,30,46] (by decide)
  have XeH:=zl 30 1 [31,28,26,22,62] (by decide)
  have XeI:=zu 19 0 [18,27,3] (by decide)
  have XeK:=zl 6 1 [7,2,14,22,38] (by decide)
  have XeL:=zl 24 1 [25,26,16,8,56] (by decide)
  have XeN:=zs 61 (by decide)
  have XeQ:=zu 15 1 [14,7,47] (by decide)
  have XeR:=zs 33 (by decide)
  have XeT:=zu 19 1 [23,27,3] (by decide)
  have XeU:=zl 36 1 [37,38,32,52,4] (by decide)
  have XeV:=zu 57 1 [56,61,25] (by decide)
  have XeW:=zu 7 1 [6,3,23] (by decide)
  have XeX:=zl 25 0 [27,29,17,9,57] (by decide)
  have XeY:=zl 41 1 [40,45,33,57,9] (by decide)
  have XeZ:=zu 62 1 [63,60,30] (by decide)
  have Xfa:=zb 18 0 (by decide)
  have Xfb:=zu 17 0 [19,21,25] (by decide)
  have Xfc:=zu 33 1 [41,49,1] (by decide)
  have Xfd:=zu 51 0 [59,35,19] (by decide)
  have Xff:=zu 9 0 [8,13,41] (by decide)
  have Xfg:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xfi:=zb 0 5 (by decide)
  have Xfj:=zu 11 1 [15,3,43] (by decide)
  have Xfk:=zl 28 0 [29,30,24,12,60] (by decide)
  have Xfm:=zb 25 1 (by decide)
  have Xfn:=zu 30 0 [31,26,14] (by decide)
  have Xfo:=zu 47 1 [43,63,15] (by decide)
  have Xfp:=zu 18 1 [19,26,2] (by decide)
  have Xfq:=zu 35 0 [33,39,3] (by decide)
  have Xfr:=zl 54 0 [55,52,50,62,38] (by decide)
  have Xfs:=zl 24 0 [25,28,16,8,56] (by decide)
  have Xfu:=zl 9 1 [8,11,13,25,41] (by decide)
  have Xfv:=zu 26 1 [27,18,10] (by decide)
  have Xfx:=zb 9 2 (by decide)
  have Xfy:=zu 14 1 [15,10,6] (by decide)
  have Xfz:=zl 31 0 [30,29,27,23,15] (by decide)
  have XfB:=zs 36 (by decide)
  have XfC:=zu 57 0 [56,59,61] (by decide)
  have XfD:=zu 7 0 [6,5,39] (by decide)
  have XfF:=zu 27 0 [26,25,19] (by decide)
  have XfH:=zb 13 5 (by decide)
  have XfI:=zl 15 1 [14,13,7,31,47] (by decide)
  have XfJ:=zu 33 0 [37,41,1] (by decide)
  have XfK:=zl 49 1 [51,53,57,33,17] (by decide)
  have XfL:=zl 20 0 [22,16,28,4,52] (by decide)
  have XfM:=zu 37 0 [36,33,5] (by decide)
  have XfN:=zu 57 1 [61,41,25] (by decide)
  have XfO:=zu 7 1 [5,15,23] (by decide)
  have XfP:=zu 25 1 [24,17,9] (by decide)
  have XfR:=zu 63 1 [62,61,47] (by decide)
  have XfS:=zl 11 0 [9,15,3,27,43] (by decide)
  have XfT:=zb 18 5 (by decide)
  have XfU:=zl 17 0 [16,19,25,1,49] (by decide)
  have XfV:=zl 33 1 [32,37,41,49,1] (by decide)
  have XfX:=zu 21 1 [20,17,5] (by decide)
  have XfZ:=zu 26 0 [27,30,10] (by decide)
  have Xgb:=zb 3 1 (by decide)
  have Xgc:=zu 28 1 [30,24,12] (by decide)
  have Xgd:=zl 45 1 [47,41,37,61,13] (by decide)
  have Xge:=zb 26 0 (by decide)
  have Xgf:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xgg:=zl 35 0 [34,33,39,43,3] (by decide)
  have Xgh:=zl 54 0 [55,50,62,38,22] (by decide)
  have Xgk:=zu 26 1 [24,30,58] (by decide)
  have Xgm:=zb 10 1 (by decide)
  have Xgn:=zu 14 1 [12,6,30] (by decide)
  have Xgo:=zl 31 0 [30,27,23,15,63] (by decide)
  have Xgp:=zs 49 (by decide)
  have Xgq:=zu 19 1 [18,17,23] (by decide)
  have Xgs:=zu 57 0 [59,61,41] (by decide)
  have Xgt:=zl 7 0 [6,5,3,15,39] (by decide)
  have Xgu:=zu 25 0 [24,17,57] (by decide)
  have Xgv:=zu 41 1 [43,33,9] (by decide)
  have Xgw:=zu 61 1 [63,57,45] (by decide)
  have Xgx:=zu 27 0 [26,31,11] (by decide)
  have Xgy:=zb 14 4 (by decide)
  have XgB:=zu 37 0 [39,53,5] (by decide)
  have XgD:=zu 25 1 [27,17,57] (by decide)
  have XgF:=zb 0 0 (by decide)
  have XgG:=zu 11 1 [10,15,27] (by decide)
  have XgH:=zu 27 1 [26,19,11] (by decide)
  have XgJ:=zb 20 2 (by decide)
  have XgK:=zu 17 1 [19,25,49] (by decide)
  have XgM:=zu 23 1 [21,19,55] (by decide)
  have XgN:=zl 38 0 [39,36,34,46,54] (by decide)
  have XgO:=zl 59 0 [58,57,63,51,43] (by decide)
  have XgP:=zl 9 0 [8,11,13,1,25] (by decide)
  have XgQ:=zu 26 0 [30,18,10] (by decide)
  have XgR:=zb 5 2 (by decide)
  have XgT:=zb 27 3 (by decide)
  have XgU:=zu 30 1 [28,26,62] (by decide)
  have XgV:=zs 19 (by decide)
  have XgW:=zu 35 1 [34,33,3] (by decide)
  have XgY:=zu 24 1 [26,28,8] (by decide)
  have Xhc:=zb 11 3 (by decide)
  have Xhe:=zu 19 1 [18,23,3] (by decide)
  have Xhf:=zu 57 0 [59,41,25] (by decide)
  have Xhg:=zu 7 1 [6,5,3] (by decide)
  have Xhh:=zu 25 0 [27,9,57] (by decide)
  have Xhi:=zl 41 1 [40,43,45,33,57] (by decide)
  have Xhj:=zl 62 0 [63,60,58,46,30] (by decide)
  have Xhk:=zu 11 0 [10,9,27] (by decide)
  have Xhl:=zu 27 0 [25,31,19] (by decide)
  have Xhn:=zb 17 2 (by decide)
  have Xho:=zu 33 1 [35,41,1] (by decide)
  have Xhp:=zu 51 0 [50,59,35] (by decide)
  have Xhq:=zl 20 1 [22,16,28,4,52] (by decide)
  have Xhr:=zl 37 0 [36,39,45,53,5] (by decide)
  have Xhs:=zs 58 (by decide)
  have Xht:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xhu:=zl 25 1 [24,27,29,17,57] (by decide)
  have Xhv:=zb 0 3 (by decide)
  have Xhw:=zu 11 1 [9,15,43] (by decide)
  have Xhx:=zl 27 1 [26,31,19,11,59] (by decide)
  have Xhz:=zb 24 1 (by decide)
  have XhB:=zs 24 (by decide)
  have XhC:=zl 38 1 [39,36,34,46,6] (by decide)
  have XhD:=zl 59 0 [58,63,51,43,27] (by decide)
  have XhE:=zl 26 0 [27,30,18,10,58] (by decide)
  have XhG:=zb 6 5 (by decide)
  have XhJ:=zb 28 4 (by decide)
  have XhK:=zu 30 0 [31,28,26] (by decide)
  have XhL:=zl 47 0 [46,45,39,63,15] (by decide)
  have XhM:=zl 18 0 [19,16,22,26,50] (by decide)
  have XhN:=zl 53 0 [55,49,61,37,21] (by decide)
  have XhO:=zl 24 0 [25,26,28,16,8] (by decide)
  have XhQ:=zu 26 1 [27,30,18] (by decide)
  have XhS:=zb 7 4 (by decide)
  have XhT:=zl 14 0 [15,10,6,30,46] (by decide)
  have XhU:=zl 30 1 [31,28,26,14,62] (by decide)
  have XhW:=zl 35 1 [34,33,43,51,3] (by decide)
  have XhY:=zl 6 1 [4,2,14,22,38] (by decide)
  have XhZ:=zl 24 1 [25,28,16,8,56] (by decide)
  have Xib:=zu 61 0 [60,57,53] (by decide)
  have Xic:=zl 10 0 [11,8,14,2,26] (by decide)
  have Xid:=zl 26 1 [24,30,18,10,58] (by decide)
  have Xif:=zb 13 2 (by decide)
  have Xig:=zu 15 1 [11,7,47] (by decide)
  have Xih:=zu 33 0 [35,37,41] (by decide)
  have Xij:=zl 19 1 [18,17,27,3,51] (by decide)
  have Xik:=zs 37 (by decide)
  have Xil:=zu 57 1 [56,41,25] (by decide)
  have Xim:=zu 7 1 [6,15,23] (by decide)
  have Xin:=zu 25 1 [24,27,17] (by decide)
  have Xip:=zu 62 1 [63,58,30] (by decide)
  have Xiq:=zl 11 0 [10,9,15,27,43] (by decide)
  have Xir:=zu 27 0 [31,19,11] (by decide)
  have Xis:=zb 18 1 (by decide)
  have Xit:=zl 17 0 [16,19,21,25,1] (by decide)
  have Xiu:=zl 33 1 [32,35,37,41,1] (by decide)
  have Xiv:=zl 37 1 [36,39,33,45,5] (by decide)
  have Xix:=zu 9 0 [11,13,1] (by decide)
  have Xiy:=zs 26 (by decide)
  have XiA:=zu 11 1 [15,27,43] (by decide)
  have XiB:=zl 28 0 [29,30,20,12,60] (by decide)
  have XiC:=zb 25 2 (by decide)
  have XiD:=zu 30 0 [31,26,62] (by decide)
  have XiE:=zl 47 1 [46,45,43,39,15] (by decide)
  have XiF:=zu 18 1 [19,26,50] (by decide)
  have XiG:=zu 35 0 [33,51,3] (by decide)
  have XiH:=zl 54 0 [55,52,50,62,22] (by decide)
  have XiI:=zl 24 0 [26,28,16,8,56] (by decide)
  have XiJ:=zl 9 1 [8,13,1,25,41] (by decide)
  have XiK:=zu 26 1 [27,18,58] (by decide)
  have XiL:=zb 9 3 (by decide)
  have XiM:=zu 14 1 [15,10,30] (by decide)
  have XiN:=zl 31 0 [30,29,27,23,63] (by decide)
  have XiO:=zu 19 0 [17,3,51] (by decide)
  have XiQ:=zu 57 0 [56,59,41] (by decide)
  have XiR:=zu 7 0 [6,3,39] (by decide)
  have XiS:=zu 25 0 [24,27,9] (by decide)
  have XiT:=zl 41 0 [40,43,45,33,9] (by decide)
  have XiU:=zl 61 0 [60,63,53,45,29] (by decide)
  have XiV:=zu 27 0 [26,25,11] (by decide)
  have XiX:=zl 15 1 [14,11,7,31,47] (by decide)
  have XiY:=zl 33 0 [32,35,37,49,1] (by decide)
  have XiZ:=zs 50 (by decide)
  have Xja:=zu 20 1 [21,28,4] (by decide)
  have Xjb:=zu 37 0 [36,53,5] (by decide)
  have Xjc:=zu 57 1 [49,41,25] (by decide)
  have Xjd:=zu 7 1 [3,15,23] (by decide)
  have Xje:=zu 25 1 [24,17,57] (by decide)
  have Xjg:=zu 63 1 [62,55,47] (by decide)
  have Xjh:=zu 11 1 [10,9,15] (by decide)
  have Xji:=zl 27 0 [26,25,31,19,11] (by decide)
  have Xjk:=zb 19 3 (by decide)
  have Xjl:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xjm:=zs 34 (by decide)
  have Xjo:=zu 21 1 [23,17,5] (by decide)
  have Xjq:=zu 9 0 [13,1,25] (by decide)
  have Xjr:=zu 26 0 [24,30,18] (by decide)
  have Xjs:=zb 3 4 (by decide)
  have Xjt:=zu 28 1 [30,24,60] (by decide)
  have Xjv:=zb 26 1 (by decide)
  have Xjw:=zl 35 0 [34,33,43,51,3] (by decide)
  have Xjx:=zs 56 (by decide)
  have Xjy:=zu 24 1 [25,28,8] (by decide)
  have Xjz:=zu 39 0 [35,47,7] (by decide)
  have XjB:=zu 26 1 [24,18,10] (by decide)
  have XjC:=zb 11 0 (by decide)
  have XjD:=zl 14 1 [15,12,10,6,46] (by decide)
  have XjE:=zl 31 0 [29,27,23,15,63] (by decide)
  have XjG:=zu 19 1 [18,17,27] (by decide)
  have XjI:=zu 57 0 [59,61,25] (by decide)
  have XjJ:=zl 7 0 [6,5,15,23,39] (by decide)
  have XjK:=zu 25 0 [24,9,57] (by decide)
  have XjL:=zu 41 1 [45,33,57] (by decide)
  have XjM:=zl 61 1 [60,57,53,45,29] (by decide)
  have XjN:=zu 27 0 [26,31,59] (by decide)
  have XjP:=zb 14 5 (by decide)
  have XjR:=zu 33 1 [35,37,49] (by decide)
  have XjS:=zu 37 0 [33,53,5] (by decide)
  have XjT:=zl 57 1 [56,59,49,41,25] (by decide)
  have XjV:=zu 25 1 [27,9,57] (by decide)
  have XjW:=zb 0 1 (by decide)
  have XjX:=zu 11 1 [10,3,27] (by decide)
  have XjY:=zu 27 1 [25,19,11] (by decide)
  have XjZ:=zb 20 4 (by decide)
  have Xka:=zu 17 1 [21,25,1] (by decide)
  have Xkc:=zl 52 1 [53,54,60,36,20] (by decide)
  have Xkd:=zu 23 1 [21,7,55] (by decide)
  have Xke:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xkf:=zl 59 0 [58,57,63,51,27] (by decide)
  have Xkg:=zl 9 0 [8,11,1,25,41] (by decide)
  have Xkh:=zu 26 0 [30,18,58] (by decide)
  have Xki:=zs 43 (by decide)
  have Xkj:=zb 5 4 (by decide)
  have Xkk:=zs 12 (by decide)
  have Xkm:=zb 28 0 (by decide)
  have Xkn:=zs 14 (by decide)
  have Xko:=zu 30 1 [28,14,62] (by decide)
  have Xkq:=zu 19 0 [18,17,27] (by decide)
  have Xkr:=zu 35 1 [33,43,3] (by decide)
  have Xkt:=zl 6 1 [7,4,2,14,38] (by decide)
  have Xku:=zu 24 1 [26,28,56] (by decide)
  have Xky:=zb 11 4 (by decide)
  have XkA:=zu 19 1 [17,23,27] (by decide)
  have XkC:=zu 57 0 [61,41,25] (by decide)
  have XkD:=zu 7 1 [6,5,15] (by decide)
  have XkE:=zu 25 0 [17,9,57] (by decide)
  have XkF:=zl 62 0 [63,60,54,46,30] (by decide)
  have XkG:=zu 11 0 [10,3,27] (by decide)
  have XkH:=zu 27 0 [25,31,11] (by decide)
  have XkJ:=zb 17 3 (by decide)
  have XkK:=zu 33 1 [37,41,49] (by decide)
  have XkL:=zu 51 0 [50,59,19] (by decide)
  have XkM:=zs 21 (by decide)
  have XkN:=zl 37 0 [36,33,45,53,5] (by decide)
  have XkP:=zl 25 1 [24,27,29,9,57] (by decide)
  have XkQ:=zu 11 1 [9,3,27] (by decide)
  have XkR:=zl 27 1 [25,31,19,11,59] (by decide)
  have XkS:=zb 24 2 (by decide)
  have XkU:=zl 53 0 [52,55,49,61,37] (by decide)
  have XkV:=zu 24 0 [25,26,28] (by decide)
  have XkW:=zl 38 1 [39,36,46,54,6] (by decide)
  have XkX:=zl 59 0 [57,63,51,43,27] (by decide)
  have XkY:=zu 9 1 [8,25,41] (by decide)
  have XkZ:=zu 26 1 [27,24,30] (by decide)
  have Xlb:=zb 7 0 (by decide)
  have Xlc:=zs 47 (by decide)
  have Xld:=zu 30 0 [31,28,14] (by decide)
  have Xle:=zl 47 0 [46,43,39,63,15] (by decide)
  have Xlf:=zl 18 0 [19,16,22,2,50] (by decide)
  have Xlg:=zu 35 0 [34,51,3] (by decide)
  have Xlh:=zu 54 0 [52,62,38] (by decide)
  have Xli:=zl 24 0 [25,26,28,16,56] (by decide)
  have Xlj:=zu 39 0 [38,37,7] (by decide)
  have Xlk:=zu 26 1 [27,30,10] (by decide)
  have Xlm:=zb 7 5 (by decide)
  have Xln:=zu 14 1 [15,12,6] (by decide)
  have Xlo:=zl 30 1 [31,28,22,14,62] (by decide)
  have Xlq:=zu 19 0 [18,3,51] (by decide)
  have Xlr:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xls:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xlt:=zs 7 (by decide)
  have Xlu:=zl 24 1 [26,28,16,8,56] (by decide)
  have Xlv:=zs 41 (by decide)
  have Xlw:=zl 61 0 [60,63,57,53,45] (by decide)
  have Xly:=zs 27 (by decide)
  have Xlz:=zb 13 3 (by decide)
  have XlA:=zl 15 1 [14,13,11,7,31] (by decide)
  have XlB:=zu 33 0 [35,41,49] (by decide)
  have XlC:=zl 20 0 [21,22,16,4,52] (by decide)
  have XlD:=zu 37 0 [36,39,53] (by decide)
  have XlE:=zu 57 1 [61,49,41] (by decide)
  have XlF:=zu 7 1 [5,3,15] (by decide)
  have XlG:=zu 25 1 [24,27,9] (by decide)
  have XlI:=zl 62 1 [60,58,54,46,30] (by decide)
  have XlJ:=zl 11 0 [10,9,3,27,43] (by decide)
  have XlK:=zu 27 0 [31,19,59] (by decide)
  have XlL:=zb 18 2 (by decide)
  have XlM:=zl 17 0 [16,19,21,25,49] (by decide)
  have XlN:=zl 33 1 [32,35,37,49,1] (by decide)
  have XlO:=zs 52 (by decide)
  have XlP:=zu 21 1 [20,23,17] (by decide)
  have XlQ:=zu 26 0 [27,24,18] (by decide)
  have XlS:=zu 11 1 [3,27,43] (by decide)
  have XlT:=zl 28 0 [29,24,20,12,60] (by decide)
  have XlV:=zb 25 4 (by decide)
  have XlW:=zl 12 1 [13,14,8,4,28] (by decide)
  have XlX:=zu 30 0 [31,14,62] (by decide)
  have XlZ:=zu 18 1 [19,2,50] (by decide)
  have Xma:=zl 54 0 [55,52,50,38,22] (by decide)
  have Xmc:=zl 9 1 [11,13,1,25,41] (by decide)
  have Xmd:=zu 26 1 [24,30,18] (by decide)
  have Xme:=zb 9 4 (by decide)
  have Xmf:=zu 14 1 [15,6,30] (by decide)
  have Xmg:=zl 31 0 [30,29,27,15,63] (by decide)
  have Xmj:=zu 57 0 [56,59,25] (by decide)
  have Xmk:=zu 25 0 [24,27,57] (by decide)
  have Xml:=zl 61 0 [63,57,53,45,29] (by decide)
  have Xmm:=zb 14 1 (by decide)
  have Xmn:=zl 15 1 [13,11,7,31,47] (by decide)
  have Xmo:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xmq:=zu 20 1 [21,28,52] (by decide)
  have Xmr:=zu 37 0 [39,33,53] (by decide)
  have Xms:=zl 7 1 [6,5,3,15,39] (by decide)
  have Xmt:=zu 25 1 [24,9,57] (by decide)
  have Xmv:=zu 63 1 [61,55,47] (by decide)
  have Xmw:=zu 11 1 [10,9,3] (by decide)
  have Xmx:=zu 27 1 [26,25,19] (by decide)
  have Xmy:=zb 20 0 (by decide)
  have Xmz:=zu 17 1 [19,21,25] (by decide)
  have XmC:=zl 21 1 [20,17,29,5,53] (by decide)
  have XmD:=zs 38 (by decide)
  have XmE:=zl 58 1 [59,56,62,50,26] (by decide)
  have XmF:=zu 9 0 [13,1,41] (by decide)
  have XmG:=zu 26 0 [24,30,10] (by decide)
  have XmH:=zb 3 5 (by decide)
  have XmI:=zl 11 1 [10,9,3,27,43] (by decide)
  have XmJ:=zu 28 1 [30,20,12] (by decide)
  have XmL:=zb 26 2 (by decide)
  have XmM:=zl 35 0 [34,39,43,51,3] (by decide)
  have XmO:=zu 24 1 [25,28,56] (by decide)
  have XmP:=zl 39 0 [38,37,35,55,7] (by decide)
  have XmS:=zu 26 1 [30,18,10] (by decide)
  have XmT:=zl 43 1 [41,47,35,59,11] (by decide)
  have XmU:=zb 11 1 (by decide)
  have XmV:=zs 32 (by decide)
  have XmX:=zu 19 1 [18,17,3] (by decide)
  have XmY:=zu 57 0 [59,49,41] (by decide)
  have XmZ:=zl 7 0 [6,3,15,23,39] (by decide)
  have Xna:=zs 62 (by decide)
  have Xnd:=zb 17 0 (by decide)
  have Xnf:=zu 33 1 [35,37,1] (by decide)
  have Xng:=zl 37 0 [36,39,33,45,53] (by decide)
  have Xnh:=zl 57 1 [56,61,49,41,25] (by decide)
  have Xnj:=zb 0 2 (by decide)
  have Xnk:=zu 11 1 [9,15,3] (by decide)
  have Xnl:=zl 27 1 [26,25,31,19,59] (by decide)
  have Xnm:=zb 20 5 (by decide)
  have Xnn:=zu 17 1 [21,25,49] (by decide)
  have Xno:=zu 53 0 [52,61,21] (by decide)
  have Xnp:=zu 23 1 [19,7,55] (by decide)
  have Xnq:=zu 38 1 [36,34,6] (by decide)
  have Xnr:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xns:=zl 9 0 [8,13,1,25,41] (by decide)
  have Xnt:=zl 26 0 [27,24,30,10,58] (by decide)
  have Xnv:=zb 6 2 (by decide)
  have Xnx:=zb 28 1 (by decide)
  have Xny:=zu 30 1 [26,14,62] (by decide)
  have Xnz:=zu 19 0 [18,17,3] (by decide)
  have XnA:=zl 24 1 [25,26,28,16,8] (by decide)
  have XnE:=zb 11 5 (by decide)
  have XnF:=zu 15 1 [14,11,7] (by decide)
  have XnH:=zu 19 1 [17,23,3] (by decide)
  have XnJ:=zl 57 0 [56,61,49,41,25] (by decide)
  have XnK:=zu 7 1 [6,5,23] (by decide)
  have XnL:=zl 25 0 [24,27,29,17,57] (by decide)
  have XnM:=zl 41 1 [40,43,45,57,9] (by decide)
  have XnN:=zl 62 0 [63,58,54,46,30] (by decide)
  have XnO:=zu 11 0 [9,3,27] (by decide)
  have XnP:=zu 27 0 [25,31,59] (by decide)
  have XnR:=zb 17 4 (by decide)
  have XnS:=zu 51 0 [49,59,35] (by decide)
  have XnT:=zu 21 0 [20,17,5] (by decide)
  have XnU:=zu 37 1 [36,33,5] (by decide)
  have XnW:=zu 9 0 [8,11,13] (by decide)
  have XnX:=zl 25 1 [24,27,17,9,57] (by decide)
  have XnY:=zb 0 4 (by decide)
  have XnZ:=zu 11 1 [9,3,43] (by decide)
  have Xoa:=zs 28 (by decide)
  have Xoc:=zb 24 3 (by decide)
  have Xod:=zl 17 1 [16,19,25,1,49] (by decide)
  have Xoe:=zl 34 1 [35,32,38,50,2] (by decide)
  have Xof:=zl 53 0 [52,55,49,61,21] (by decide)
  have Xog:=zu 24 0 [25,26,8] (by decide)
  have Xoh:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xoi:=zu 9 1 [11,1,25] (by decide)
  have Xoj:=zu 26 1 [27,24,18] (by decide)
  have Xol:=zb 7 1 (by decide)
  have Xon:=zl 28 1 [29,24,20,12,60] (by decide)
  have Xoo:=zl 47 0 [46,45,43,39,63] (by decide)
  have Xop:=zb 31 0 (by decide)
  have Xoq:=zu 30 0 [31,28,62] (by decide)
  have Xor:=zu 47 1 [45,63,15] (by decide)
  have Xos:=zl 18 0 [19,16,26,2,50] (by decide)
  have Xot:=zu 54 0 [50,62,38] (by decide)
  have Xou:=zl 24 0 [25,26,16,8,56] (by decide)
  have Xow:=zl 9 1 [8,11,13,1,41] (by decide)
  have Xox:=zu 26 1 [27,30,58] (by decide)
  have Xoz:=zb 9 0 (by decide)
  have XoA:=zu 14 1 [15,12,30] (by decide)
  have XoB:=zl 30 1 [31,26,22,14,62] (by decide)
  have XoD:=zu 19 0 [17,27,3] (by decide)
  have XoE:=zs 57 (by decide)
  have XoF:=zs 25 (by decide)
  have XoG:=zu 41 0 [33,57,9] (by decide)
  have XoH:=zl 61 0 [60,63,57,53,29] (by decide)
  have XoI:=zu 27 0 [26,25,31] (by decide)
  have XoJ:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XoK:=zb 13 4 (by decide)
  have XoL:=zl 15 1 [14,13,11,31,47] (by decide)
  have XoM:=zu 33 0 [37,41,49] (by decide)
  have XoN:=zl 20 0 [21,16,28,4,52] (by decide)
  have XoO:=zu 37 0 [36,33,53] (by decide)
  have XoP:=zu 57 1 [61,49,25] (by decide)
  have XoQ:=zu 7 1 [5,3,23] (by decide)
  have XoR:=zu 25 1 [24,27,57] (by decide)
  have XoT:=zu 63 1 [62,61,55] (by decide)
  have XoU:=zl 11 0 [10,15,3,27,43] (by decide)
  have XoV:=zu 27 0 [31,11,59] (by decide)
  have XoW:=zs 45 (by decide)
  have XoX:=zb 18 4 (by decide)
  have XoY:=zl 17 0 [16,19,21,1,49] (by decide)
  have XoZ:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xpb:=zu 21 1 [20,23,5] (by decide)
  have Xpe:=zb 3 0 (by decide)
  have Xpf:=zu 28 1 [30,24,20] (by decide)
  have Xph:=zb 25 5 (by decide)
  have Xpi:=zu 30 0 [28,26,14] (by decide)
  have Xpk:=zu 18 1 [26,2,50] (by decide)
  have Xpl:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xpm:=zl 54 0 [55,52,62,38,22] (by decide)
  have Xpn:=zu 24 1 [25,26,8] (by decide)
  have Xpo:=zu 39 0 [37,35,7] (by decide)
  have Xpq:=zs 10 (by decide)
  have Xpr:=zu 26 1 [24,30,10] (by decide)
  have Xpt:=zb 9 5 (by decide)
  have Xpu:=zu 14 1 [12,10,30] (by decide)
  have Xpv:=zl 31 0 [30,29,23,15,63] (by decide)
  have Xpw:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xpx:=zl 19 0 [17,23,27,3,51] (by decide)
  have Xpz:=zu 57 0 [59,61,49] (by decide)
  have XpA:=zl 7 0 [6,5,3,15,23] (by decide)
  have XpB:=zu 25 0 [24,17,9] (by decide)
  have XpC:=zu 41 1 [43,33,57] (by decide)
  have XpD:=zu 61 1 [60,63,57] (by decide)
  have XpF:=zu 27 0 [26,31,19] (by decide)
  have XpG:=zb 14 2 (by decide)
  have XpI:=zl 33 0 [32,37,41,49,1] (by decide)
  have XpK:=zu 20 1 [28,4,52] (by decide)
  have XpL:=zu 37 0 [39,33,5] (by decide)
  have XpM:=zs 8 (by decide)
  have XpN:=zu 25 1 [27,17,9] (by decide)
  have XpP:=zl 63 1 [62,61,59,47,31] (by decide)
  have XpQ:=zu 11 1 [10,15,3] (by decide)
  have XpR:=zu 27 1 [26,25,11] (by decide)
  have XpS:=zb 20 1 (by decide)
  have XpT:=zu 17 1 [19,25,1] (by decide)
  have XpW:=zu 23 1 [21,19,7] (by decide)
  have XpX:=zu 38 0 [39,54,6] (by decide)
  have XpY:=zu 26 0 [24,30,58] (by decide)
  have XpZ:=zb 5 1 (by decide)
  have Xqa:=zu 28 1 [30,20,60] (by decide)
  have Xqc:=zb 26 4 (by decide)
  have Xqd:=zl 13 0 [12,9,5,29,45] (by decide)
  have Xqe:=zu 30 1 [28,26,14] (by decide)
  have Xqf:=zl 18 1 [16,22,26,2,50] (by decide)
  have Xqg:=zl 35 0 [33,39,43,51,3] (by decide)
  have Xqh:=zl 56 0 [57,58,60,40,24] (by decide)
  have Xqi:=zu 6 1 [2,14,38] (by decide)
  have Xqj:=zu 24 1 [25,8,56] (by decide)
  have Xqk:=zl 39 0 [37,35,47,55,7] (by decide)
  have Xqn:=zu 26 1 [30,18,58] (by decide)
  have Xqr:=zu 19 1 [18,23,27] (by decide)
  have Xqt:=zu 57 0 [59,49,25] (by decide)
  have Xqu:=zl 7 0 [5,3,15,23,39] (by decide)
  have Xqv:=zu 25 0 [27,17,57] (by decide)
  have Xqw:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xqx:=zs 11 (by decide)
  have Xqz:=zb 17 1 (by decide)
  have XqA:=zu 33 1 [35,41,49] (by decide)
  have XqB:=zl 50 1 [51,54,58,34,18] (by decide)
  have XqC:=zl 37 0 [36,39,33,45,5] (by decide)
  have XqF:=zu 11 1 [9,15,27] (by decide)
  have XqG:=zl 27 1 [26,25,31,11,59] (by decide)
  have XqI:=zb 24 0 (by decide)
  have XqJ:=zu 53 0 [49,61,21] (by decide)
  have XqK:=zl 23 1 [22,21,19,31,7] (by decide)
  have XqL:=zl 59 0 [58,57,51,43,27] (by decide)
  have XqM:=zu 9 1 [8,11,25] (by decide)
  have XqN:=zl 26 0 [27,24,18,10,58] (by decide)
  have XqP:=zb 6 4 (by decide)
  have XqS:=zb 28 2 (by decide)
  have XqT:=zl 14 0 [15,12,10,30,46] (by decide)
  have XqU:=zl 30 1 [31,28,26,22,14] (by decide)
  have XqV:=zu 19 0 [18,17,51] (by decide)
  have XqX:=zl 6 1 [7,4,14,22,38] (by decide)
  have XqY:=zl 24 1 [25,26,28,16,56] (by decide)
  have Xra:=zl 60 1 [61,62,56,52,28] (by decide)
  have Xrb:=zl 26 1 [27,24,18,10,58] (by decide)
  have Xrd:=zb 13 0 (by decide)
  have Xre:=zu 15 1 [14,11,47] (by decide)
  have Xrg:=zu 19 1 [17,27,3] (by decide)
  have Xri:=zu 57 1 [56,61,41] (by decide)
  have Xrj:=zu 7 1 [6,3,15] (by decide)
  have Xrk:=zl 25 0 [24,27,29,9,57] (by decide)
  have Xrl:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xrm:=zu 62 1 [63,60,58] (by decide)
  have Xrn:=zl 11 0 [10,9,15,3,27] (by decide)
  have Xro:=zb 17 5 (by decide)
  have Xrp:=zs 17 (by decide)
  have Xrq:=zu 33 1 [37,49,1] (by decide)
  have Xrr:=zu 51 0 [49,59,19] (by decide)
  have Xrs:=zu 37 1 [33,45,5] (by decide)
  have Xru:=zu 9 0 [8,13,25] (by decide)
  have Xrv:=zl 25 1 [24,29,17,9,57] (by decide)
  have Xrx:=zu 11 1 [15,3,27] (by decide)
  have Xry:=zu 28 0 [30,24,20] (by decide)
  have XrA:=zb 24 4 (by decide)
  have XrB:=zl 17 1 [16,21,25,1,49] (by decide)
  have XrC:=zs 35 (by decide)
  have XrD:=zl 53 0 [52,55,49,37,21] (by decide)
  have XrE:=zu 24 0 [25,28,56] (by decide)
  have XrF:=zu 26 1 [27,24,10] (by decide)
  have XrH:=zb 7 2 (by decide)
  have XrJ:=zl 28 1 [30,24,20,12,60] (by decide)
  have XrK:=zl 47 0 [46,45,43,39,15] (by decide)
  have XrL:=zb 31 1 (by decide)
  have XrM:=zp false [15,29] [40] 0 0 (by decide)
  have XrN:=zp false [15,29] [40] 1 0 (by decide)
  have XrO:=zp false [15,29] [46] 0 0 (by decide)
  have XrP:=zp false [15,29] [46] 0 1 (by decide)
  have XrQ:=zp false [15,27,29] [] 0 0 (by decide)
  have XrR:=zp false [15,29,30] [] 0 0 (by decide)
  have XrS:=zp false [15,29,39] [] 0 0 (by decide)
  have XrT:=zp false [15,29,51] [] 0 0 (by decide)
  have XrU:=zp false [15,29,53] [] 0 0 (by decide)
  have XrV:=zp false [15,29,54] [] 0 0 (by decide)
  have XrW:=zp false [15,29,57] [] 0 0 (by decide)
  have XrX:=zp true [7,61,62] [] 0 0 (by decide)
  have XrY:=zp true [22,41,62] [] 0 0 (by decide)
  have XrZ:=zp false [15,20,29] [] 0 0 (by decide)
  have Xsa:=zp true [14,22,62] [] 0 0 (by decide)
  have Xsb:=zp true [21,35,38] [] 0 0 (by decide)
  have Xsc:=zp true [7,11,14] [] 0 0 (by decide)
  have Xsd:=zp true [13,19,35] [] 0 0 (by decide)
  have Xse:=zp true [19,22,28] [] 0 0 (by decide)
  have Xsf:=zp true [21,38,47] [] 0 0 (by decide)
  have Xsg:=zp true [7,14,22] [] 0 0 (by decide)
  have Xsh:=zp true [11,21,25] [] 0 0 (by decide)
  have Xsi:=zp false [3,15,29] [] 0 0 (by decide)
  have Xsj:=zp true [13,22,62] [] 0 0 (by decide)
  have Xsk:=zp true [19,26,47] [] 0 0 (by decide)
  have Xsl:=zb 51 4 (by decide)
  have Xsm:=zp true [22,25,62] [] 0 0 (by decide)
  have Xsn:=zp true [7,22,25] [] 0 0 (by decide)
  have Xso:=zp true [11,22,35] [] 0 0 (by decide)
  have Xsp:=zp false [9,15,29] [] 0 0 (by decide)
  have Xsq:=zp true [14,21,22] [] 0 0 (by decide)
  have Xsr:=zp true [21,22,47] [] 0 0 (by decide)
  have Xss:=zc 6 (by decide)
  have Xst:=zp true [22,28,61] [] 0 0 (by decide)
  have Xsu:=zp true [7,22,61] [] 0 0 (by decide)
  have Xsv:=zp true [11,13,19] [] 0 0 (by decide)
  have Xsw:=zp true [22,61,62] [] 0 0 (by decide)
  have Xsx:=zp true [11,61,62] [] 0 0 (by decide)
  have Xsy:=zp false [15,24,29] [] 0 0 (by decide)
  have Xsz:=zp true [21,35,47] [] 0 0 (by decide)
  have XsA:=zp true [7,11,22] [] 0 0 (by decide)
  have XsB:=zp true [11,19,22] [] 0 0 (by decide)
  have XsC:=zp true [26,28,62] [] 0 0 (by decide)
  have XsD:=zp true [13,21,22] [] 0 0 (by decide)
  have XsE:=zp true [19,22,35] [] 0 0 (by decide)
  have XsF:=zb 47 0 (by decide)
  have XsG:=zp true [22,25,26] [] 0 0 (by decide)
  have XsH:=zp true [11,22,25] [] 0 0 (by decide)
  have XsI:=zp false [3,18,29] [] 0 0 (by decide)
  have XsJ:=zp true [13,25,62] [] 0 0 (by decide)
  have XsK:=zp true [19,26,61] [] 0 0 (by decide)
  have XsL:=zc 8 (by decide)
  have XsM:=zp true [22,26,61] [] 0 0 (by decide)
  have XsN:=zp true [7,22,26] [] 0 0 (by decide)
  have XsO:=zp true [11,22,61] [] 0 0 (by decide)
  have XsP:=zp false [15,17,18] [] 0 0 (by decide)
  have XsQ:=zp true [14,22,25] [] 0 0 (by decide)
  have XsR:=zp true [21,22,61] [] 0 0 (by decide)
  have XsS:=zp true [7,22] [32] 0 1 (by decide)
  have XsT:=zp true [22,28,62] [] 0 0 (by decide)
  have XsU:=zp true [7,22,62] [] 0 0 (by decide)
  have XsV:=zp true [11,13,62] [] 0 0 (by decide)
  have XsW:=zp true [25,28,62] [] 0 0 (by decide)
  have XsX:=zp true [13,14,22] [] 0 0 (by decide)
  have XsY:=zp true [19,21,22] [] 0 0 (by decide)
  have XsZ:=zb 41 1 (by decide)
  have Xta:=zp true [21,37,38] [] 0 0 (by decide)
  have Xtb:=zp true [7,11,62] [] 0 0 (by decide)
  have Xtc:=zp true [13,22,28] [] 0 0 (by decide)
  have Xtd:=zp true [19,22,62] [] 0 0 (by decide)
  have Xte:=zb 47 1 (by decide)
  have Xtf:=zp true [22,25,28] [] 0 0 (by decide)
  have Xtg:=zp true [7,19,22] [] 0 0 (by decide)
  have Xth:=zp true [11,22,26] [] 0 0 (by decide)
  have Xti:=zp false [3,29,33] [] 0 0 (by decide)
  have Xtj:=zp true [13,28,62] [] 0 0 (by decide)
  have Xtk:=zp true [21,22,26] [] 0 0 (by decide)
  have Xtl:=zb 61 1 (by decide)
  have Xtm:=zp true [22,26,62] [] 0 0 (by decide)
  have Xtn:=zp true [7,22,28] [] 0 0 (by decide)
  have Xto:=zp true [11,35,62] [] 0 0 (by decide)
  have Xtp:=zp false [15,17,29] [] 0 0 (by decide)
  have Xtq:=zp true [14,22,28] [] 0 0 (by decide)
  have Xtr:=zp true [21,22,62] [] 0 0 (by decide)
  have Xts:=zp true [22,38] [32] 0 1 (by decide)
  have Xtt:=zp true [22,41,47] [] 0 0 (by decide)
  have Xtu:=zp true [7,35,61] [] 0 0 (by decide)
  have Xtv:=zp true [11,14,22] [] 0 0 (by decide)
  have Xtw:=zp true [25,61,62] [] 0 0 (by decide)
  have Xtx:=zp true [13,19,25] [] 0 0 (by decide)
  have Xty:=zp true [19,22,26] [] 0 0 (by decide)
  have Xtz:=zb 42 0 (by decide)
  have XtA:=zp true [21,37,47] [] 0 0 (by decide)
  have XtB:=zp true [7,13,19] [] 0 0 (by decide)
  have XtC:=zp true [11,21,22] [] 0 0 (by decide)
  have XtD:=zp true [13,22,61] [] 0 0 (by decide)
  have XtE:=zp true [19,25,47] [] 0 0 (by decide)
  have XtF:=zb 47 2 (by decide)
  have XtG:=zp true [22,25,61] [] 0 0 (by decide)
  have XtH:=zp true [7,19,35] [] 0 0 (by decide)
  have XtI:=zp true [11,22,28] [] 0 0 (by decide)
  have XtJ:=zp false [5,15,29] [] 0 0 (by decide)
  have XtK:=zp true [14,19,22] [] 0 0 (by decide)
  have XtL:=zp true [21,22,28] [] 0 0 (by decide)
  have XtM:=zc 7 (by decide)
  have XtN:=zp true [22,28,37] [] 0 0 (by decide)
  have XtO:=zp true [7,22,35] [] 0 0 (by decide)
  have XtP:=zp false [15,18,29] [] 0 0 (by decide)
  have XtQ:=zp true [14,22,61] [] 0 0 (by decide)
  have XtR:=zp true [21,35,37] [] 0 0 (by decide)
  have XtS:=zp true [22,47] [32] 0 1 (by decide)
  have XtT:=zp true [22,41,61] [] 0 0 (by decide)
  have XtU:=zp true [7,37,61] [] 0 0 (by decide)
  have XtW:=zu 6 0 [7,4,38] (by decide)
  have XtX:=zu 3 1 [7,19,35] (by decide)
  have XtY:=zl 5 0 [4,7,1,21,37] (by decide)
  have XtZ:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xua:=zl 3 0 [2,7,11,19,35] (by decide)
  have Xub:=zl 6 0 [7,4,2,22,38] (by decide)
  have Xuc:=zs 1 (by decide)
  have Xue:=zu 5 1 [4,21,37] (by decide)
  have Xug:=zu 3 1 [2,11,19] (by decide)
  have Xuh:=zu 6 1 [7,2,38] (by decide)
  have Xuj:=zs 4 (by decide)
  have Xuk:=zu 5 0 [4,13,21] (by decide)
  have Xun:=zu 3 1 [1,11,19] (by decide)
  have Xur:=zu 5 0 [7,13,37] (by decide)
  have Xus:=zu 3 0 [2,7,19] (by decide)
  have Xut:=zl 5 1 [4,1,13,21,37] (by decide)
  have Xuw:=zu 3 1 [11,19,35] (by decide)
  have Xuy:=zl 5 0 [4,7,13,21,37] (by decide)
  have Xuz:=zl 3 0 [1,7,11,19,35] (by decide)
  have XuA:=zu 6 1 [7,4,14] (by decide)
  have XuC:=zl 3 1 [2,1,11,19,35] (by decide)
  have XuD:=zl 4 1 [5,6,12,20,36] (by decide)
  have XuE:=zu 5 1 [7,1,37] (by decide)
  have XuG:=zu 6 1 [7,14,38] (by decide)
  have XuJ:=zl 1 1 [3,5,9,17,33] (by decide)
  have XuK:=zu 5 0 [4,13,37] (by decide)
  have XuL:=zl 2 1 [3,6,10,18,34] (by decide)
  have XuM:=zl 5 1 [4,7,1,13,37] (by decide)
  have XuO:=zu 3 1 [1,11,35] (by decide)
  have XuS:=zu 5 0 [7,21,37] (by decide)
  have XuT:=zu 3 0 [1,7,11] (by decide)
  have XuV:=zl 3 0 [2,1,7,19,35] (by decide)
  have XuW:=zu 6 0 [4,14,38] (by decide)
  have XuY:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xva:=zl 5 0 [7,1,13,21,37] (by decide)
  have Xvb:=zu 3 1 [2,7,11] (by decide)
  have Xvc:=zu 6 1 [7,4,38] (by decide)
  have Xvg:=zu 5 1 [7,21,37] (by decide)
  have Xvh:=zu 3 1 [2,19,35] (by decide)
  have Xvi:=zu 6 1 [4,14,38] (by decide)
  have Xvl:=zs 2 (by decide)
  have Xvm:=zu 5 0 [7,1,13] (by decide)
  have Xvn:=zl 5 1 [4,7,1,21,37] (by decide)
  have Xvo:=zu 3 1 [7,11,19] (by decide)
  have Xvr:=zu 5 0 [13,21,37] (by decide)
  have Xvs:=zs 6 (by decide)
  have Xvu:=zl 3 0 [2,1,11,19,35] (by decide)
  have Xvv:=zl 6 0 [7,4,2,14,22] (by decide)
  have Xvw:=zl 3 1 [2,1,7,11,35] (by decide)
  have Xvz:=zu 5 1 [4,7,37] (by decide)
  have XvB:=zu 3 1 [2,7,35] (by decide)
  have XvC:=zu 6 1 [7,2,14] (by decide)
  have XvF:=zu 5 0 [4,7,13] (by decide)
  have XvG:=zu 5 1 [1,21,37] (by decide)
  have XvI:=zu 3 1 [1,7,11] (by decide)
  have XvM:=zu 3 0 [2,7,11] (by decide)
  have XvO:=zu 3 1 [7,11,35] (by decide)
  have XvR:=zl 5 0 [4,7,1,13,37] (by decide)
  have XvS:=zu 6 0 [7,4,14] (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u56 := (R u120 (zs 55 (by decide)) 120)
  have u119 := (R u128 (R u120 (R u88 (zu 55 1 [54,63,23] (by decide)) 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 (zu 55 1 [53,63,23] (by decide)) 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 (zu 55 1 [51,63,23] (by decide)) 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 (zu 55 1 [63,39,23] (by decide)) 88) 120) 128)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xad:=bk109.1.1.1.2.1
  have Xaf:=bk109.1.1.1.2.2.1
  have Xah:=bk107.1.1.1.1.2.2
  have Xao:=bk109.1.1.1.1.2
  have Xap:=bk43.1.1.1.1.1
  have Xas:=bk107.1.1.2.1.1
  have Xaw:=bk45.1.1.1.1.1
  have Xay:=bk109.1.1.1.1.1
  have XaA:=bk43.1.1.1.2.2.1
  have XaC:=bk65.2.2.2.2.2.2
  have XaD:=bk107.1.1.1.2.1.2
  have XaH:=bk45.1.1.1.1.2.1
  have XaJ:=bk109.1.1.1.2.2.2
  have XaL:=bk107.1.1.1.1.1
  have XaO:=bk107.1.1.1.2.2.1
  have XaT:=bk65.1.1.1.1.2.1
  have XaU:=bk65.2.1.1.2.1.2
  have XaW:=bk65.1.1.2.2.1.2
  have XaZ:=bk65.1.2.1.1.2.2
  have Xbb:=bk65.1.2.2.1.1
  have Xbc:=bk65.2.2.1.2.2.1
  have Xbd:=bk65.1.1.1.2.1
  have Xbe:=bk65.2.1.1.1.2.1
  have Xbj:=bk65.1.2.1.2.1.1
  have Xbl:=bk65.1.2.1.1.2.1
  have Xbm:=bk65.2.2.1.2.2.2
  have Xbn:=bk65.1.1.2.1.2.1
  have Xbq:=bk65.1.2.1.2.1.2
  have Xbs:=bk65.1.2.2.1.2.1
  have Xbu:=bk65.2.1.2.1.2.2
  have Xbv:=bk65.2.2.1.1.1
  have Xbw:=bk65.1.1.2.2.2.1
  have Xbz:=bk65.1.2.1.2.2.1
  have XbB:=bk65.1.2.1.2.2.2
  have XbC:=bk65.2.2.1.1.2.2
  have XbD:=bk65.2.1.2.1.1
  have XbH:=bk45.2.2.1.2.1
  have XbJ:=bk113.2.1.2.2.2.1
  have XbO:=bk107.2.1.1.2.2.1
  have XbP:=bk65.2.1.2.2.2.1
  have XbQ:=bk113.1.1.1.2.2.1
  have XbR:=bk65.1.2.2.2.2.1
  have XbX:=bk109.1.2.2.2.1
  have XbY:=bk107.1.1.2.2.1.1
  have XbZ:=bk113.1.1.2.2.1
  have Xce:=bk107.2.1.1.1.1
  have Xcg:=bk109.1.2.1.1.2
  have Xci:=bk113.1.2.1.2.1
  have Xcl:=bk109.2.2.1.2.1
  have Xcn:=bk107.2.1.1.2.1.2
  have Xcp:=bk45.2.2.1.1.2.2
  have Xcq:=bk1.2.1.2.2.1.2
  have Xcr:=bk109.2.1.2.2.1
  have Xcs:=bk109.1.1.2.1.1
  have Xcx:=bk45.2.1.1.1.1
  have Xcz:=bk113.1.1.1.2.2.2
  have XcA:=bk65.1.2.2.2.2.2
  have XcG:=bk109.2.1.1.1.1
  have XcH:=bk107.1.1.2.2.2.2
  have XcI:=bk113.1.1.2.1.2.1
  have XcL:=bk45.2.2.2.2.1.1
  have XcN:=bk107.1.2.2.2.1.1
  have XcP:=bk109.2.1.2.1.1
  have XcR:=bk113.2.1.1.2.2.2
  have XcY:=bk45.2.1.2.2.2.2
  have XcZ:=bk65.2.1.2.2.1.1
  have Xdc:=bk109.1.1.2.1.2
  have Xdd:=bk113.2.2.2.1.2.1
  have Xdh:=bk45.1.2.2.1.2.2
  have Xdj:=bk113.1.1.1.1.2.2
  have Xdk:=bk65.2.1.1.1.1
  have Xdq:=bk109.1.2.2.1.2
  have Xds:=bk113.1.2.1.1.2.2
  have Xdv:=bk45.2.2.2.1.1
  have Xdx:=bk107.1.2.1.2.2.2
  have XdB:=bk113.2.1.1.1.2.1
  have XdG:=bk107.2.1.2.1.2.1
  have XdI:=bk45.2.1.2.2.2.1
  have XdJ:=bk65.2.1.2.2.1.2
  have XdK:=bk113.1.1.1.2.1
  have XdL:=bk65.1.2.2.2.1.2
  have XdR:=bk45.2.1.1.2.2.2
  have XdS:=bk113.1.1.2.1.2.2
  have XdV:=bk107.2.2.1.2.2.2
  have XdX:=bk107.1.2.2.2.1.2
  have XdZ:=bk109.1.2.1.2.1
  have Xeb:=bk113.1.2.2.2.2.2
  have Xee:=bk45.2.2.2.2.1.2
  have Xeg:=bk107.1.2.1.2.2.1
  have Xei:=bk45.2.2.1.1.2.1
  have Xep:=bk107.2.1.2.1.1
  have Xer:=bk45.2.1.2.1.2.2
  have Xew:=bk45.1.1.1.2.2.1
  have XeC:=bk45.2.2.2.1.2.2
  have XeE:=bk43.2.1.2.2.1.2
  have XeJ:=bk113.2.2.2.2.1.2
  have XeM:=bk107.1.2.1.2.1.1
  have XeO:=bk43.1.1.1.2.2.2
  have XeP:=bk45.1.2.1.2.2.1
  have Xfe:=bk43.2.2.2.2.2.1
  have Xfh:=bk107.1.2.2.1.2.2
  have Xfl:=bk109.2.2.1.1.2
  have Xft:=bk45.2.2.2.2.2.1
  have Xfw:=bk107.2.1.2.1.2.2
  have XfA:=bk113.1.1.2.2.2.1
  have XfE:=bk107.1.1.1.1.2.1
  have XfG:=bk109.1.2.2.2.2.2
  have XfQ:=bk43.1.2.2.1.2.2
  have XfY:=bk107.2.2.2.2.2.1
  have Xga:=bk107.2.1.1.1.2.1
  have Xgi:=bk109.2.2.2.1.1
  have Xgj:=bk43.1.1.1.2.1.1
  have Xgl:=bk107.2.1.2.2.1.2
  have Xgr:=bk45.1.2.1.1.2.1
  have Xgz:=bk1.1.2.2.2.2.1
  have XgC:=bk1.2.2.2.2.1.2
  have XgE:=bk43.2.1.1.2.1.2
  have XgI:=bk45.2.1.2.2.1
  have XgL:=bk107.1.1.2.1.2.2
  have XgS:=bk43.2.2.1.1.2.1
  have XgX:=bk113.2.2.2.1.2.2
  have XgZ:=bk43.1.2.1.1.2.1
  have Xha:=bk109.2.2.2.2.1
  have Xhb:=bk43.1.1.2.1.1
  have Xhm:=bk109.1.2.1.2.2.2
  have Xhy:=bk45.2.1.2.1.1
  have XhA:=bk107.1.1.2.2.2.1
  have XhF:=bk43.2.1.2.2.1.1
  have XhH:=bk45.1.1.1.1.2.2
  have XhI:=bk107.2.2.1.1.2.1
  have XhP:=bk45.2.2.2.1.2.1
  have XhR:=bk43.2.1.1.2.2.2
  have XhV:=bk113.1.1.2.1.1
  have XhX:=bk113.2.2.2.2.2.2
  have Xia:=bk107.1.2.1.2.1.2
  have Xie:=bk45.1.2.1.2.1
  have Xii:=bk113.2.1.1.1.1
  have Xio:=bk43.1.2.2.2.1.2
  have Xiw:=bk107.2.2.2.1.1
  have Xiz:=bk107.1.2.2.1.1
  have XiP:=bk45.1.1.2.2.1
  have XiW:=bk109.1.2.2.2.2.1
  have Xjf:=bk43.1.2.2.1.1
  have Xjj:=bk45.2.2.1.1.1
  have Xjp:=bk107.2.2.1.2.2.1
  have Xju:=bk43.2.2.1.2.1.2
  have XjA:=bk109.2.2.1.2.2.2
  have XjH:=bk45.1.2.1.1.1
  have XjO:=bk109.2.1.1.2.1
  have XjQ:=bk1.1.2.2.2.2.2
  have XjU:=bk65.2.2.2.2.2.1
  have Xkb:=bk107.1.1.2.2.1.2
  have Xkl:=bk107.2.2.1.2.1.2
  have Xkp:=bk113.1.1.1.1.2.1
  have Xks:=bk113.2.2.2.2.1.1
  have Xkv:=bk43.1.2.1.2.1.1
  have Xkw:=bk109.2.2.1.2.2.1
  have Xkx:=bk43.1.1.2.1.2.1
  have XkB:=bk109.1.1.2.2.2.2
  have XkI:=bk109.1.2.2.1.1
  have XkO:=bk43.2.2.2.2.1.1
  have XkT:=bk107.1.2.1.1.1
  have Xla:=bk43.2.1.2.1.1
  have Xll:=bk43.2.1.1.2.2.1
  have Xlp:=bk113.1.2.1.1.1
  have Xlx:=bk107.1.1.1.2.1.1
  have XlH:=bk43.2.1.1.1.1
  have XlR:=bk107.2.1.1.1.2.2
  have XlU:=bk109.2.1.2.2.2.1
  have Xmb:=bk109.2.2.2.1.2.2
  have Xmh:=bk113.1.2.1.1.2.1
  have Xmi:=bk45.1.1.2.2.2.2
  have Xmu:=bk43.1.2.1.2.2.2
  have XmA:=bk43.1.1.2.1.2.2
  have XmK:=bk43.2.2.1.1.2.2
  have XmQ:=bk109.2.2.2.2.2.2
  have XmR:=bk43.1.1.1.1.2.1
  have Xnb:=bk107.1.1.1.2.2.2
  have Xnc:=bk109.2.1.1.2.2.2
  have Xne:=bk1.2.1.1.1.1
  have Xni:=bk107.1.2.2.2.2.1
  have Xnu:=bk43.2.1.2.1.2.2
  have Xnw:=bk107.2.2.1.1.2.2
  have XnB:=bk107.1.2.1.1.2.1
  have XnC:=bk43.1.1.1.2.1.2
  have XnD:=bk45.1.2.2.1.2.1
  have XnI:=bk109.1.1.2.2.2.1
  have XnQ:=bk109.1.2.1.2.2.1
  have XnV:=bk43.2.2.2.2.1.2
  have Xob:=bk109.2.2.1.1.1
  have Xok:=bk43.2.1.2.2.2.1
  have Xom:=bk45.1.1.2.1.1
  have Xov:=bk45.2.2.2.2.2.2
  have Xoy:=bk43.2.2.1.1.1
  have XoC:=bk113.1.1.2.2.2.2
  have XoS:=bk43.1.2.2.2.1.1
  have Xpc:=bk107.2.2.2.2.2.2
  have Xpd:=bk107.2.1.1.2.1.1
  have Xpg:=bk109.2.1.2.1.2
  have Xpp:=bk109.2.2.2.1.2.1
  have Xps:=bk107.2.1.2.2.2.1
  have Xpy:=bk45.1.1.2.2.2.1
  have XpE:=bk107.1.1.2.1.2.1
  have XpH:=bk1.1.2.2.2.1.2
  have XpO:=bk43.1.2.1.2.2.1
  have XpU:=bk43.1.1.2.2.2.1
  have XpV:=bk113.2.1.2.2.2.2
  have Xqb:=bk43.2.2.1.2.1.1
  have Xql:=bk109.2.2.2.2.2.1
  have Xqm:=bk43.1.1.1.1.2.2
  have Xqo:=bk45.1.2.2.2.1
  have Xqp:=bk1.2.1.2.2.1.1
  have Xqs:=bk109.1.1.2.2.1
  have Xqy:=bk109.2.1.1.1.2
  have XqD:=bk65.2.2.2.2.1.2
  have XqE:=bk107.1.2.2.2.2.2
  have XqH:=bk45.2.1.2.1.2.1
  have XqO:=bk43.2.1.2.1.2.1
  have XqQ:=bk45.1.1.1.2.1
  have XqR:=bk107.2.2.1.2.1.1
  have XqW:=bk113.2.2.2.2.2.1
  have XqZ:=bk107.1.2.1.1.2.2
  have Xrc:=bk45.1.2.1.2.2.2
  have Xrh:=bk109.1.2.1.1.1
  have Xrt:=bk43.2.2.2.1.2.1
  have Xrw:=bk107.1.2.2.1.2.1
  have Xrz:=bk109.2.1.2.2.2.2
  have XrG:=bk43.2.1.2.2.2.2
  have XrI:=bk45.1.1.1.2.2.2
  by_cases h96 : (∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
    have u86 := (R u120 (R u96 (R u88 (zu 23 1 [21,31,55] (by decide)) 88) 96) 120)
    have u84 := (R u120 (R u96 (R u88 (zu 23 1 [19,31,55] (by decide)) 88) 96) 120)
    have u72 := (R u120 (R u96 (R u88 (zu 23 1 [31,7,55] (by decide)) 88) 96) 120)
    have u95 := (R u128 (R u96 (R u88 (zu 31 1 [30,23,63] (by decide)) 88) 96) 128)
    have u92 := (R u128 (R u96 (R u88 (zu 31 1 [27,23,63] (by decide)) 88) 96) 128)
    have u80 := (R u128 (R u96 (R u88 (zu 31 1 [23,15,63] (by decide)) 88) 96) 128)
    have u127 := (R u128 (R u120 (R u96 (zu 63 1 [62,55,31] (by decide)) 96) 120) 128)
    have u126 := (R u128 (R u120 (R u96 (zu 63 1 [61,55,31] (by decide)) 96) 120) 128)
    have u112 := (R u128 (R u120 (R u96 (zu 63 1 [55,47,31] (by decide)) 96) 120) 128)
    have u41 := (R (R (R (R XrM u16 16) u30 30) u80 80) u94 94)
    have u105 := (R (R (R (R XrN u16 16) u30 30) u80 80) u94 94)
    have u47 := (R (R (R (R XrO u16 16) u30 30) u80 80) u94 94)
    have u111 := (R (R (R (R XrP u16 16) u30 30) u80 80) u94 94)
    have u28 := (R (R (R (R (R XrQ u16 16) u30 30) u80 80) u92 92) u94 94)
    have u31 := (R (R (R (R (R XrR u16 16) u30 30) u80 80) u94 94) u95 95)
    have u40 := (R (R (R (R (R XrS u16 16) u30 30) u80 80) u94 94) u104 104)
    have u52 := (R (R (R (R (R XrT u16 16) u30 30) u80 80) u94 94) u116 116)
    have u54 := (R (R (R (R (R XrU u16 16) u30 30) u80 80) u94 94) u118 118)
    have u55 := (R (R (R (R (R XrV u16 16) u30 30) u80 80) u94 94) u119 119)
    have u50 := (R u54 (R u52 (R u49 (zu 49 0 [48,51,53] (by decide)) 49) 52) 54)
    have u51 := (R u55 (R u52 (R u49 (zu 50 0 [51,48,54] (by decide)) 49) 52) 55)
    have u59 := (R u60 (R u52 (R u28 (zu 59 0 [58,51,27] (by decide)) 28) 52) 60)
    have u58 := (R u60 (R u52 (R u28 XbF 28) 52) 60)
    have u44 := (R u60 (R u52 (R u28 (zu 59 0 [51,43,27] (by decide)) 28) 52) 60)
    have u122 := (R (R (R (R (R XrW u16 16) u30 30) u58 58) u80 80) u94 94)
    have good : Claims4 f s8788 := ⟨⟨⟨⟨⟨XaT,(R (R (R XrX u72 72) u126 126) u127 127),XaT,XaT⟩,⟨(R (R Xaa u80 80) u92 92),(R (R (R XrY u23 23) u87 87) u127 127),(R (R Xaa u80 80) u92 92),(R (R Xaa u80 80) u92 92)⟩,(R u31 XbG 31),XbH⟩,⟨⟨XaU,(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),XaU,XaU⟩,⟨(R (R (R Xab u80 80) u95 95) u111 111),(R (R (R (R XrZ u16 16) u30 30) u80 80) u94 94),(R (R (R Xab u80 80) u95 95) u111 111),(R (R (R Xab u80 80) u95 95) u111 111)⟩,(R (R XbI u104 104) u116 116),XbJ⟩,⟨⟨XaV,(R (R (R Xsa u23 23) u87 87) u127 127),XaV,XaV⟩,(R (R XbK u86 86) u87 87),(R u40 XbL 40),XbM⟩,⟨⟨Xac,(R Xsb u86 86),Xac,Xac⟩,(R (R XbN u92 92) u95 95),XbO,(R Xsc u72 72)⟩⟩,⟨⟨⟨XaW,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),XaW,XaW⟩,⟨Xad,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Xad,Xad⟩,(R u113 XbP 113),XbQ⟩,⟨⟨XaX,(R (R Xsd u78 78) u84 84),XaX,XaX⟩,(R u113 XbR 113),(R (R XbS u104 104) u118 118),(R (R (R u122 XbT 122) u124 124) u126 126)⟩,⟨⟨Xev,(R (R (R Xse u23 23) u84 84) u87 87),Xev,Xev⟩,(R u54 XbU 54),(R u122 XbV 122),XaY⟩,⟨⟨(R Xae u78 78),(R (R Xsf u86 86) u112 112),(R Xae u78 78),(R Xae u78 78)⟩,(R u60 (R u28 XbW 28) 60),XbX,(R (R (R Xsg u23 23) u72 72) u87 87)⟩⟩,⟨⟨⟨XaZ,(R Xsh u86 86),XaZ,XaZ⟩,⟨Xaf,(R (R (R (R Xsi u16 16) u30 30) u80 80) u94 94),Xaf,Xaf⟩,XbY,XbZ⟩,⟨⟨(R (R Xba u72 72) u84 84),(R (R (R (R Xsj u23 23) u78 78) u87 87) u127 127),(R (R Xba u72 72) u84 84),(R (R Xba u72 72) u84 84)⟩,(R (R Xca u84 84) u86 86),(R (R (R Xcb u104 104) u111 111) u119 119),Xcc⟩,⟨⟨Xag,(R (R Xsk u84 84) u112 112),Xag,Xag⟩,Xcd,Xce,Xsl⟩,⟨⟨Xah,(R (R (R Xsm u23 23) u87 87) u127 127),Xah,Xah⟩,Xcf,Xcg,(R (R (R Xsn u23 23) u72 72) u87 87)⟩⟩,⟨⟨⟨Xbb,(R (R Xso u23 23) u87 87),Xbb,Xbb⟩,⟨(R (R Xai u16 16) u30 30),(R (R (R (R Xsp u16 16) u30 30) u80 80) u94 94),(R (R Xai u16 16) u30 30),(R (R Xai u16 16) u30 30)⟩,(R u52 (R u40 Xch 40) 52),Xci⟩,⟨⟨Xbc,(R (R (R Xsq u23 23) u86 86) u87 87),Xbc,Xbc⟩,(R (R Xcj u84 84) u87 87),(R u40 Xck 40),Xcl⟩,⟨⟨Xaj,(R (R (R (R Xsr u23 23) u86 86) u87 87) u112 112),Xaj,Xaj⟩,(R (R Xcm u92 92) u94 94),Xcn,Xss⟩,⟨⟨(R (R Xak u16 16) u44 44),(R (R (R Xst u23 23) u87 87) u126 126),(R (R Xak u16 16) u44 44),(R (R Xak u16 16) u44 44)⟩,(R (R Xco u94 94) u95 95),Xcp,(R (R (R (R Xsu u23 23) u72 72) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨Xbd,(R (R Xsv u78 78) u84 84),Xbd,Xbd⟩,⟨(R (R Xal u80 80) u92 92),(R (R (R (R Xsw u23 23) u87 87) u126 126) u127 127),(R (R Xal u80 80) u92 92),(R (R Xal u80 80) u92 92)⟩,(R u49 Xcq 49),Xcr⟩,⟨⟨Xbe,(R (R Xsx u126 126) u127 127),Xbe,Xbe⟩,⟨(R (R (R Xam u80 80) u95 95) u111 111),(R (R (R (R Xsy u16 16) u30 30) u80 80) u94 94),(R (R (R Xam u80 80) u95 95) u111 111),(R (R (R Xam u80 80) u95 95) u111 111)⟩,Xcs,(R u54 Xct 54)⟩,⟨⟨(R (R (R Xbf u72 72) u78 78) u86 86),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R (R (R Xbf u72 72) u78 78) u86 86),(R (R (R Xbf u72 72) u78 78) u86 86)⟩,(R (R Xcu u86 86) u87 87),(R (R (R Xcv u41 41) u44 44) u58 58),(zb 34 4 (by decide))⟩,⟨⟨Xan,(R (R Xsz u86 86) u112 112),Xan,Xan⟩,(R (R Xcw u92 92) u95 95),Xcx,(R (R (R XsA u23 23) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Xbg 65),(R (R (R XsB u23 23) u84 84) u87 87),(R u65 Xbg 65),(R u65 Xbg 65)⟩,⟨Xao,(R XsC u127 127),Xao,Xao⟩,Xcy,Xcz⟩,⟨⟨Xbh,(R (R (R (R XsD u23 23) u78 78) u86 86) u87 87),Xbh,Xbh⟩,(R u113 XcA 113),(R (R XcB u104 104) u118 118),(R (R (R u122 XcC 122) u124 124) u126 126)⟩,⟨⟨Xbi,(R (R (R XsE u23 23) u84 84) u87 87),Xbi,Xbi⟩,(R u54 XcD 54),(R XcE u105 105),XsF⟩,⟨⟨Xap,(R (R XsG u23 23) u87 87),Xap,Xap⟩,(R u60 (R u28 XcF 28) 60),XcG,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u72 72) u126 126)⟩⟩,⟨⟨⟨Xbj,(R (R XsH u23 23) u87 87),Xbj,Xbj⟩,⟨(R (R Xaq u16 16) u30 30),(R (R XsI u30 30) u94 94),(R (R Xaq u16 16) u30 30),(R (R Xaq u16 16) u30 30)⟩,XcH,XcI⟩,⟨⟨(R (R Xbk u72 72) u84 84),(R (R XsJ u78 78) u127 127),(R (R Xbk u72 72) u84 84),(R (R Xbk u72 72) u84 84)⟩,(R (R XcJ u84 84) u86 86),(R (R XcK u111 111) u119 119),XcL⟩,⟨⟨(R u40 Xar 40),(R (R XsK u84 84) u126 126),(R u40 Xar 40),(R u40 Xar 40)⟩,(R u28 XcM 28),XcN,XsL⟩,⟨⟨Xas,(R (R (R XsM u23 23) u87 87) u126 126),Xas,Xas⟩,XcO,XcP,(R (R (R XsN u23 23) u72 72) u87 87)⟩⟩,⟨⟨⟨Xbl,(R (R (R XsO u23 23) u87 87) u126 126),Xbl,Xbl⟩,⟨(R (R Xat u16 16) u30 30),(R (R XsP u16 16) u80 80),(R (R Xat u16 16) u30 30),(R (R Xat u16 16) u30 30)⟩,(R (R XcQ u104 104) u116 116),XcR⟩,⟨⟨Xbm,(R (R XsQ u23 23) u87 87),Xbm,Xbm⟩,(R u52 (R u28 XcS 28) 52),(R u40 XcT 40),(R (R (R XcU u30 30) u58 58) u64 64)⟩,⟨⟨Xau,(R (R (R (R XsR u23 23) u86 86) u87 87) u126 126),Xau,Xau⟩,(R u31 (R u28 XcV 28) 31),(R (R u107 (R XcW u105 105) 107) u111 111),(R (R (R XsS u23 23) u72 72) u87 87)⟩,⟨⟨(R (R Xav u80 80) u92 92),(R (R (R XsT u23 23) u87 87) u127 127),(R (R Xav u80 80) u92 92),(R (R Xav u80 80) u92 92)⟩,(R (R XcX u94 94) u95 95),XcY,(R (R (R (R XsU u23 23) u72 72) u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨Xbn,(R (R XsV u78 78) u127 127),Xbn,Xbn⟩,⟨Xaw,(R XsW u127 127),Xaw,Xaw⟩,(R u113 XcZ 113),(R (R (R (R Xda u16 16) u44 44) u47 47) u64 64)⟩,⟨⟨Xbo,(R (R (R XsX u23 23) u78 78) u87 87),Xbo,Xbo⟩,(R (R Xdb u95 95) u111 111),Xdc,(R u122 Xdd 122)⟩,⟨⟨(R (R (R Xbp u72 72) u78 78) u86 86),(R (R (R (R XsY u23 23) u84 84) u86 86) u87 87),(R (R (R Xbp u72 72) u78 78) u86 86),(R (R (R Xbp u72 72) u78 78) u86 86)⟩,(R (R Xde u86 86) u87 87),(R (R (R Xdf u41 41) u44 44) u58 58),XsZ⟩,⟨⟨Xax,(R Xta u86 86),Xax,Xax⟩,(R u60 (R u28 Xdg 28) 60),Xdh,(R (R Xtb u72 72) u127 127)⟩⟩,⟨⟨⟨Xbq,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u84 84) u112 112),Xbq,Xbq⟩,⟨Xay,(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),Xay,Xay⟩,Xdi,Xdj⟩,⟨⟨Xbr,(R (R (R Xtc u23 23) u78 78) u87 87),Xbr,Xbr⟩,(R u113 Xdk 113),(R Xdl u118 118),(R (R (R u122 Xdm 122) u124 124) u126 126)⟩,⟨⟨(R (R Xaz u72 72) u87 87),(R (R (R (R Xtd u23 23) u84 84) u87 87) u127 127),(R (R Xaz u72 72) u87 87),(R (R Xaz u72 72) u87 87)⟩,(R u54 Xdn 54),(R (R (R (R u43 (R Xdo u41 41) 43) u44 44) u47 47) u59 59),Xte⟩,⟨⟨XaA,(R (R Xtf u23 23) u87 87),XaA,XaA⟩,(R u60 (R u28 Xdp 28) 60),Xdq,(R (R (R (R Xtg u23 23) u72 72) u84 84) u87 87)⟩⟩,⟨⟨⟨Xbs,(R (R Xth u23 23) u87 87),Xbs,Xbs⟩,⟨(R XaB u16 16),(R (R Xti u30 30) u94 94),(R XaB u16 16),(R XaB u16 16)⟩,(R u52 Xdr 52),Xds⟩,⟨⟨(R (R Xbt u72 72) u84 84),(R (R Xtj u78 78) u127 127),(R (R Xbt u72 72) u84 84),(R (R Xbt u72 72) u84 84)⟩,(R (R Xdt u84 84) u87 87),(R u40 Xdu 40),Xdv⟩,⟨⟨XaC,(R (R (R Xtk u23 23) u86 86) u87 87),XaC,XaC⟩,(R u28 Xdw 28),Xdx,Xtl⟩,⟨⟨XaD,(R (R (R Xtm u23 23) u87 87) u127 127),XaD,XaD⟩,(R (R Xdy u94 94) u95 95),(R (R u109 (R Xdz u105 105) 109) u111 111),(R (R (R Xtn u23 23) u72 72) u87 87)⟩⟩,⟨⟨⟨Xbu,(R Xto u127 127),Xbu,Xbu⟩,⟨(R (R XaE u16 16) u47 47),(R (R (R (R Xtp u16 16) u30 30) u80 80) u94 94),(R (R XaE u16 16) u47 47),(R (R XaE u16 16) u47 47)⟩,(R XdA u104 104),XdB⟩,⟨⟨Xbv,(R (R Xtq u23 23) u87 87),Xbv,Xbv⟩,(R u52 (R u28 XdC 28) 52),(R u40 XdD 40),XdE⟩,⟨⟨XaF,(R (R (R (R Xtr u23 23) u86 86) u87 87) u127 127),XaF,XaF⟩,(R (R XdF u92 92) u95 95),XdG,(R (R Xts u23 23) u87 87)⟩,⟨⟨(R XaG u80 80),(R (R (R Xtt u23 23) u87 87) u112 112),(R XaG u80 80),(R XaG u80 80)⟩,(R u31 XdH 31),XdI,(R (R Xtu u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨Xbw,(R (R Xtv u23 23) u87 87),Xbw,Xbw⟩,⟨XaH,(R (R Xtw u126 126) u127 127),XaH,XaH⟩,(R u113 XdJ 113),XdK⟩,⟨⟨Xbx,(R (R Xtx u78 78) u84 84),Xbx,Xbx⟩,(R u113 XdL 113),(R (R XdM u104 104) u118 118),(R (R (R u122 XdN 122) u124 124) u126 126)⟩,⟨⟨(R (R (R Xby u72 72) u78 78) u86 86),(R (R (R Xty u23 23) u84 84) u87 87),(R (R (R Xby u72 72) u78 78) u86 86),(R (R (R Xby u72 72) u78 78) u86 86)⟩,(R XdO u86 86),(R u122 XdP 122),Xtz⟩,⟨⟨XaI,(R (R XtA u86 86) u112 112),XaI,XaI⟩,(R u60 (R u28 XdQ 28) 60),XdR,(R (R (R XtB u72 72) u78 78) u84 84)⟩⟩,⟨⟨⟨Xbz,(R (R (R XtC u23 23) u86 86) u87 87),Xbz,Xbz⟩,⟨XaJ,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),XaJ,XaJ⟩,(R (zl 34 0 [35,32,38,50,2] (by decide)) u51 51),XdS⟩,⟨⟨XbA,(R (R (R (R XtD u23 23) u78 78) u87 87) u126 126),XbA,XbA⟩,(R (R XdT u84 84) u86 86),(R (R XdU u104 104) u118 118),XdV⟩,⟨⟨(R (R XaK u72 72) u87 87),(R (R XtE u84 84) u112 112),(R (R XaK u72 72) u87 87),(R (R XaK u72 72) u87 87)⟩,XdW,XdX,XtF⟩,⟨⟨XaL,(R (R (R XtG u23 23) u87 87) u126 126),XaL,XaL⟩,(R u60 (R u28 XdY 28) 60),XdZ,(R (R XtH u72 72) u84 84)⟩⟩,⟨⟨⟨XbB,(R (R XtI u23 23) u87 87),XbB,XbB⟩,⟨(R (R XaM u16 16) u30 30),(R (R (R (R XtJ u16 16) u30 30) u80 80) u94 94),(R (R XaM u16 16) u30 30),(R (R XaM u16 16) u30 30)⟩,(R u52 (R u40 Xea 40) 52),(R u122 Xeb 122)⟩,⟨⟨XbC,(R (R (R XtK u23 23) u84 84) u87 87),XbC,XbC⟩,(R (R Xec u84 84) u87 87),(R u40 Xed 40),Xee⟩,⟨⟨XaN,(R (R (R XtL u23 23) u86 86) u87 87),XaN,XaN⟩,(R u122 Xef 122),Xeg,XtM⟩,⟨⟨XaO,(R (R XtN u23 23) u87 87),XaO,XaO⟩,(R (R Xeh u94 94) u95 95),Xei,(R (R (R XtO u23 23) u72 72) u87 87)⟩⟩,⟨⟨⟨XbD,(R (zp true [11,37,62] [] 0 0 (by decide)) u127 127),XbD,XbD⟩,⟨(R (R (R XaP u80 80) u95 95) u111 111),(R (R (R (R XtP u16 16) u30 30) u80 80) u94 94),(R (R (R XaP u80 80) u95 95) u111 111),(R (R (R XaP u80 80) u95 95) u111 111)⟩,(R (R Xej u104 104) u116 116),(R (R u52 (R (R Xek u50 50) u51 51) 52) u56 56)⟩,⟨⟨XbE,(R (R (R XtQ u23 23) u87 87) u126 126),XbE,XbE⟩,(R u52 (R u28 Xel 28) 52),(R u40 Xem 40),Xen⟩,⟨⟨XaQ,(R XtR u86 86),XaQ,XaQ⟩,(R (R Xeo u92 92) u95 95),Xep,(R (R (R XtS u23 23) u87 87) u112 112)⟩,⟨⟨(R (R XaR u80 80) u92 92),(R (R (R XtT u23 23) u87 87) u126 126),(R (R XaR u80 80) u92 92),(R (R XaR u80 80) u92 92)⟩,(R u31 Xeq 31),Xer,(R (R XtU u72 72) u126 126)⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p8788 ok8788)
  · have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
    have u24 := (R u88 (zs 23 (by decide)) 88)
    have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
    have good : Claims4 f s41193 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 31 2 (by decide)),(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.1⟩,⟨Xew,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Xew,Xew⟩,⟨Xex,(R (R (zp true [14,22,26] [] 0 0 (by decide)) u23 23) u87 87),Xex,Xex⟩,⟨(R (R Xda u16 16) u64 64),(zp true [35,47,61] [] 0 0 (by decide)),(R (R Xda u16 16) u64 64),(R (R Xda u16 16) u64 64)⟩⟩,⟨⟨Xbh,(zb 57 0 (by decide)),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u94 94),Xbh⟩,⟨Xey,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Xey,Xey⟩,⟨Xez,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Xez,Xez⟩,⟨XeA,(R (zp false [18,54] [46] 0 1 (by decide)) u119 119),XeA,XeA⟩⟩,⟨⟨XtW,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),(R (R (R (zp false [29,53,57] [] 0 0 (by decide)) u30 30) u94 94) u118 118),XtW⟩,⟨XeB,(zp true [11,26,41] [] 0 0 (by decide)),XeB,XeB⟩,⟨Xdu,(R (R (zp true [22,28,41] [] 0 0 (by decide)) u23 23) u87 87),Xdu,Xdu⟩,⟨XeC,(zp false [3,24,27] [] 0 0 (by decide)),XeC,XeC⟩⟩,⟨⟨Xax,(R (R (zp true [22,61] [16] 1 0 (by decide)) u23 23) u87 87),Xax,Xax⟩,⟨XeD,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XeD,XeD⟩,⟨XeE,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),XeE,XeE⟩,⟨XeF,(R (R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),XeF,XeF⟩⟩⟩,⟨⟨⟨XaW,(zb 37 3 (by decide)),(R (R (R (R XrS u16 16) u30 30) u94 94) u104 104),XaW⟩,⟨(R XeG u16 16),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R XeG u16 16),(R XeG u16 16)⟩,⟨(R (R XeH u87 87) u96 96),(zp true [14,26,28] [] 0 0 (by decide)),(R (R XeH u87 87) u96 96),(R (R XeH u87 87) u96 96)⟩,⟨XcI,(zp false [3,30] [40] 0 0 (by decide)),XcI,XcI⟩⟩,⟨⟨XtX,XtM,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u30 30) u94 94),XtX⟩,⟨XeI,(R Xsv u78 78),XeI,XeI⟩,⟨(R (R Xej u104 104) u116 116),(zp true [19,41,61] [] 0 0 (by decide)),(R (R Xej u104 104) u116 116),(R (R Xej u104 104) u116 116)⟩,⟨XeJ,(R (R (R (zp false [29,51] [40] 1 0 (by decide)) u30 30) u94 94) u116 116),XeJ,XeJ⟩⟩,⟨⟨(R XeK u87 87),(R (R (zp true [19,22] [16] 1 0 (by decide)) u23 23) u87 87),(R XeK u87 87),(R XeK u87 87)⟩,⟨XeL,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),XeL,XeL⟩,⟨(R u109 XeM 109),(R (R (zp true [22,37,41] [] 0 0 (by decide)) u23 23) u87 87),(R u109 XeM 109),(R u109 XeM 109)⟩,⟨XeN,(R (R (zp false [3,29,57] [] 0 0 (by decide)) u30 30) u94 94),XeN,XeN⟩⟩,⟨⟨XeO,(zp true [26,41] [32] 0 1 (by decide)),XeO,XeO⟩,⟨Xcw,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Xcw,Xcw⟩,⟨XeP,(zp true [26,47,62] [] 0 0 (by decide)),XeP,XeP⟩,⟨Xen,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),Xen,Xen⟩⟩⟩,⟨⟨⟨Xbz,(zb 44 1 (by decide)),(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u118 118),Xbz⟩,⟨XeQ,(zp true [7,19,47] [] 0 0 (by decide)),XeQ,XeQ⟩,⟨XeR,(zp true [14,35,62] [] 0 0 (by decide)),XeR,XeR⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Xbc,(zp true [7,25] [32] 0 1 (by decide)),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u94 94),Xbc⟩,⟨(R u88 XeT 88),(zp true [11,14,62] [] 0 0 (by decide)),(R u88 XeT 88),(R u88 XeT 88)⟩,⟨XeU,XtR,XeU,XeU⟩,⟨XeV,(R (zp false [3,5,51] [] 0 0 (by decide)) u116 116),XeV,XeV⟩⟩,⟨⟨(R u88 XeW 88),(zp true [19,47] [32] 0 0 (by decide)),(R u88 XeW 88),(R u88 XeW 88)⟩,⟨(R XeX u30 30),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),(R XeX u30 30),(R XeX u30 30)⟩,⟨XeY,(zp true [25,26,37] [] 0 0 (by decide)),XeY,XeY⟩,⟨(R u128 XeZ 128),(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),(R u128 XeZ 128),(R u128 XeZ 128)⟩⟩,⟨⟨(R Xak u16 16),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R Xak u16 16),(R Xak u16 16)⟩,⟨(R u60 Xdp 60),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u78 78) u96 96),(R u60 Xdp 60),(R u60 Xdp 60)⟩,⟨Xcg,(zp true [28,41,47] [] 0 0 (by decide)),Xcg,Xcg⟩,⟨Xfa,(R (R (zp false [6,39,54] [] 0 0 (by decide)) u104 104) u119 119),Xfa,Xfa⟩⟩⟩,⟨⟨⟨Xbu,(zb 51 2 (by decide)),(R (R (zp false [17,29,30] [] 0 0 (by decide)) u30 30) u94 94),Xbu⟩,⟨Xfb,(zp true [7,25,35] [] 0 0 (by decide)),Xfb,Xfb⟩,⟨Xfc,(R (R Xtd u23 23) u87 87),Xfc,Xfc⟩,⟨(R u60 Xfd 60),(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u104 104),(R u60 Xfd 60),(R u60 Xfd 60)⟩⟩,⟨⟨XtY,(zp true [11,37] [32] 0 1 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u118 118),XtY⟩,⟨XcD,(R (R (zp true [11,22,38] [] 0 0 (by decide)) u23 23) u87 87),XcD,XcD⟩,⟨(R (R XdM u104 104) u118 118),(R (R (zp true [22,25,41] [] 0 0 (by decide)) u23 23) u87 87),(R (R XdM u104 104) u118 118),(R (R XdM u104 104) u118 118)⟩,⟨Xfe,(zp false [3,17,18] [] 0 0 (by decide)),Xfe,Xfe⟩⟩,⟨⟨Xff,(R (R (R (zp true [22,31] [16] 0 0 (by decide)) u23 23) u87 87) u96 96),Xff,Xff⟩,⟨(R Xfg u94 94),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R Xfg u94 94),(R Xfg u94 94)⟩,⟨Xfh,(R (zp true [25,31,62] [] 0 0 (by decide)) u96 96),Xfh,Xfh⟩,⟨Xfi,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u30 30) u94 94),Xfi,Xfi⟩⟩,⟨⟨Xfj,(zp true [37,38] [32] 0 1 (by decide)),Xfj,Xfj⟩,⟨(R Xfk u30 30),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R Xfk u30 30),(R Xfk u30 30)⟩,⟨Xfl,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Xfl,Xfl⟩,⟨Xfm,(R (R (R (zp false [9,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),Xfm,Xfm⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 XtZ 1),Xes,(R (R (R Xsy u16 16) u30 30) u94 94),(R u1 XtZ 1)⟩,⟨XaJ,(zp true [7,11,26] [] 0 0 (by decide)),XaJ,XaJ⟩,⟨Xfn,(R (R (zp true [14,22,37] [] 0 0 (by decide)) u23 23) u87 87),Xfn,Xfn⟩,⟨(R u128 Xfo 128),(zp true [37,47,62] [] 0 0 (by decide)),(R u128 Xfo 128),(R u128 Xfo 128)⟩⟩,⟨⟨Xua,Xet,(R (R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),Xua⟩,⟨Xfp,(R (zp true [7,31,61] [] 0 0 (by decide)) u96 96),Xfp,Xfp⟩,⟨Xfq,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Xfq,Xfq⟩,⟨(R Xfr u56 56),(R (R (zp false [24,29] [40] 1 0 (by decide)) u30 30) u94 94),(R Xfr u56 56),(R Xfr u56 56)⟩⟩,⟨⟨(R Xub u23 23),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (zp false [33,54,57] [] 0 0 (by decide)) u119 119),(R Xub u23 23)⟩,⟨Xfs,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Xfs,Xfs⟩,⟨XcT,(R (R (R (zp true [22,31,35] [] 0 0 (by decide)) u23 23) u87 87) u96 96),XcT,XcT⟩,⟨Xft,(zp false [3,27,30] [] 0 0 (by decide)),Xft,Xft⟩⟩,⟨⟨(R Xfu u78 78),(R (R (zp true [22,62] [32] 0 1 (by decide)) u23 23) u87 87),(R Xfu u78 78),(R Xfu u78 78)⟩,⟨Xfv,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Xfv,Xfv⟩,⟨Xfw,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Xfw,Xfw⟩,⟨Xfx,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u30 30) u94 94),Xfx,Xfx⟩⟩⟩,⟨⟨⟨Xuc,(zb 39 1 (by decide)),(R (R (R XrW u16 16) u30 30) u94 94),Xuc⟩,⟨Xfy,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Xfy,Xfy⟩,⟨(R (R (R Xfz u16 16) u24 24) u30 30),(zp true [14,26,62] [] 0 0 (by decide)),(R (R (R Xfz u16 16) u24 24) u30 30),(R (R (R Xfz u16 16) u24 24) u30 30)⟩,⟨XfA,(zp false [5,18] [46] 0 1 (by decide)),XfA,XfA⟩⟩,⟨⟨Xba,(zb 62 0 (by decide)),(R (R (R (zp false [20,29,54] [] 0 0 (by decide)) u30 30) u94 94) u119 119),Xba⟩,⟨XdC,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),XdC,XdC⟩,⟨XfB,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u23 23) u87 87),XfB,XfB⟩,⟨(R u60 XfC 60),(R (R (zp false [29,57] [40] 1 0 (by decide)) u30 30) u94 94),(R u60 XfC 60),(R u60 XfC 60)⟩⟩,⟨⟨XfD,(zp true [19,25] [32] 0 0 (by decide)),XfD,XfD⟩,⟨XcM,Xto,XcM,XcM⟩,⟨Xcv,(R (R (zp true [22,38,41] [] 0 0 (by decide)) u23 23) u87 87),Xcv,Xcv⟩,⟨(R (R XcU u30 30) u64 64),(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),(R (R XcU u30 30) u64 64),(R (R XcU u30 30) u64 64)⟩⟩,⟨⟨XfE,(zp true [26,61] [32] 0 1 (by decide)),XfE,XfE⟩,⟨XfF,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),XfF,XfF⟩,⟨XfG,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),XfG,XfG⟩,⟨XfH,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u118 118),XfH,XfH⟩⟩⟩,⟨⟨⟨XbB,Xte,(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),XbB⟩,⟨(R (R XfI u78 78) u96 96),(R (R Xsn u23 23) u87 87),(R (R XfI u78 78) u96 96),(R (R XfI u78 78) u96 96)⟩,⟨XfJ,(zp true [14,47,62] [] 0 0 (by decide)),XfJ,XfJ⟩,⟨(R (R XfK u116 116) u118 118),(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),(R (R XfK u116 116) u118 118),(R (R XfK u116 116) u118 118)⟩⟩,⟨⟨Xbv,(R (zp true [7,31] [32] 0 0 (by decide)) u96 96),(R (R (R (zp false [27,29,54] [] 0 0 (by decide)) u30 30) u94 94) u119 119),Xbv⟩,⟨(R XfL u23 23),(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),(R XfL u23 23),(R XfL u23 23)⟩,⟨XfM,(zp true [21,37,41] [] 0 0 (by decide)),XfM,XfM⟩,⟨XfN,(zp false [3,6,18] [] 0 0 (by decide)),XfN,XfN⟩⟩,⟨⟨(R u88 XfO 88),(R (R (zp true [21,22] [32] 0 1 (by decide)) u23 23) u87 87),(R u88 XfO 88),(R u88 XfO 88)⟩,⟨XfP,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),XfP,XfP⟩,⟨XfQ,(zp true [25,26,62] [] 0 0 (by decide)),XfQ,XfQ⟩,⟨(R u128 XfR 128),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u128 XfR 128),(R u128 XfR 128)⟩⟩,⟨⟨(R XfS u16 16),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R XfS u16 16),(R XfS u16 16)⟩,⟨(R u60 XdY 60),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R u60 XdY 60),(R u60 XdY 60)⟩,⟨Xei,(zp true [28,47,62] [] 0 0 (by decide)),Xei,Xei⟩,⟨XfT,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u118 118),XfT,XfT⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 53 1 (by decide)),(R (R (R (zp false [17,29,53] [] 0 0 (by decide)) u30 30) u94 94) u118 118),bk65.2.1.1.2.1.1⟩,⟨XfU,(zp true [7,25,62] [] 0 0 (by decide)),XfU,XfU⟩,⟨XfV,(zp true [19,25,41] [] 0 0 (by decide)),XfV,XfV⟩,⟨bk49.2.2.1.1.1,(zp false [17,18] [46] 0 1 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨Xue,(zp true [11,62] [32] 0 1 (by decide)),(R (R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u94 94) u119 119),Xue⟩,⟨XfX,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u23 23) u87 87),XfX,XfX⟩,⟨(R Xdl u118 118),(R (R (zp true [22,26,28] [] 0 0 (by decide)) u23 23) u87 87),(R Xdl u118 118),(R Xdl u118 118)⟩,⟨XfY,(R (zp false [3,17,51] [] 0 0 (by decide)) u116 116),XfY,XfY⟩⟩,⟨⟨XaF,(R (R (zp true [22,35] [32] 0 1 (by decide)) u23 23) u87 87),XaF,XaF⟩,⟨XfZ,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),XfZ,XfZ⟩,⟨Xga,(zp true [25,35,61] [] 0 0 (by decide)),Xga,Xga⟩,⟨Xgb,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u30 30) u94 94),Xgb,Xgb⟩⟩,⟨⟨XaG,(zp true [37,62] [32] 0 1 (by decide)),XaG,XaG⟩,⟨Xgc,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Xgc,Xgc⟩,⟨(R Xgd u78 78),(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),(R Xgd u78 78),(R Xgd u78 78)⟩,⟨Xge,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),Xge,Xge⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 33 4 (by decide)),(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.1⟩,⟨(R XaB u16 16),(zp true [7,11,61] [] 0 0 (by decide)),(R XaB u16 16),(R XaB u16 16)⟩,⟨XdH,(R (R Xsa u23 23) u87 87),XdH,XdH⟩,⟨(R u49 Xgf 49),(zp true [41,47,62] [] 0 0 (by decide)),(R u49 Xgf 49),(R u49 Xgf 49)⟩⟩,⟨⟨Xug,XsL,(R (zp false [18,30,51] [] 0 0 (by decide)) u116 116),Xug⟩,⟨(R Xdt u87 87),(zp true [7,35,62] [] 0 0 (by decide)),(R Xdt u87 87),(R Xdt u87 87)⟩,⟨Xgg,(zp true [19,35,47] [] 0 0 (by decide)),Xgg,Xgg⟩,⟨(R (R Xgh u23 23) u56 56),(zp false [27,30] [46] 0 1 (by decide)),(R (R Xgh u23 23) u56 56),(R (R Xgh u23 23) u56 56)⟩⟩,⟨⟨Xuh,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R (R (zp false [39,54,57] [] 0 0 (by decide)) u104 104) u119 119),Xuh⟩,⟨Xcd,(zp true [11,28,61] [] 0 0 (by decide)),Xcd,Xcd⟩,⟨XbL,(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u23 23) u87 87) u96 96),XbL,XbL⟩,⟨Xgi,(R (zp false [3,27,54] [] 0 0 (by decide)) u119 119),Xgi,Xgi⟩⟩,⟨⟨Xgj,(zp true [25,41] [16] 0 0 (by decide)),Xgj,Xgj⟩,⟨Xgk,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Xgk,Xgk⟩,⟨Xgl,(zp true [26,35,47] [] 0 0 (by decide)),Xgl,Xgl⟩,⟨Xgm,(R (zp false [5,39,57] [] 0 0 (by decide)) u104 104),Xgm,Xgm⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 41 2 (by decide)),(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u119 119),bk1.1.2.1.2.1.1⟩,⟨Xgn,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Xgn,Xgn⟩,⟨(R (R (R Xgo u16 16) u24 24) u64 64),(zp true [14,28,61] [] 0 0 (by decide)),(R (R (R Xgo u16 16) u24 24) u64 64),(R (R (R Xgo u16 16) u24 24) u64 64)⟩,⟨Xgp,(zp false [5,30] [40] 1 0 (by decide)),Xgp,Xgp⟩⟩,⟨⟨Xuj,(zb 62 3 (by decide)),(R (zp false [20,54,57] [] 0 0 (by decide)) u119 119),Xuj⟩,⟨(R u88 Xgq 88),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u88 Xgq 88),(R u88 Xgq 88)⟩,⟨Xgr,(R (R (zp true [21,22,35] [] 0 0 (by decide)) u23 23) u87 87),Xgr,Xgr⟩,⟨(R u60 Xgs 60),(R (zp false [33,39] [40] 1 0 (by decide)) u104 104),(R u60 Xgs 60),(R u60 Xgs 60)⟩⟩,⟨⟨(R Xgt u16 16),(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),(R Xgt u16 16),(R Xgt u16 16)⟩,⟨Xgu,(zp true [11,47,61] [] 0 0 (by decide)),Xgu,Xgu⟩,⟨Xgv,(R (R Xtt u23 23) u87 87),Xgv,Xgv⟩,⟨(R u128 Xgw 128),(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),(R u128 Xgw 128),(R u128 Xgw 128)⟩⟩,⟨⟨XaD,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),XaD,XaD⟩,⟨Xgx,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Xgx,Xgx⟩,⟨Xdq,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),Xdq,Xdq⟩,⟨Xgy,(R (R (zp false [6,20,29] [] 0 0 (by decide)) u30 30) u94 94),Xgy,Xgy⟩⟩⟩,⟨⟨⟨Xbl,(zc 10 (by decide)),(R (R (zp false [17,20,29] [] 0 0 (by decide)) u30 30) u94 94),Xbl⟩,⟨(R u49 Xgz 49),(R (R XtO u23 23) u87 87),(R u49 Xgz 49),(R u49 Xgz 49)⟩,⟨Xcy,(R (R Xty u23 23) u87 87),Xcy,Xcy⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Xuk,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [27,33,51] [] 0 0 (by decide)) u116 116),Xuk⟩,⟨(R XbK u87 87),(zp true [11,21,47] [] 0 0 (by decide)),(R XbK u87 87),(R XbK u87 87)⟩,⟨XgB,(zp true [21,41,47] [] 0 0 (by decide)),XgB,XgB⟩,⟨(R XcC u124 124),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R XcC u124 124),(R XcC u124 124)⟩⟩,⟨⟨XgC,(zp true [21,62] [32] 0 1 (by decide)),XgC,XgC⟩,⟨XgD,(R Xtx u78 78),XgD,XgD⟩,⟨XgE,(zp true [25,28,61] [] 0 0 (by decide)),XgE,XgE⟩,⟨XgF,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u118 118),XgF,XgF⟩⟩,⟨⟨XgG,(R (zp true [31,61] [16] 1 0 (by decide)) u96 96),XgG,XgG⟩,⟨XgH,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),XgH,XgH⟩,⟨XgI,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),XgI,XgI⟩,⟨XgJ,(R (R (zp false [9,20,29] [] 0 0 (by decide)) u30 30) u94 94),XgJ,XgJ⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 54 0 (by decide)),(R (R (zp false [17,39,51] [] 0 0 (by decide)) u104 104) u116 116),bk65.2.1.1.1.2.2⟩,⟨XgK,(zp true [7,26,47] [] 0 0 (by decide)),XgK,XgK⟩,⟨XgL,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),XgL,XgL⟩,⟨XbJ,(R (R (zp false [17,29] [46] 0 1 (by decide)) u30 30) u94 94),XbJ,XbJ⟩⟩,⟨⟨(R Xbf u78 78),(R (R (R (zp true [13,22] [32] 0 1 (by decide)) u23 23) u78 78) u87 87),(R (R (R (zp false [29,33,53] [] 0 0 (by decide)) u30 30) u94 94) u118 118),(R Xbf u78 78)⟩,⟨(R u120 (R u88 XgM 88) 120),(zp true [11,25,35] [] 0 0 (by decide)),(R u120 (R u88 XgM 88) 120),(R u120 (R u88 XgM 88) 120)⟩,⟨XgN,(R (R (zp true [22,26,38] [] 0 0 (by decide)) u23 23) u87 87),XgN,XgN⟩,⟨(R (R u60 XgO 60) u64 64),(zp false [3,18,27] [] 0 0 (by decide)),(R (R u60 XgO 60) u64 64),(R (R u60 XgO 60) u64 64)⟩⟩,⟨⟨XgP,(R (R (zp true [22,41] [16] 1 0 (by decide)) u23 23) u87 87),XgP,XgP⟩,⟨XgQ,(R (R (R (zp true [13,22,25] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XgQ,XgQ⟩,⟨(R u107 XcW 107),(zp true [25,41,62] [] 0 0 (by decide)),(R u107 XcW 107),(R u107 XcW 107)⟩,⟨XgR,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u94 94),XgR,XgR⟩⟩,⟨⟨Xal,(zp true [41,61] [16] 0 0 (by decide)),Xal,Xal⟩,⟨Xcf,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Xcf,Xcf⟩,⟨(R u45 XgS 45),(R (zp true [31,47,61] [] 0 0 (by decide)) u96 96),(R u45 XgS 45),(R u45 XgS 45)⟩,⟨XgT,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u116 116),XgT,XgT⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 35 3 (by decide)),(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u119 119),bk65.1.1.1.2.2.2⟩,⟨(R (R Xat u16 16) u30 30),(R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R (R Xat u16 16) u30 30),(R (R Xat u16 16) u30 30)⟩,⟨XgU,(zp true [14,25,41] [] 0 0 (by decide)),XgU,XgU⟩,⟨Xdj,(zp false [3,17] [46] 0 1 (by decide)),Xdj,Xdj⟩⟩,⟨⟨Xun,(zc 0 (by decide)),(R (R (zp false [18,51,54] [] 0 0 (by decide)) u116 116) u119 119),Xun⟩,⟨XgV,(zp true [7,47,61] [] 0 0 (by decide)),XgV,XgV⟩,⟨XgW,(zp true [19,37,47] [] 0 0 (by decide)),XgW,XgW⟩,⟨XgX,(R (R (zp false [29,33] [40] 1 0 (by decide)) u30 30) u94 94),XgX,XgX⟩⟩,⟨⟨(R Xaz u87 87),(zp true [14,62] [16] 0 0 (by decide)),(R Xaz u87 87),(R Xaz u87 87)⟩,⟨XgY,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),XgY,XgY⟩,⟨(R u45 XgZ 45),(R (R (zp true [22,35,41] [] 0 0 (by decide)) u23 23) u87 87),(R u45 XgZ 45),(R u45 XgZ 45)⟩,⟨Xha,(R (R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),Xha,Xha⟩⟩,⟨⟨Xhb,(zp true [25,62] [32] 0 1 (by decide)),Xhb,Xhb⟩,⟨XdF,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),XdF,XdF⟩,⟨Xcx,(zp true [26,41,47] [] 0 0 (by decide)),Xcx,Xcx⟩,⟨Xhc,(R (zp false [5,53,57] [] 0 0 (by decide)) u118 118),Xhc,Xhc⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,Xtz,(R (R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u104 104) u118 118),bk1.1.2.2.1.2.2⟩,⟨Xam,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Xam,Xam⟩,⟨(R u49 Xcq 49),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R u49 Xcq 49),(R u49 Xcq 49)⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,51] [46] 0 1 (by decide)) u116 116),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R (R (R (zp false [24,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),bk65.2.2.1.2.1.2⟩,⟨(R u88 Xhe 88),(R (R Xtv u23 23) u87 87),(R u88 Xhe 88),(R u88 Xhe 88)⟩,⟨Xdc,(R (R XsR u23 23) u87 87),Xdc,Xdc⟩,⟨(R u60 Xhf 60),(R (R (zp false [51,54] [46] 0 1 (by decide)) u116 116) u119 119),(R u60 Xhf 60),(R u60 Xhf 60)⟩⟩,⟨⟨Xhg,(zp true [19,37] [32] 0 0 (by decide)),Xhg,Xhg⟩,⟨Xhh,(R (R (R XsX u23 23) u78 78) u87 87),Xhh,Xhh⟩,⟨Xhi,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u23 23) u87 87),Xhi,Xhi⟩,⟨(R Xhj u64 64),(R (zp false [3,53,57] [] 0 0 (by decide)) u118 118),(R Xhj u64 64),(R Xhj u64 64)⟩⟩,⟨⟨Xhk,(zp true [28,61] [32] 0 1 (by decide)),Xhk,Xhk⟩,⟨Xhl,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),Xhl,Xhl⟩,⟨Xhm,(zp true [28,35,62] [] 0 0 (by decide)),Xhm,Xhm⟩,⟨Xhn,(R (R (R (zp false [6,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),Xhn,Xhn⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 48 4 (by decide)),(zp false [17,27,30] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u113 XbR 113),(R (R Xsu u23 23) u87 87),(R u113 XbR 113),(R u113 XbR 113)⟩,⟨Xho,(R (R (zp true [19,22,37] [] 0 0 (by decide)) u23 23) u87 87),Xho,Xho⟩,⟨(R u60 Xhp 60),(R (R (R XrP u16 16) u30 30) u94 94),(R u60 Xhp 60),(R u60 Xhp 60)⟩⟩,⟨⟨Xur,(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u104 104),Xur⟩,⟨(R Xhq u87 87),(R (R XtI u23 23) u87 87),(R Xhq u87 87),(R Xhq u87 87)⟩,⟨Xhr,(R (R Xtf u23 23) u87 87),Xhr,Xhr⟩,⟨Xhs,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Xhs,Xhs⟩⟩,⟨⟨Xht,(R (R (zp true [22,28] [16] 0 0 (by decide)) u23 23) u87 87),Xht,Xht⟩,⟨(R Xhu u94 94),(R Xsd u78 78),(R Xhu u94 94),(R Xhu u94 94)⟩,⟨XdX,(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),XdX,XdX⟩,⟨Xhv,(R (zp false [5,17,39] [] 0 0 (by decide)) u104 104),Xhv,Xhv⟩⟩,⟨⟨Xhw,(zp true [35,37] [32] 0 1 (by decide)),Xhw,Xhw⟩,⟨(R (R Xhx u96 96) u124 124),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R (R Xhx u96 96) u124 124),(R (R Xhx u96 96) u124 124)⟩,⟨Xhy,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Xhy,Xhy⟩,⟨Xhz,(zp false [9,27,30] [] 0 0 (by decide)),Xhz,Xhz⟩⟩⟩,⟨⟨⟨Xus,(zb 54 5 (by decide)),(R (zp false [17,53,57] [] 0 0 (by decide)) u118 118),Xus⟩,⟨Xca,(zp true [7,28,47] [] 0 0 (by decide)),Xca,Xca⟩,⟨XhA,(zp true [19,26,62] [] 0 0 (by decide)),XhA,XhA⟩,⟨Xct,(R (zp false [17,54] [46] 0 1 (by decide)) u119 119),Xct,Xct⟩⟩,⟨⟨(R Xut u78 78),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R (R (R (zp false [29,39,57] [] 0 0 (by decide)) u30 30) u94 94) u104 104),(R Xut u78 78)⟩,⟨XhB,(zp true [11,25,61] [] 0 0 (by decide)),XhB,XhB⟩,⟨(R XhC u104 104),(R (R Xtm u23 23) u87 87),(R XhC u104 104),(R XhC u104 104)⟩,⟨(R (R u60 XhD 60) u64 64),(R (zp false [3,18,54] [] 0 0 (by decide)) u119 119),(R (R u60 XhD 60) u64 64),(R (R u60 XhD 60) u64 64)⟩⟩,⟨⟨Xac,(R (R (zp true [22,47] [16] 1 0 (by decide)) u23 23) u87 87),Xac,Xac⟩,⟨XhE,(R (R (R (zp true [13,22,35] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XhE,XhE⟩,⟨(R u60 XhF 60),(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),(R u60 XhF 60),(R u60 XhF 60)⟩,⟨XhG,(R (zp false [5,27,53] [] 0 0 (by decide)) u118 118),XhG,XhG⟩⟩,⟨⟨XhH,(zp true [47,61] [32] 0 0 (by decide)),XhH,XhH⟩,⟨(R Xco u94 94),(R (R Xsq u23 23) u87 87),(R Xco u94 94),(R Xco u94 94)⟩,⟨(R u109 XhI 109),(zp true [35,37,61] [] 0 0 (by decide)),(R u109 XhI 109),(R u109 XhI 109)⟩,⟨XhJ,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),XhJ,XhJ⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 31 3 (by decide)),(R (R (R XrZ u16 16) u30 30) u94 94),bk1.1.1.1.2.1⟩,⟨Xad,Xsc,Xad,Xad⟩,⟨XhK,(R (R Xtq u23 23) u87 87),XhK,XhK⟩,⟨(R (R XhL u16 16) u64 64),(zp true [35,47,62] [] 0 0 (by decide)),(R (R XhL u16 16) u64 64),(R (R XhL u16 16) u64 64)⟩⟩,⟨⟨Xbr,(zb 57 2 (by decide)),(zp false [18,27,30] [] 0 0 (by decide)),Xbr⟩,⟨(R XhM u23 23),(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),(R XhM u23 23),(R XhM u23 23)⟩,⟨Xdr,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),Xdr,Xdr⟩,⟨(R XhN u56 56),(R (R (zp false [20,29] [40] 1 0 (by decide)) u30 30) u94 94),(R XhN u56 56),(R XhN u56 56)⟩⟩,⟨⟨Xbi,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (zp false [30,33,39] [] 0 0 (by decide)) u104 104),Xbi⟩,⟨XhO,(zp true [11,26,47] [] 0 0 (by decide)),XhO,XhO⟩,⟨Xed,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u23 23) u87 87),Xed,Xed⟩,⟨XhP,(R (R (zp false [3,24,29] [] 0 0 (by decide)) u30 30) u94 94),XhP,XhP⟩⟩,⟨⟨XaI,(R (R (zp true [22,61] [32] 0 0 (by decide)) u23 23) u87 87),XaI,XaI⟩,⟨XhQ,(R (R (R XtD u23 23) u78 78) u87 87),XhQ,XhQ⟩,⟨(R u60 XhR 60),(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),(R u60 XhR 60),(R u60 XhR 60)⟩,⟨XhS,(R (R (R (zp false [5,29,51] [] 0 0 (by decide)) u30 30) u94 94) u116 116),XhS,XhS⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 37 4 (by decide)),(R (R (R (R XrT u16 16) u30 30) u94 94) u116 116),bk65.1.1.2.2.2.2⟩,⟨(R XhT u16 16),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R XhT u16 16),(R XhT u16 16)⟩,⟨(R XhU u96 96),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R XhU u96 96),(R XhU u96 96)⟩,⟨XhV,(R (zp false [3,51] [46] 0 1 (by decide)) u116 116),XhV,XhV⟩⟩,⟨⟨Xuw,(zb 61 2 (by decide)),(R (R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),Xuw⟩,⟨XcS,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),XcS,XcS⟩,⟨(R XhW u116 116),(zp true [19,41,62] [] 0 0 (by decide)),(R XhW u116 116),(R XhW u116 116)⟩,⟨XhX,(R (R (R (zp false [29,51] [46] 0 1 (by decide)) u30 30) u94 94) u116 116),XhX,XhX⟩⟩,⟨⟨(R XhY u87 87),(R (R (zp true [19,22] [32] 0 1 (by decide)) u23 23) u87 87),(R XhY u87 87),(R XhY u87 87)⟩,⟨XhZ,(zp true [11,35,41] [] 0 0 (by decide)),XhZ,XhZ⟩,⟨(R u109 Xia 109),(R (R (zp true [22,37,47] [] 0 0 (by decide)) u23 23) u87 87),(R u109 Xia 109),(R u109 Xia 109)⟩,⟨Xib,(zp false [3,30,33] [] 0 0 (by decide)),Xib,Xib⟩⟩,⟨⟨Xic,(zp true [26,47] [16] 0 0 (by decide)),Xic,Xic⟩,⟨Xid,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Xid,Xid⟩,⟨Xie,(zp true [26,61,62] [] 0 0 (by decide)),Xie,Xie⟩,⟨Xif,(R (R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Xif,Xif⟩⟩⟩,⟨⟨⟨XaZ,(zb 44 4 (by decide)),(zp false [17,18,27] [] 0 0 (by decide)),XaZ⟩,⟨Xig,(zp true [7,19,62] [] 0 0 (by decide)),Xig,Xig⟩,⟨Xih,(zp true [14,37,61] [] 0 0 (by decide)),Xih,Xih⟩,⟨Xii,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Xii,Xii⟩⟩,⟨⟨Xbm,(zp true [7,26] [32] 0 1 (by decide)),(R (R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),Xbm⟩,⟨(R Xij u116 116),(R (R XsB u23 23) u87 87),(R Xij u116 116),(R Xij u116 116)⟩,⟨Xik,Xsb,Xik,Xik⟩,⟨Xil,(zp false [3,5,57] [] 0 0 (by decide)),Xil,Xil⟩⟩,⟨⟨(R u88 Xim 88),(zp true [19,47] [32] 0 1 (by decide)),(R u88 Xim 88),(R u88 Xim 88)⟩,⟨Xin,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Xin,Xin⟩,⟨Xio,(zp true [25,26,41] [] 0 0 (by decide)),Xio,Xio⟩,⟨(R u128 Xip 128),(R (zp false [5,6,54] [] 0 0 (by decide)) u119 119),(R u128 Xip 128),(R u128 Xip 128)⟩⟩,⟨⟨(R Xiq u16 16),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R Xiq u16 16),(R Xiq u16 16)⟩,⟨Xir,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Xir,Xir⟩,⟨XcP,(zp true [28,41,61] [] 0 0 (by decide)),XcP,XcP⟩,⟨Xis,(R (zp false [6,39,57] [] 0 0 (by decide)) u104 104),Xis,Xis⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,Xsl,(R (R (zp false [17,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk65.2.1.1.2.2.2⟩,⟨Xit,(zp true [7,25,37] [] 0 0 (by decide)),Xit,Xit⟩,⟨Xiu,(R (zp true [19,25,31] [] 0 0 (by decide)) u96 96),Xiu,Xiu⟩,⟨(R Xek u56 56),(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u118 118),(R Xek u56 56),(R Xek u56 56)⟩⟩,⟨⟨Xuy,(zp true [11,41] [32] 0 1 (by decide)),(R (R (zp false [29,30,33] [] 0 0 (by decide)) u30 30) u94 94),Xuy⟩,⟨Xdn,(R (R (zp true [11,22,41] [] 0 0 (by decide)) u23 23) u87 87),Xdn,Xdn⟩,⟨(R Xiv u104 104),(R (R (zp true [22,25,47] [] 0 0 (by decide)) u23 23) u87 87),(R Xiv u104 104),(R Xiv u104 104)⟩,⟨Xiw,(zp false [3,17,27] [] 0 0 (by decide)),Xiw,Xiw⟩⟩,⟨⟨Xix,(R (R (R (zp true [22,31] [16] 1 0 (by decide)) u23 23) u87 87) u96 96),Xix,Xix⟩,⟨Xiy,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Xiy,Xiy⟩,⟨Xiz,(zp true [25,35,37] [] 0 0 (by decide)),Xiz,Xiz⟩,⟨XaS,(R (zp false [5,18,51] [] 0 0 (by decide)) u116 116),XaS,XaS⟩⟩,⟨⟨XiA,(zp true [37,41] [16] 1 0 (by decide)),XiA,XiA⟩,⟨(R XiB u30 30),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R XiB u30 30),(R XiB u30 30)⟩,⟨Xcr,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Xcr,Xcr⟩,⟨XiC,(R (R (R (zp false [9,29,53] [] 0 0 (by decide)) u30 30) u94 94) u118 118),XiC,XiC⟩⟩⟩⟩,⟨⟨⟨⟨XaT,(zb 33 0 (by decide)),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),XaT⟩,⟨Xaf,(zp true [7,11,28] [] 0 0 (by decide)),Xaf,Xaf⟩,⟨XiD,(R (R (zp true [14,22,41] [] 0 0 (by decide)) u23 23) u87 87),XiD,XiD⟩,⟨(R XiE u104 104),(zp true [38,41,61] [] 0 0 (by decide)),(R XiE u104 104),(R XiE u104 104)⟩⟩,⟨⟨Xuz,(zb 59 0 (by decide)),(R (R (R (zp false [18,29,51] [] 0 0 (by decide)) u30 30) u94 94) u116 116),Xuz⟩,⟨XiF,(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),XiF,XiF⟩,⟨XiG,(R (zp true [19,31,61] [] 0 0 (by decide)) u96 96),XiG,XiG⟩,⟨(R (R XiH u23 23) u56 56),(R (zp false [24,51] [46] 0 1 (by decide)) u116 116),(R (R XiH u23 23) u56 56),(R (R XiH u23 23) u56 56)⟩⟩,⟨⟨XuA,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(R (R (R (zp false [39,51,53] [] 0 0 (by decide)) u104 104) u116 116) u118 118),XuA⟩,⟨XiI,(zp true [11,28,35] [] 0 0 (by decide)),XiI,XiI⟩,⟨XdD,(R (R (R (zp true [22,31,37] [] 0 0 (by decide)) u23 23) u87 87) u96 96),XdD,XdD⟩,⟨Xee,(R (zp false [3,27,39] [] 0 0 (by decide)) u104 104),Xee,Xee⟩⟩,⟨⟨(R XiJ u78 78),(zp true [25,26] [32] 0 1 (by decide)),(R XiJ u78 78),(R XiJ u78 78)⟩,⟨XiK,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),XiK,XiK⟩,⟨XdG,(R (zp true [26,31,61] [] 0 0 (by decide)) u96 96),XdG,XdG⟩,⟨XiL,(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),XiL,XiL⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 39 4 (by decide)),(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u104 104),bk1.1.2.1.2.1.2⟩,⟨XiM,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),XiM,XiM⟩,⟨(R (R (R XiN u24 24) u30 30) u64 64),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R (R (R XiN u24 24) u30 30) u64 64),(R (R (R XiN u24 24) u30 30) u64 64)⟩,⟨Xds,(zp false [5,27] [46] 0 1 (by decide)),Xds,Xds⟩⟩,⟨⟨XuC,Xss,(zp false [20,33,57] [] 0 0 (by decide)),XuC⟩,⟨XiO,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),XiO,XiO⟩,⟨XiP,(R (R Xtk u23 23) u87 87),XiP,XiP⟩,⟨(R u60 XiQ 60),(R (zp false [30,51] [46] 0 1 (by decide)) u116 116),(R u60 XiQ 60),(R u60 XiQ 60)⟩⟩,⟨⟨XiR,(zp true [19,25] [32] 0 1 (by decide)),XiR,XiR⟩,⟨XiS,(zp true [11,41,47] [] 0 0 (by decide)),XiS,XiS⟩,⟨XiT,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u23 23) u87 87),XiT,XiT⟩,⟨(R (R XiU u30 30) u64 64),(R (zp false [3,33,51] [] 0 0 (by decide)) u116 116),(R (R XiU u30 30) u64 64),(R (R XiU u30 30) u64 64)⟩⟩,⟨⟨Xah,(zp true [26,62] [16] 1 0 (by decide)),Xah,Xah⟩,⟨XiV,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),XiV,XiV⟩,⟨XiW,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),XiW,XiW⟩,⟨XbM,(R (R (zp false [6,15,54] [] 0 0 (by decide)) u16 16) u119 119),XbM,XbM⟩⟩⟩,⟨⟨⟨Xbb,XtF,(R (zp false [17,18,51] [] 0 0 (by decide)) u116 116),Xbb⟩,⟨(R XiX u96 96),(R (R XsN u23 23) u87 87),(R XiX u96 96),(R XiX u96 96)⟩,⟨XiY,(zp true [14,61,62] [] 0 0 (by decide)),XiY,XiY⟩,⟨XiZ,(R (zp false [6,54] [46] 0 1 (by decide)) u119 119),XiZ,XiZ⟩⟩,⟨⟨XuD,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u94 94),XuD⟩,⟨Xja,(zp true [11,19,35] [] 0 0 (by decide)),Xja,Xja⟩,⟨Xjb,XtA,Xjb,Xjb⟩,⟨Xjc,(R (R (zp false [3,6,29] [] 0 0 (by decide)) u30 30) u94 94),Xjc,Xjc⟩⟩,⟨⟨(R u88 Xjd 88),(zp true [21,26] [32] 0 1 (by decide)),(R u88 Xjd 88),(R u88 Xjd 88)⟩,⟨Xje,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Xje,Xje⟩,⟨Xjf,(R (zp true [25,28,31] [] 0 0 (by decide)) u96 96),Xjf,Xjf⟩,⟨(R u128 (R u120 Xjg 120) 128),(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),(R u128 (R u120 Xjg 120) 128),(R u128 (R u120 Xjg 120) 128)⟩⟩,⟨⟨Xjh,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Xjh,Xjh⟩,⟨Xji,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Xji,Xji⟩,⟨Xjj,(zp true [28,61,62] [] 0 0 (by decide)),Xjj,Xjj⟩,⟨Xjk,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Xjk,Xjk⟩⟩⟩,⟨⟨⟨XaU,(zb 53 2 (by decide)),(R (R (R (zp false [17,29,54] [] 0 0 (by decide)) u30 30) u94 94) u119 119),XaU⟩,⟨Xjl,(zp true [7,26,28] [] 0 0 (by decide)),Xjl,Xjl⟩,⟨Xjm,XtE,Xjm,Xjm⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,24] [46] 0 1 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨XuE,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R (R (zp false [29,30,57] [] 0 0 (by decide)) u30 30) u94 94),XuE⟩,⟨(R u88 Xjo 88),(zp true [11,25,26] [] 0 0 (by decide)),(R u88 Xjo 88),(R u88 Xjo 88)⟩,⟨(R (R XdU u104 104) u118 118),(R (R (R (zp true [22,26,31] [] 0 0 (by decide)) u23 23) u87 87) u96 96),(R (R XdU u104 104) u118 118),(R (R XdU u104 104) u118 118)⟩,⟨Xjp,(R (zp false [3,17,54] [] 0 0 (by decide)) u119 119),Xjp,Xjp⟩⟩,⟨⟨Xjq,(R (R (zp true [22,37] [32] 0 1 (by decide)) u23 23) u87 87),Xjq,Xjq⟩,⟨Xjr,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Xjr,Xjr⟩,⟨Xdx,(zp true [25,35,62] [] 0 0 (by decide)),Xdx,Xdx⟩,⟨Xjs,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u30 30) u94 94),Xjs,Xjs⟩⟩,⟨⟨XaR,(zp true [41,47] [16] 0 0 (by decide)),XaR,XaR⟩,⟨Xjt,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Xjt,Xjt⟩,⟨(R u45 Xju 45),(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),(R u45 Xju 45),(R u45 Xju 45)⟩,⟨Xjv,(R (R (R Xtp u16 16) u30 30) u94 94),Xjv,Xjv⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 33 5 (by decide)),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u104 104),bk65.1.1.1.1.2.2⟩,⟨(R (R XaM u16 16) u30 30),Xtb,(R (R XaM u16 16) u30 30),(R (R XaM u16 16) u30 30)⟩,⟨Xeq,(zp true [14,25,26] [] 0 0 (by decide)),Xeq,Xeq⟩,⟨XdK,(zp true [41,61,62] [] 0 0 (by decide)),XdK,XdK⟩⟩,⟨⟨XbA,(zb 59 3 (by decide)),(zp false [18,33,57] [] 0 0 (by decide)),XbA⟩,⟨(R Xec u87 87),XtU,(R Xec u87 87),(R Xec u87 87)⟩,⟨Xjw,(zp true [19,35,61] [] 0 0 (by decide)),Xjw,Xjw⟩,⟨Xjx,(R (zp false [27,53] [46] 0 1 (by decide)) u118 118),Xjx,Xjx⟩⟩,⟨⟨XuG,(R (R (zp true [14,22] [16] 1 0 (by decide)) u23 23) u87 87),(R (R (zp false [51,53,57] [] 0 0 (by decide)) u116 116) u118 118),XuG⟩,⟨Xjy,(zp true [11,28,62] [] 0 0 (by decide)),Xjy,Xjy⟩,⟨Xjz,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u23 23) u87 87) u96 96),Xjz,Xjz⟩,⟨XjA,(zp false [3,27,57] [] 0 0 (by decide)),XjA,XjA⟩⟩,⟨⟨Xap,(zp true [25,47] [16] 0 0 (by decide)),Xap,Xap⟩,⟨XjB,(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),XjB,XjB⟩,⟨XbO,(zp true [26,35,62] [] 0 0 (by decide)),XbO,XbO⟩,⟨XjC,(R (R (zp false [5,51,53] [] 0 0 (by decide)) u116 116) u118 118),XjC,XjC⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 41 3 (by decide)),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),bk1.1.2.2.1.2.1⟩,⟨XjD,(zp true [7,14,62] [] 0 0 (by decide)),XjD,XjD⟩,⟨(R (R (R (R XjE u16 16) u24 24) u30 30) u64 64),(zp true [14,28,62] [] 0 0 (by decide)),(R (R (R (R XjE u16 16) u24 24) u30 30) u64 64),(R (R (R (R XjE u16 16) u24 24) u30 30) u64 64)⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,30] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 62 4 (by decide)),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u94 94),bk1.2.2.1.2.1.2⟩,⟨XjG,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),XjG,XjG⟩,⟨XjH,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u23 23) u87 87),XjH,XjH⟩,⟨(R u60 XjI 60),(R (zp false [33,53] [40] 1 0 (by decide)) u118 118),(R u60 XjI 60),(R u60 XjI 60)⟩⟩,⟨⟨(R (R XjJ u16 16) u24 24),(R (zp true [19,31] [32] 0 0 (by decide)) u96 96),(R (R XjJ u16 16) u24 24),(R (R XjJ u16 16) u24 24)⟩,⟨XjK,(zp true [11,47,62] [] 0 0 (by decide)),XjK,XjK⟩,⟨XjL,(R (R XtT u23 23) u87 87),XjL,XjL⟩,⟨(R (R XjM u94 94) u118 118),(R (R (zp false [3,51,53] [] 0 0 (by decide)) u116 116) u118 118),(R (R XjM u94 94) u118 118),(R (R XjM u94 94) u118 118)⟩⟩,⟨⟨XaO,(zp true [28,41] [32] 0 1 (by decide)),XaO,XaO⟩,⟨(R u60 XjN 60),(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),(R u60 XjN 60),(R u60 XjN 60)⟩,⟨XjO,(zp true [28,35,41] [] 0 0 (by decide)),XjO,XjO⟩,⟨XjP,(R (R (zp false [6,24,29] [] 0 0 (by decide)) u30 30) u94 94),XjP,XjP⟩⟩⟩,⟨⟨⟨XuJ,(zb 47 5 (by decide)),(R (R (zp false [17,24,29] [] 0 0 (by decide)) u30 30) u94 94),XuJ⟩,⟨(R u49 XjQ 49),(R (R (zp true [7,22,37] [] 0 0 (by decide)) u23 23) u87 87),(R u49 XjQ 49),(R u49 XjQ 49)⟩,⟨XjR,(R (R Xse u23 23) u87 87),XjR,XjR⟩,⟨XcR,(R (R (R XrM u16 16) u30 30) u94 94),XcR,XcR⟩⟩,⟨⟨XuK,(R (R (zp true [11,22] [16] 1 0 (by decide)) u23 23) u87 87),(R (R (zp false [27,39,51] [] 0 0 (by decide)) u104 104) u116 116),XuK⟩,⟨(R Xcu u87 87),(zp true [11,21,62] [] 0 0 (by decide)),(R Xcu u87 87),(R Xcu u87 87)⟩,⟨XjS,(zp true [21,41,62] [] 0 0 (by decide)),XjS,XjS⟩,⟨(R XjT u124 124),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R XjT u124 124),(R XjT u124 124)⟩⟩,⟨⟨XjU,(R (R (zp true [22,25] [32] 0 1 (by decide)) u23 23) u87 87),XjU,XjU⟩,⟨XjV,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),XjV,XjV⟩,⟨(R u43 Xdo 43),XsW,(R u43 Xdo 43),(R u43 Xdo 43)⟩,⟨XjW,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),XjW,XjW⟩⟩,⟨⟨XjX,(R (zp true [31,61] [32] 0 1 (by decide)) u96 96),XjX,XjX⟩,⟨XjY,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),XjY,XjY⟩,⟨XdI,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),XdI,XdI⟩,⟨XjZ,(R (R (zp false [9,24,29] [] 0 0 (by decide)) u30 30) u94 94),XjZ,XjZ⟩⟩⟩,⟨⟨⟨XuL,(zb 54 1 (by decide)),(R (zp false [17,39,57] [] 0 0 (by decide)) u104 104),XuL⟩,⟨Xka,(zp true [7,26,61] [] 0 0 (by decide)),Xka,Xka⟩,⟨Xkb,(zp true [19,26,35] [] 0 0 (by decide)),Xkb,Xkb⟩,⟨(R (R Xkc u118 118) u119 119),(zp false [17,30] [46] 0 1 (by decide)),(R (R Xkc u118 118) u119 119),(R (R Xkc u118 118) u119 119)⟩⟩,⟨⟨(R XuM u78 78),(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R (R (R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u94 94) u104 104) u116 116),(R XuM u78 78)⟩,⟨(R u120 (R u88 Xkd 88) 120),(zp true [11,25,37] [] 0 0 (by decide)),(R u120 (R u88 Xkd 88) 120),(R u120 (R u88 Xkd 88) 120)⟩,⟨Xke,(R (R (zp true [22,26,41] [] 0 0 (by decide)) u23 23) u87 87),Xke,Xke⟩,⟨(R (R u60 Xkf 60) u64 64),(R (R XsI u30 30) u94 94),(R (R u60 Xkf 60) u64 64),(R (R u60 Xkf 60) u64 64)⟩⟩,⟨⟨Xkg,(R (R (zp true [22,41] [32] 0 0 (by decide)) u23 23) u87 87),Xkg,Xkg⟩,⟨Xkh,(R (R (R (zp true [13,22,26] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xkh,Xkh⟩,⟨Xki,(zp true [25,47,61] [] 0 0 (by decide)),Xki,Xki⟩,⟨Xkj,(zp false [5,27,33] [] 0 0 (by decide)),Xkj,Xkj⟩⟩,⟨⟨Xkk,(zp true [41,61] [32] 0 0 (by decide)),Xkk,Xkk⟩,⟨XcO,(zp true [14,19,35] [] 0 0 (by decide)),XcO,XcO⟩,⟨(R u109 Xkl 109),(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),(R u109 Xkl 109),(R u109 Xkl 109)⟩,⟨Xkm,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u118 118),Xkm,Xkm⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 35 5 (by decide)),(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.1⟩,⟨Xkn,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Xkn,Xkn⟩,⟨Xko,(zp true [14,25,47] [] 0 0 (by decide)),Xko,Xko⟩,⟨Xkp,(zp false [3,18] [46] 0 1 (by decide)),Xkp,Xkp⟩⟩,⟨⟨XuO,(zc 1 (by decide)),(R (zp false [18,53,57] [] 0 0 (by decide)) u118 118),XuO⟩,⟨Xkq,(zp true [7,47,62] [] 0 0 (by decide)),Xkq,Xkq⟩,⟨Xkr,(zp true [19,37,61] [] 0 0 (by decide)),Xkr,Xkr⟩,⟨Xks,(R (R (R (zp false [29,39] [40] 0 0 (by decide)) u30 30) u94 94) u104 104),Xks,Xks⟩⟩,⟨⟨Xkt,(zp true [14,62] [16] 1 0 (by decide)),Xkt,Xkt⟩,⟨Xku,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Xku,Xku⟩,⟨(R u45 Xkv 45),(R (R (zp true [22,35,47] [] 0 0 (by decide)) u23 23) u87 87),(R u45 Xkv 45),(R u45 Xkv 45)⟩,⟨Xkw,(R (R (R (zp false [3,29,51] [] 0 0 (by decide)) u30 30) u94 94) u116 116),Xkw,Xkw⟩⟩,⟨⟨Xkx,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Xkx,Xkx⟩,⟨Xeo,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Xeo,Xeo⟩,⟨Xdh,(zp true [26,41,61] [] 0 0 (by decide)),Xdh,Xdh⟩,⟨Xky,(R (zp false [5,54,57] [] 0 0 (by decide)) u119 119),Xky,Xky⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 42 1 (by decide)),(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u104 104),bk1.1.2.2.2.1.1⟩,⟨Xdb,XtH,Xdb,Xdb⟩,⟨(R u113 XcZ 113),(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),(R u113 XcZ 113),(R u113 XcZ 113)⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,53] [40] 1 0 (by decide)) u118 118),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [7,19] [32] 0 1 (by decide)),(R (R (R (zp false [24,29,53] [] 0 0 (by decide)) u30 30) u94 94) u118 118),bk65.2.2.1.1.2.1⟩,⟨(R u88 XkA 88),(zp true [11,14,25] [] 0 0 (by decide)),(R u88 XkA 88),(R u88 XkA 88)⟩,⟨XkB,(R (R Xtr u23 23) u87 87),XkB,XkB⟩,⟨XkC,(zp false [3,5,27] [] 0 0 (by decide)),XkC,XkC⟩⟩,⟨⟨XkD,(zp true [19,37] [32] 0 1 (by decide)),XkD,XkD⟩,⟨XkE,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),XkE,XkE⟩,⟨XcE,(R (R Xsw u23 23) u87 87),XcE,XcE⟩,⟨(R XkF u64 64),(R (zp false [3,54,57] [] 0 0 (by decide)) u119 119),(R XkF u64 64),(R XkF u64 64)⟩⟩,⟨⟨XkG,(zp true [28,62] [16] 1 0 (by decide)),XkG,XkG⟩,⟨XkH,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),XkH,XkH⟩,⟨XkI,(zp true [28,37,47] [] 0 0 (by decide)),XkI,XkI⟩,⟨XkJ,(R (R (R (zp false [6,29,51] [] 0 0 (by decide)) u30 30) u94 94) u116 116),XkJ,XkJ⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 48 5 (by decide)),(R (zp false [17,27,39] [] 0 0 (by decide)) u104 104),bk1.2.1.1.2.1.1⟩,⟨(R u113 XcA 113),(R (R XsU u23 23) u87 87),(R u113 XcA 113),(R u113 XcA 113)⟩,⟨XkK,(R (R (zp true [19,22,41] [] 0 0 (by decide)) u23 23) u87 87),XkK,XkK⟩,⟨(R u60 XkL 60),(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),(R u60 XkL 60),(R u60 XkL 60)⟩⟩,⟨⟨XuS,(R (zp true [11,31] [16] 0 0 (by decide)) u96 96),(R (R (zp false [27,51,53] [] 0 0 (by decide)) u116 116) u118 118),XuS⟩,⟨XkM,(R (R (R (zp true [11,22,31] [] 0 0 (by decide)) u23 23) u87 87) u96 96),XkM,XkM⟩,⟨XkN,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u23 23) u87 87) u96 96),XkN,XkN⟩,⟨(R u60 XkO 60),(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u116 116),(R u60 XkO 60),(R u60 XkO 60)⟩⟩,⟨⟨XaN,(R (R (zp true [22,28] [16] 1 0 (by decide)) u23 23) u87 87),XaN,XaN⟩,⟨(R XkP u94 94),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R XkP u94 94),(R XkP u94 94)⟩,⟨Xce,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Xce,Xce⟩,⟨Xeu,(R (zp false [5,17,51] [] 0 0 (by decide)) u116 116),Xeu,Xeu⟩⟩,⟨⟨XkQ,(zp true [35,38] [32] 0 1 (by decide)),XkQ,XkQ⟩,⟨(R (R XkR u96 96) u124 124),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R (R XkR u96 96) u124 124),(R (R XkR u96 96) u124 124)⟩,⟨XbH,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),XbH,XbH⟩,⟨XkS,(R (zp false [9,27,39] [] 0 0 (by decide)) u104 104),XkS,XkS⟩⟩⟩,⟨⟨⟨XuT,(zc 9 (by decide)),(R (R (zp false [18,20,29] [] 0 0 (by decide)) u30 30) u94 94),XuT⟩,⟨XcJ,(zp true [7,28,61] [] 0 0 (by decide)),XcJ,XcJ⟩,⟨XkT,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),XkT,XkT⟩,⟨(R XkU u56 56),(R (R (zp false [18,29] [40] 1 0 (by decide)) u30 30) u94 94),(R XkU u56 56),(R XkU u56 56)⟩⟩,⟨⟨(R Xby u78 78),(R (R (zp true [13,31] [16] 0 0 (by decide)) u78 78) u96 96),(R (R (R (R (zp false [29,51,53] [] 0 0 (by decide)) u30 30) u94 94) u116 116) u118 118),(R Xby u78 78)⟩,⟨XkV,(zp true [11,25,62] [] 0 0 (by decide)),XkV,XkV⟩,⟨(R (R XkW u104 104) u119 119),(R (R (R (zp true [22,28,31] [] 0 0 (by decide)) u23 23) u87 87) u96 96),(R (R XkW u104 104) u119 119),(R (R XkW u104 104) u119 119)⟩,⟨(R (R u60 XkX 60) u64 64),(zp false [3,20,27] [] 0 0 (by decide)),(R (R u60 XkX 60) u64 64),(R (R u60 XkX 60) u64 64)⟩⟩,⟨⟨XkY,(R (R (zp true [22,47] [32] 0 0 (by decide)) u23 23) u87 87),XkY,XkY⟩,⟨XkZ,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XkZ,XkZ⟩,⟨Xla,(zp true [26,28,35] [] 0 0 (by decide)),Xla,Xla⟩,⟨Xlb,(R (zp false [5,27,54] [] 0 0 (by decide)) u119 119),Xlb,Xlb⟩⟩,⟨⟨XaH,(zp true [47,61] [32] 0 1 (by decide)),XaH,XaH⟩,⟨(R XcX u94 94),(zp true [14,21,35] [] 0 0 (by decide)),(R XcX u94 94),(R XcX u94 94)⟩,⟨Xlc,(zp true [35,41,47] [] 0 0 (by decide)),Xlc,Xlc⟩,⟨XaS,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),XaS,XaS⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 31 4 (by decide)),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.1⟩,⟨Xao,(R (R XsA u23 23) u87 87),Xao,Xao⟩,⟨Xld,(R (R (R (zp true [14,22,31] [] 0 0 (by decide)) u23 23) u87 87) u96 96),Xld,Xld⟩,⟨(R (R Xle u16 16) u64 64),(zp true [35,61,62] [] 0 0 (by decide)),(R (R Xle u16 16) u64 64),(R (R Xle u16 16) u64 64)⟩⟩,⟨⟨XuV,(zb 57 3 (by decide)),(R (zp false [18,27,39] [] 0 0 (by decide)) u104 104),XuV⟩,⟨(R Xlf u23 23),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R Xlf u23 23),(R Xlf u23 23)⟩,⟨Xlg,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Xlg,Xlg⟩,⟨Xlh,(R (R (zp false [20,29] [46] 0 1 (by decide)) u30 30) u94 94),Xlh,Xlh⟩⟩,⟨⟨XuW,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R (zp false [30,33,51] [] 0 0 (by decide)) u116 116),XuW⟩,⟨Xli,(zp true [11,26,61] [] 0 0 (by decide)),Xli,Xli⟩,⟨Xlj,(R (R Xst u23 23) u87 87),Xlj,Xlj⟩,⟨Xdv,(R (zp false [3,24,51] [] 0 0 (by decide)) u116 116),Xdv,Xdv⟩⟩,⟨⟨(R Xae u78 78),(R (R (zp true [22,61] [32] 0 1 (by decide)) u23 23) u87 87),(R Xae u78 78),(R Xae u78 78)⟩,⟨Xlk,(R (R (R Xsj u23 23) u78 78) u87 87),Xlk,Xlk⟩,⟨Xll,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Xll,Xll⟩,⟨Xlm,(R (R (R (zp false [5,29,53] [] 0 0 (by decide)) u30 30) u94 94) u118 118),Xlm,Xlm⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 38 0 (by decide)),(R (R (R (R XrU u16 16) u30 30) u94 94) u118 118),bk65.1.2.1.1.1⟩,⟨Xln,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Xln,Xln⟩,⟨(R (R Xlo u87 87) u96 96),(zp true [14,26,41] [] 0 0 (by decide)),(R (R Xlo u87 87) u96 96),(R (R Xlo u87 87) u96 96)⟩,⟨Xlp,(zp false [5,6] [46] 0 1 (by decide)),Xlp,Xlp⟩⟩,⟨⟨XuY,(zb 61 4 (by decide)),(R (R (R (zp false [20,29,51] [] 0 0 (by decide)) u30 30) u94 94) u116 116),XuY⟩,⟨Xlq,(R (R (R (zp true [11,13,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xlq,Xlq⟩,⟨(R (R Xlr u104 104) u116 116),(zp true [19,47,61] [] 0 0 (by decide)),(R (R Xlr u104 104) u116 116),(R (R Xlr u104 104) u116 116)⟩,⟨Xls,(R (R (R (zp false [29,53] [40] 1 0 (by decide)) u30 30) u94 94) u118 118),Xls,Xls⟩⟩,⟨⟨Xlt,(zp true [19,25] [16] 0 0 (by decide)),Xlt,Xlt⟩,⟨Xlu,(zp true [11,35,47] [] 0 0 (by decide)),Xlu,Xlu⟩,⟨Xlv,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u23 23) u87 87),Xlv,Xlv⟩,⟨(R Xlw u64 64),(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),(R Xlw u64 64),(R Xlw u64 64)⟩⟩,⟨⟨Xlx,(zp true [26,47] [32] 0 0 (by decide)),Xlx,Xlx⟩,⟨Xly,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Xly,Xly⟩,⟨XdR,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),XdR,XdR⟩,⟨Xlz,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Xlz,Xlz⟩⟩⟩,⟨⟨⟨Xbj,XaY,(R (R (zp false [17,18,29] [] 0 0 (by decide)) u30 30) u94 94),Xbj⟩,⟨(R (R XlA u78 78) u96 96),(R (R (zp true [7,21,22] [] 0 0 (by decide)) u23 23) u87 87),(R (R XlA u78 78) u96 96),(R (R XlA u78 78) u96 96)⟩,⟨XlB,(zp true [14,41,61] [] 0 0 (by decide)),XlB,XlB⟩,⟨Xeb,(R (R (zp false [6,29] [40] 1 0 (by decide)) u30 30) u94 94),Xeb,Xeb⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [7,31] [16] 0 0 (by decide)) u96 96),(R (R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u94 94) u116 116),bk65.2.2.2.1.1⟩,⟨(R XlC u23 23),(zp true [11,19,25] [] 0 0 (by decide)),(R XlC u23 23),(R XlC u23 23)⟩,⟨XlD,Xsz,XlD,XlD⟩,⟨XlE,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),XlE,XlE⟩⟩,⟨⟨XlF,(zp true [19,62] [32] 0 1 (by decide)),XlF,XlF⟩,⟨XlG,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),XlG,XlG⟩,⟨XlH,(zp true [25,26,47] [] 0 0 (by decide)),XlH,XlH⟩,⟨(R XlI u119 119),(R (R (zp false [5,9,29] [] 0 0 (by decide)) u30 30) u94 94),(R XlI u119 119),(R XlI u119 119)⟩⟩,⟨⟨XlJ,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),XlJ,XlJ⟩,⟨(R u60 XlK 60),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R u60 XlK 60),(R u60 XlK 60)⟩,⟨(R u109 Xdz 109),(zp true [28,41,62] [] 0 0 (by decide)),(R u109 Xdz 109),(R u109 Xdz 109)⟩,⟨XlL,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),XlL,XlL⟩⟩⟩,⟨⟨⟨XbD,(zb 51 5 (by decide)),(R (R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),XbD⟩,⟨XlM,(zp true [7,25,47] [] 0 0 (by decide)),XlM,XlM⟩,⟨XlN,(zp true [19,25,35] [] 0 0 (by decide)),XlN,XlN⟩,⟨XlO,(R (R (zp false [15,54] [46] 0 1 (by decide)) u16 16) u119 119),XlO,XlO⟩⟩,⟨⟨Xva,(zp true [11,47] [32] 0 1 (by decide)),(R (R (R (zp false [29,30,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),Xva⟩,⟨(R u88 XlP 88),(R (R (zp true [11,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R u88 XlP 88),(R u88 XlP 88)⟩,⟨(R (R XbS u104 104) u118 118),(R (R XtG u23 23) u87 87),(R (R XbS u104 104) u118 118),(R (R XbS u104 104) u118 118)⟩,⟨XdV,(R (R (zp false [3,17,29] [] 0 0 (by decide)) u30 30) u94 94),XdV,XdV⟩⟩,⟨⟨Xaj,(R (R (R (zp true [22,31] [32] 0 0 (by decide)) u23 23) u87 87) u96 96),Xaj,Xaj⟩,⟨XlQ,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),XlQ,XlQ⟩,⟨XlR,(zp true [25,35,41] [] 0 0 (by decide)),XlR,XlR⟩,⟨Xes,(zp false [5,18,57] [] 0 0 (by decide)),Xes,Xes⟩⟩,⟨⟨XlS,(zp true [37,41] [32] 0 1 (by decide)),XlS,XlS⟩,⟨(R XlT u30 30),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R XlT u30 30),(R XlT u30 30)⟩,⟨XlU,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),XlU,XlU⟩,⟨XlV,(R (R (zp false [9,29,57] [] 0 0 (by decide)) u30 30) u94 94),XlV,XlV⟩⟩⟩⟩,⟨⟨⟨⟨Xbd,(zb 33 1 (by decide)),(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u118 118),Xbd⟩,⟨(R XlW u78 78),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R XlW u78 78),(R XlW u78 78)⟩,⟨XlX,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u23 23) u87 87),XlX,XlX⟩,⟨bk49.1.1.1.2.1,(zp true [38,61,62] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Xvb,(zb 59 1 (by decide)),(R (R (R (zp false [18,29,53] [] 0 0 (by decide)) u30 30) u94 94) u118 118),Xvb⟩,⟨XlZ,(zp true [7,35,37] [] 0 0 (by decide)),XlZ,XlZ⟩,⟨Xch,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Xch,Xch⟩,⟨(R (R Xma u23 23) u56 56),(R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u94 94),(R (R Xma u23 23) u56 56),(R (R Xma u23 23) u56 56)⟩⟩,⟨⟨Xvc,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R (R (R (zp false [39,51,54] [] 0 0 (by decide)) u104 104) u116 116) u119 119),Xvc⟩,⟨XdW,(zp true [11,28,41] [] 0 0 (by decide)),XdW,XdW⟩,⟨Xem,(R (R (R (zp true [22,31,38] [] 0 0 (by decide)) u23 23) u87 87) u96 96),Xem,Xem⟩,⟨Xmb,(R (zp false [3,27,51] [] 0 0 (by decide)) u116 116),Xmb,Xmb⟩⟩,⟨⟨(R Xmc u78 78),(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),(R Xmc u78 78),(R Xmc u78 78)⟩,⟨Xmd,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Xmd,Xmd⟩,⟨Xep,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Xep,Xep⟩,⟨Xme,(R (R (zp false [5,39,51] [] 0 0 (by decide)) u104 104) u116 116),Xme,Xme⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 41 0 (by decide)),(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u116 116),bk1.1.2.1.2.2.1⟩,⟨Xmf,(R (R Xsg u23 23) u87 87),Xmf,Xmf⟩,⟨(R (R (R Xmg u16 16) u30 30) u64 64),(zp true [14,28,41] [] 0 0 (by decide)),(R (R (R Xmg u16 16) u30 30) u64 64),(R (R (R Xmg u16 16) u30 30) u64 64)⟩,⟨Xmh,(R (R (zp false [5,29] [40] 1 0 (by decide)) u30 30) u94 94),Xmh,Xmh⟩⟩,⟨⟨Xbk,(zb 62 1 (by decide)),(R (R (zp false [20,39,51] [] 0 0 (by decide)) u104 104) u116 116),Xbk⟩,⟨Xel,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Xel,Xel⟩,⟨Xmi,(R (R XtL u23 23) u87 87),Xmi,Xmi⟩,⟨(R u60 Xmj 60),(R (zp false [30,53] [46] 0 1 (by decide)) u118 118),(R u60 Xmj 60),(R u60 Xmj 60)⟩⟩,⟨⟨Xar,(zp true [19,26] [32] 0 1 (by decide)),Xar,Xar⟩,⟨Xmk,(zp true [11,41,61] [] 0 0 (by decide)),Xmk,Xmk⟩,⟨Xdf,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u23 23) u87 87),Xdf,Xdf⟩,⟨(R (R Xml u30 30) u64 64),(zp false [3,33,57] [] 0 0 (by decide)),(R (R Xml u30 30) u64 64),(R (R Xml u30 30) u64 64)⟩⟩,⟨⟨Xas,(zp true [26,62] [32] 0 1 (by decide)),Xas,Xas⟩,⟨(R u60 Xdg 60),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R u60 Xdg 60),(R u60 Xdg 60)⟩,⟨XbX,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),XbX,XbX⟩,⟨Xmm,(R (R (zp false [6,17,29] [] 0 0 (by decide)) u30 30) u94 94),Xmm,Xmm⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 47 3 (by decide)),(R (zp false [17,18,54] [] 0 0 (by decide)) u119 119),bk65.1.2.2.1.2.2⟩,⟨(R (R Xmn u78 78) u96 96),(R (R Xtn u23 23) u87 87),(R (R Xmn u78 78) u96 96),(R (R Xmn u78 78) u96 96)⟩,⟨Xmo,(R (R XsY u23 23) u87 87),Xmo,Xmo⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [9,29] [40] 1 0 (by decide)) u30 30) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨XbE,(zp true [7,61] [32] 0 1 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u116 116),XbE⟩,⟨Xmq,(R (R XtC u23 23) u87 87),Xmq,Xmq⟩,⟨Xmr,Xsf,Xmr,Xmr⟩,⟨(R XdN u124 124),(R (zp false [3,6,51] [] 0 0 (by decide)) u116 116),(R XdN u124 124),(R XdN u124 124)⟩⟩,⟨⟨(R Xms u104 104),(zp true [21,35] [32] 0 1 (by decide)),(R Xms u104 104),(R Xms u104 104)⟩,⟨Xmt,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Xmt,Xmt⟩,⟨Xmu,(zp true [25,28,35] [] 0 0 (by decide)),Xmu,Xmu⟩,⟨(R u128 (R u120 Xmv 120) 128),(R (R (R XtJ u16 16) u30 30) u94 94),(R u128 (R u120 Xmv 120) 128),(R u128 (R u120 Xmv 120) 128)⟩⟩,⟨⟨Xmw,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),Xmw,Xmw⟩,⟨Xmx,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Xmx,Xmx⟩,⟨Xcp,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Xcp,Xcp⟩,⟨Xmy,(R (R (zp false [9,17,29] [] 0 0 (by decide)) u30 30) u94 94),Xmy,Xmy⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 53 4 (by decide)),(R (R (zp false [17,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk65.2.1.1.2.2.1⟩,⟨Xmz,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Xmz,Xmz⟩,⟨XmA,(zp true [19,25,62] [] 0 0 (by decide)),XmA,XmA⟩,⟨bk49.2.2.1.2.1,(zp false [17,27] [46] 0 1 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Xvg,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),(R (R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),Xvg⟩,⟨(R (R XmC u94 94) u118 118),(zp true [11,25,28] [] 0 0 (by decide)),(R (R XmC u94 94) u118 118),(R (R XmC u94 94) u118 118)⟩,⟨XmD,(R (R (zp true [22,26,35] [] 0 0 (by decide)) u23 23) u87 87),XmD,XmD⟩,⟨(R XmE u124 124),(zp false [3,17,57] [] 0 0 (by decide)),(R XmE u124 124),(R XmE u124 124)⟩⟩,⟨⟨XmF,(R (R Xts u23 23) u87 87),XmF,XmF⟩,⟨XmG,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),XmG,XmG⟩,⟨Xeg,(zp true [25,41,47] [] 0 0 (by decide)),Xeg,Xeg⟩,⟨XmH,(R (zp false [5,24,39] [] 0 0 (by decide)) u104 104),XmH,XmH⟩⟩,⟨⟨XmI,(zp true [41,47] [32] 0 0 (by decide)),XmI,XmI⟩,⟨XmJ,(R (R XtK u23 23) u87 87),XmJ,XmJ⟩,⟨(R u45 XmK 45),(R (zp true [31,41,61] [] 0 0 (by decide)) u96 96),(R u45 XmK 45),(R u45 XmK 45)⟩,⟨XmL,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),XmL,XmL⟩⟩⟩⟩,⟨⟨⟨⟨Xbn,(zb 35 0 (by decide)),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u116 116),Xbn⟩,⟨(R (R Xai u16 16) u30 30),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R (R Xai u16 16) u30 30),(R (R Xai u16 16) u30 30)⟩,⟨XbG,(zp true [14,25,28] [] 0 0 (by decide)),XbG,XbG⟩,⟨XbQ,(zp true [47,61,62] [] 0 0 (by decide)),XbQ,XbQ⟩⟩,⟨⟨Xvh,(zb 59 4 (by decide)),(R (R (zp false [18,39,51] [] 0 0 (by decide)) u104 104) u116 116),Xvh⟩,⟨(R Xcj u87 87),(zp true [7,37,62] [] 0 0 (by decide)),(R Xcj u87 87),(R Xcj u87 87)⟩,⟨XmM,(zp true [19,35,62] [] 0 0 (by decide)),XmM,XmM⟩,⟨bk49.2.2.2.1.1,(R (zp false [27,54] [46] 0 1 (by decide)) u119 119),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Xvi,(R (R (zp true [14,22] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [53,54,57] [] 0 0 (by decide)) u118 118) u119 119),Xvi⟩,⟨XmO,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),XmO,XmO⟩,⟨(R XmP u56 56),(R (R (R (zp true [22,31,62] [] 0 0 (by decide)) u23 23) u87 87) u96 96),(R XmP u56 56),(R XmP u56 56)⟩,⟨XmQ,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u30 30) u94 94),XmQ,XmQ⟩⟩,⟨⟨XmR,(zp true [25,47] [32] 0 0 (by decide)),XmR,XmR⟩,⟨XmS,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),XmS,XmS⟩,⟨(R XmT u124 124),(zp true [26,37,47] [] 0 0 (by decide)),(R XmT u124 124),(R XmT u124 124)⟩,⟨XmU,(R (R (zp false [5,51,54] [] 0 0 (by decide)) u116 116) u119 119),XmU,XmU⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 41 4 (by decide)),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.2.2⟩,⟨XaP,(R (R Xtg u23 23) u87 87),XaP,XaP⟩,⟨XmV,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),XmV,XmV⟩,⟨bk49.1.2.2.1.1,(zp false [5,33] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 62 5 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u104 104),bk1.2.2.1.1.2.2⟩,⟨XmX,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),XmX,XmX⟩,⟨Xcs,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u23 23) u87 87),Xcs,Xcs⟩,⟨(R u60 XmY 60),(R (R (zp false [39,53] [40] 1 0 (by decide)) u104 104) u118 118),(R u60 XmY 60),(R u60 XmY 60)⟩⟩,⟨⟨(R (R XmZ u16 16) u24 24),(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),(R (R XmZ u16 16) u24 24),(R (R XmZ u16 16) u24 24)⟩,⟨Xdw,Xsx,Xdw,Xdw⟩,⟨XdP,(R (R XrY u23 23) u87 87),XdP,XdP⟩,⟨Xna,(R (R (zp false [3,51,54] [] 0 0 (by decide)) u116 116) u119 119),Xna,Xna⟩⟩,⟨⟨Xnb,(zp true [28,47] [16] 1 0 (by decide)),Xnb,Xnb⟩,⟨(R u60 XdQ 60),(R Xtj u78 78),(R u60 XdQ 60),(R u60 XdQ 60)⟩,⟨Xnc,(zp true [28,35,47] [] 0 0 (by decide)),Xnc,Xnc⟩,⟨Xnd,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u30 30) u94 94),Xnd,Xnd⟩⟩⟩,⟨⟨⟨Xvl,(zb 48 0 (by decide)),(R (zp false [17,24,39] [] 0 0 (by decide)) u104 104),Xvl⟩,⟨(R u49 Xne 49),(R (R (zp true [7,22,41] [] 0 0 (by decide)) u23 23) u87 87),(R u49 Xne 49),(R u49 Xne 49)⟩,⟨Xnf,(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u23 23) u87 87) u96 96),Xnf,Xnf⟩,⟨XdB,(R (R (R XrN u16 16) u30 30) u94 94),XdB,XdB⟩⟩,⟨⟨Xvm,(R (R (zp true [11,22] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [27,39,53] [] 0 0 (by decide)) u104 104) u118 118),Xvm⟩,⟨(R Xde u87 87),(R (R XsH u23 23) u87 87),(R Xde u87 87),(R Xde u87 87)⟩,⟨Xng,(zp true [21,47,62] [] 0 0 (by decide)),Xng,Xng⟩,⟨Xnh,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),Xnh,Xnh⟩⟩,⟨⟨XaC,(R (R (zp true [22,26] [16] 1 0 (by decide)) u23 23) u87 87),XaC,XaC⟩,⟨Xef,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Xef,Xef⟩,⟨Xni,(R (zp true [25,31,35] [] 0 0 (by decide)) u96 96),Xni,Xni⟩,⟨Xnj,(zp false [5,17,27] [] 0 0 (by decide)),Xnj,Xnj⟩⟩,⟨⟨Xnk,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),Xnk,Xnk⟩,⟨(R (R Xnl u96 96) u124 124),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R (R Xnl u96 96) u124 124),(R (R Xnl u96 96) u124 124)⟩,⟨Xer,(R (zp true [31,35,61] [] 0 0 (by decide)) u96 96),Xer,Xer⟩,⟨Xnm,(R (zp false [9,24,39] [] 0 0 (by decide)) u104 104),Xnm,Xnm⟩⟩⟩,⟨⟨⟨Xbo,(zb 54 2 (by decide)),(R (R (zp false [17,51,53] [] 0 0 (by decide)) u116 116) u118 118),Xbo⟩,⟨Xnn,(zp true [7,26,62] [] 0 0 (by decide)),Xnn,Xnn⟩,⟨XbY,Xsk,XbY,XbY⟩,⟨Xno,(R (zp false [17,51] [46] 0 1 (by decide)) u116 116),Xno,Xno⟩⟩,⟨⟨Xvn,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (R (R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u94 94) u104 104) u118 118),Xvn⟩,⟨(R u120 (R u88 Xnp 88) 120),(zp true [11,25,41] [] 0 0 (by decide)),(R u120 (R u88 Xnp 88) 120),(R u120 (R u88 Xnp 88) 120)⟩,⟨Xnq,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u23 23) u87 87),Xnq,Xnq⟩,⟨(R (R u60 Xnr 60) u64 64),(zp false [3,18,30] [] 0 0 (by decide)),(R (R u60 Xnr 60) u64 64),(R (R u60 Xnr 60) u64 64)⟩⟩,⟨⟨Xns,(R (R (zp true [22,41] [32] 0 1 (by decide)) u23 23) u87 87),Xns,Xns⟩,⟨Xnt,(R (R (R Xtc u23 23) u78 78) u87 87),Xnt,Xnt⟩,⟨Xnu,(zp true [25,47,62] [] 0 0 (by decide)),Xnu,Xnu⟩,⟨Xnv,(R (zp false [5,27,39] [] 0 0 (by decide)) u104 104),Xnv,Xnv⟩⟩,⟨⟨Xaw,(zp true [41,62] [32] 0 1 (by decide)),Xaw,Xaw⟩,⟨(R Xdy u94 94),(zp true [14,19,61] [] 0 0 (by decide)),(R Xdy u94 94),(R Xdy u94 94)⟩,⟨(R u109 Xnw 109),(R (zp true [31,61,62] [] 0 0 (by decide)) u96 96),(R u109 Xnw 109),(R u109 Xnw 109)⟩,⟨Xnx,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),Xnx,Xnx⟩⟩⟩⟩,⟨⟨⟨⟨Xbw,(zb 37 1 (by decide)),(R (R (R XrR u16 16) u30 30) u94 94),Xbw⟩,⟨(R XaE u16 16),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R XaE u16 16),(R XaE u16 16)⟩,⟨Xny,(zp true [14,25,61] [] 0 0 (by decide)),Xny,Xny⟩,⟨XdS,(R (R (zp false [3,29] [40] 1 0 (by decide)) u30 30) u94 94),XdS,XdS⟩⟩,⟨⟨Xvo,(zb 61 0 (by decide)),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u94 94),Xvo⟩,⟨Xnz,XrX,Xnz,Xnz⟩,⟨(R (R XcQ u104 104) u116 116),(zp true [19,37,62] [] 0 0 (by decide)),(R (R XcQ u104 104) u116 116),(R (R XcQ u104 104) u116 116)⟩,⟨Xdd,(R (R (R (zp false [29,39] [40] 1 0 (by decide)) u30 30) u94 94) u104 104),Xdd,Xdd⟩⟩,⟨⟨(R XaK u87 87),(zp true [14,62] [32] 0 0 (by decide)),(R XaK u87 87),(R XaK u87 87)⟩,⟨XnA,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),XnA,XnA⟩,⟨(R u109 XnB 109),(R (R (zp true [22,35,61] [] 0 0 (by decide)) u23 23) u87 87),(R u109 XnB 109),(R u109 XnB 109)⟩,⟨Xcl,(R (R (R (zp false [3,29,53] [] 0 0 (by decide)) u30 30) u94 94) u118 118),Xcl,Xcl⟩⟩,⟨⟨XnC,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),XnC,XnC⟩,⟨XbN,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),XbN,XbN⟩,⟨XnD,(zp true [26,41,62] [] 0 0 (by decide)),XnD,XnD⟩,⟨XnE,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),XnE,XnE⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 42 2 (by decide)),(R (R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u116 116) u118 118),bk1.1.2.1.1.2.1⟩,⟨XnF,(zp true [7,19,37] [] 0 0 (by decide)),XnF,XnF⟩,⟨(R u113 XdJ 113),(R (zp true [14,31,61] [] 0 0 (by decide)) u96 96),(R u113 XdJ 113),(R u113 XdJ 113)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,53] [46] 0 1 (by decide)) u118 118),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨XbC,(R (R (zp true [7,22] [16] 0 0 (by decide)) u23 23) u87 87),(R (R (zp false [24,29,57] [] 0 0 (by decide)) u30 30) u94 94),XbC⟩,⟨(R u88 XnH 88),(zp true [11,14,28] [] 0 0 (by decide)),(R u88 XnH 88),(R u88 XnH 88)⟩,⟨XnI,(zp true [21,26,47] [] 0 0 (by decide)),XnI,XnI⟩,⟨XnJ,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u30 30) u94 94),XnJ,XnJ⟩⟩,⟨⟨(R u88 XnK 88),(zp true [19,41] [16] 0 0 (by decide)),(R u88 XnK 88),(R u88 XnK 88)⟩,⟨(R XnL u30 30),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R XnL u30 30),(R XnL u30 30)⟩,⟨XnM,(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),XnM,XnM⟩,⟨(R XnN u64 64),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R XnN u64 64),(R XnN u64 64)⟩⟩,⟨⟨XnO,(zp true [28,62] [32] 0 1 (by decide)),XnO,XnO⟩,⟨(R u60 XnP 60),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),(R u60 XnP 60),(R u60 XnP 60)⟩,⟨XnQ,(zp true [28,37,61] [] 0 0 (by decide)),XnQ,XnQ⟩,⟨XnR,(R (R (R (zp false [6,29,53] [] 0 0 (by decide)) u30 30) u94 94) u118 118),XnR,XnR⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 51 0 (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u116 116),bk1.2.1.1.2.1.2⟩,⟨(R u113 Xdk 113),(zp true [7,25,26] [] 0 0 (by decide)),(R u113 Xdk 113),(R u113 Xdk 113)⟩,⟨Xdi,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u23 23) u87 87),Xdi,Xdi⟩,⟨(R u60 XnS 60),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R u60 XnS 60),(R u60 XnS 60)⟩⟩,⟨⟨Xvr,(R (zp true [11,31] [32] 0 0 (by decide)) u96 96),(R (zp false [27,51,57] [] 0 0 (by decide)) u116 116),Xvr⟩,⟨XnT,(R (R Xso u23 23) u87 87),XnT,XnT⟩,⟨XnU,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u23 23) u87 87),XnU,XnU⟩,⟨(R u60 XnV 60),(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u118 118),(R u60 XnV 60),(R u60 XnV 60)⟩⟩,⟨⟨XnW,(R (R (zp true [22,28] [32] 0 0 (by decide)) u23 23) u87 87),XnW,XnW⟩,⟨XnX,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),XnX,XnX⟩,⟨XcN,(R (zp true [25,31,47] [] 0 0 (by decide)) u96 96),XcN,XcN⟩,⟨XnY,(zp false [5,17,57] [] 0 0 (by decide)),XnY,XnY⟩⟩,⟨⟨XnZ,(zp true [35,61] [32] 0 1 (by decide)),XnZ,XnZ⟩,⟨Xoa,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Xoa,Xoa⟩,⟨Xob,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Xob,Xob⟩,⟨Xoc,(zp false [9,27,57] [] 0 0 (by decide)),Xoc,Xoc⟩⟩⟩,⟨⟨⟨Xbx,(zb 56 1 (by decide)),(R (R (zp false [18,24,29] [] 0 0 (by decide)) u30 30) u94 94),Xbx⟩,⟨Xod,(zp true [7,28,62] [] 0 0 (by decide)),Xod,Xod⟩,⟨Xoe,(zp true [19,28,47] [] 0 0 (by decide)),Xoe,Xoe⟩,⟨(R Xof u56 56),(R (R (zp false [18,29] [46] 0 1 (by decide)) u30 30) u94 94),(R Xof u56 56),(R Xof u56 56)⟩⟩,⟨⟨Xvs,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),(R (R (R (R (zp false [29,51,54] [] 0 0 (by decide)) u30 30) u94 94) u116 116) u119 119),Xvs⟩,⟨Xog,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Xog,Xog⟩,⟨(R (R Xoh u104 104) u119 119),(R (R (zp true [22,28,35] [] 0 0 (by decide)) u23 23) u87 87),(R (R Xoh u104 104) u119 119),(R (R Xoh u104 104) u119 119)⟩,⟨Xcc,(R (R (zp false [3,20,29] [] 0 0 (by decide)) u30 30) u94 94),Xcc,Xcc⟩⟩,⟨⟨Xoi,(R (R XtS u23 23) u87 87),Xoi,Xoi⟩,⟨Xoj,(R (R (R (zp true [13,22,38] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xoj,Xoj⟩,⟨Xok,(zp true [26,28,47] [] 0 0 (by decide)),Xok,Xok⟩,⟨Xol,(zp false [5,27,57] [] 0 0 (by decide)),Xol,Xol⟩⟩,⟨⟨Xom,(zp true [47,62] [32] 0 1 (by decide)),Xom,Xom⟩,⟨(R Xon u94 94),(zp true [14,21,62] [] 0 0 (by decide)),(R Xon u94 94),(R Xon u94 94)⟩,⟨(R Xoo u64 64),(zp true [35,41,61] [] 0 0 (by decide)),(R Xoo u64 64),(R Xoo u64 64)⟩,⟨Xop,(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u104 104),Xop,Xop⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 31 5 (by decide)),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u118 118),bk1.1.1.2.2.2.1⟩,⟨Xay,(zp true [7,11,25] [] 0 0 (by decide)),Xay,Xay⟩,⟨Xoq,(R (R (zp true [14,22,35] [] 0 0 (by decide)) u23 23) u87 87),Xoq,Xoq⟩,⟨(R u128 Xor 128),(zp true [37,47,61] [] 0 0 (by decide)),(R u128 Xor 128),(R u128 Xor 128)⟩⟩,⟨⟨Xvu,(zb 57 4 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u116 116),Xvu⟩,⟨Xos,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),Xos,Xos⟩,⟨Xea,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Xea,Xea⟩,⟨Xot,(zp false [20,30] [46] 0 1 (by decide)),Xot,Xot⟩⟩,⟨⟨(R Xvv u23 23),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (R (zp false [30,39,51] [] 0 0 (by decide)) u104 104) u116 116),(R Xvv u23 23)⟩,⟨Xou,(zp true [11,26,62] [] 0 0 (by decide)),Xou,Xou⟩,⟨Xck,(R (R XsT u23 23) u87 87),Xck,Xck⟩,⟨Xov,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u94 94),Xov,Xov⟩⟩,⟨⟨(R Xow u78 78),(R (R (zp true [22,62] [16] 1 0 (by decide)) u23 23) u87 87),(R Xow u78 78),(R Xow u78 78)⟩,⟨Xox,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Xox,Xox⟩,⟨(R u60 Xoy 60),(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),(R u60 Xoy 60),(R u60 Xoy 60)⟩,⟨Xoz,(R (R (R (zp false [5,29,54] [] 0 0 (by decide)) u30 30) u94 94) u119 119),Xoz,Xoz⟩⟩⟩,⟨⟨⟨(R u65 Xbg 65),(zb 38 3 (by decide)),(R (R (R (R XrV u16 16) u30 30) u94 94) u119 119),(R u65 Xbg 65)⟩,⟨XoA,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),XoA,XoA⟩,⟨(R (R XoB u87 87) u96 96),(zp true [14,26,47] [] 0 0 (by decide)),(R (R XoB u87 87) u96 96),(R (R XoB u87 87) u96 96)⟩,⟨XoC,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),XoC,XoC⟩⟩,⟨⟨Xvw,(zb 61 5 (by decide)),(R (R (R (zp false [20,29,53] [] 0 0 (by decide)) u30 30) u94 94) u118 118),Xvw⟩,⟨XoD,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),XoD,XoD⟩,⟨(R (R XbI u104 104) u116 116),(zp true [19,47,62] [] 0 0 (by decide)),(R (R XbI u104 104) u116 116),(R (R XbI u104 104) u116 116)⟩,⟨XoE,(R (R (R (zp false [29,53] [46] 0 1 (by decide)) u30 30) u94 94) u118 118),XoE,XoE⟩⟩,⟨⟨Xag,(zp true [19,25] [16] 1 0 (by decide)),Xag,Xag⟩,⟨XoF,(zp true [11,35,61] [] 0 0 (by decide)),XoF,XoF⟩,⟨XoG,(R (R (zp true [22,37,62] [] 0 0 (by decide)) u23 23) u87 87),XoG,XoG⟩,⟨(R (R XoH u30 30) u64 64),(R (zp false [3,30,51] [] 0 0 (by decide)) u116 116),(R (R XoH u30 30) u64 64),(R (R XoH u30 30) u64 64)⟩⟩,⟨⟨XaL,(zp true [26,47] [32] 0 1 (by decide)),XaL,XaL⟩,⟨XoI,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),XoI,XoI⟩,⟨(R u45 XoJ 45),(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),(R u45 XoJ 45),(R u45 XoJ 45)⟩,⟨XoK,(R (R (zp false [6,15,51] [] 0 0 (by decide)) u16 16) u116 116),XoK,XoK⟩⟩⟩,⟨⟨⟨Xbs,XsF,(zp false [17,18,30] [] 0 0 (by decide)),Xbs⟩,⟨(R (R XoL u78 78) u96 96),(zp true [7,21,62] [] 0 0 (by decide)),(R (R XoL u78 78) u96 96),(R (R XoL u78 78) u96 96)⟩,⟨XoM,(zp true [14,41,62] [] 0 0 (by decide)),XoM,XoM⟩,⟨Xci,(zp false [6,30] [46] 0 1 (by decide)),Xci,Xci⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(R (R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u94 94) u118 118),bk65.2.1.2.2.2.2⟩,⟨XoN,(zp true [11,19,26] [] 0 0 (by decide)),XoN,XoN⟩,⟨XoO,Xta,XoO,XoO⟩,⟨XoP,(zp false [3,6,17] [] 0 0 (by decide)),XoP,XoP⟩⟩,⟨⟨(R u88 XoQ 88),(R (R (zp true [21,22] [16] 1 0 (by decide)) u23 23) u87 87),(R u88 XoQ 88),(R u88 XoQ 88)⟩,⟨XoR,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),XoR,XoR⟩,⟨XoS,(zp true [25,26,61] [] 0 0 (by decide)),XoS,XoS⟩,⟨(R u128 (R u120 XoT 120) 128),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u128 (R u120 XoT 120) 128),(R u128 (R u120 XoT 120) 128)⟩⟩,⟨⟨(R XoU u16 16),(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(R XoU u16 16),(R XoU u16 16)⟩,⟨(R u60 XoV 60),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u60 XoV 60),(R u60 XoV 60)⟩,⟨XoW,(zp true [28,47,61] [] 0 0 (by decide)),XoW,XoW⟩,⟨XoX,(R (R (R Xsp u16 16) u30 30) u94 94),XoX,XoX⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 53 0 (by decide)),(R (R (R (zp false [17,29,51] [] 0 0 (by decide)) u30 30) u94 94) u116 116),bk65.2.1.2.1.2.1⟩,⟨XoY,(zp true [7,25,61] [] 0 0 (by decide)),XoY,XoY⟩,⟨XoZ,(zp true [19,25,37] [] 0 0 (by decide)),XoZ,XoZ⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Xvz,(zp true [11,61] [32] 0 1 (by decide)),(R (R (R (zp false [29,30,53] [] 0 0 (by decide)) u30 30) u94 94) u118 118),Xvz⟩,⟨(R u88 Xpb 88),(R (R XsO u23 23) u87 87),(R u88 Xpb 88),(R u88 Xpb 88)⟩,⟨(R (R XcB u104 104) u118 118),(R (R Xsm u23 23) u87 87),(R (R XcB u104 104) u118 118),(R (R XcB u104 104) u118 118)⟩,⟨Xpc,(zp false [3,17,30] [] 0 0 (by decide)),Xpc,Xpc⟩⟩,⟨⟨Xau,(R (R (R (zp true [22,31] [32] 0 1 (by decide)) u23 23) u87 87) u96 96),Xau,Xau⟩,⟨XcV,(R (R (R XsD u23 23) u78 78) u87 87),XcV,XcV⟩,⟨Xpd,(zp true [25,35,47] [] 0 0 (by decide)),Xpd,Xpd⟩,⟨Xpe,(zp false [5,20,27] [] 0 0 (by decide)),Xpe,Xpe⟩⟩,⟨⟨Xav,(zp true [37,61] [32] 0 1 (by decide)),Xav,Xav⟩,⟨Xpf,(R (zp true [13,47,61] [] 0 0 (by decide)) u78 78),Xpf,Xpf⟩,⟨Xpg,(R (zp true [31,38,61] [] 0 0 (by decide)) u96 96),Xpg,Xpg⟩,⟨Xph,(R XsP u16 16),Xph,Xph⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 3 (by decide)),(R (R (R XrQ u16 16) u30 30) u94 94),bk65.1.1.1.2.2.1⟩,⟨(R (R Xaq u16 16) u30 30),(zp true [7,11,47] [] 0 0 (by decide)),(R (R Xaq u16 16) u30 30),(R (R Xaq u16 16) u30 30)⟩,⟨Xpi,(R (R XtQ u23 23) u87 87),Xpi,Xpi⟩,⟨bk49.1.1.2.1.2.1,(zp true [41,47,61] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨XvB,(zb 59 2 (by decide)),(R (R (R (zp false [18,29,54] [] 0 0 (by decide)) u30 30) u94 94) u119 119),XvB⟩,⟨Xpk,Xtu,Xpk,Xpk⟩,⟨Xpl,(zp true [19,35,37] [] 0 0 (by decide)),Xpl,Xpl⟩,⟨(R (R Xpm u23 23) u56 56),(R (R (zp false [27,29] [46] 0 1 (by decide)) u30 30) u94 94),(R (R Xpm u23 23) u56 56),(R (R Xpm u23 23) u56 56)⟩⟩,⟨⟨XvC,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R (R (zp false [39,53,57] [] 0 0 (by decide)) u104 104) u118 118),XvC⟩,⟨Xpn,(zp true [11,28,47] [] 0 0 (by decide)),Xpn,Xpn⟩,⟨Xpo,(R (R (R (zp true [22,31,41] [] 0 0 (by decide)) u23 23) u87 87) u96 96),Xpo,Xpo⟩,⟨Xpp,(R (zp false [3,27,53] [] 0 0 (by decide)) u118 118),Xpp,Xpp⟩⟩,⟨⟨Xpq,(R (zp true [25,31] [32] 0 1 (by decide)) u96 96),Xpq,Xpq⟩,⟨Xpr,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Xpr,Xpr⟩,⟨Xps,(zp true [26,35,37] [] 0 0 (by decide)),Xps,Xps⟩,⟨Xpt,(R (R (zp false [5,39,54] [] 0 0 (by decide)) u104 104) u119 119),Xpt,Xpt⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,XsZ,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u118 118),bk1.1.2.1.1.2.2⟩,⟨Xpu,(zp true [7,14,25] [] 0 0 (by decide)),Xpu,Xpu⟩,⟨(R (R (R (R Xpv u16 16) u24 24) u30 30) u64 64),(zp true [14,28,47] [] 0 0 (by decide)),(R (R (R (R Xpv u16 16) u24 24) u30 30) u64 64),(R (R (R (R Xpv u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Xpw 113),(R (R (zp false [5,29] [46] 0 1 (by decide)) u30 30) u94 94),(R u113 Xpw 113),(R u113 Xpw 113)⟩⟩,⟨⟨Xbt,(zb 62 2 (by decide)),(R (zp false [20,39,57] [] 0 0 (by decide)) u104 104),Xbt⟩,⟨(R Xpx u24 24),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R Xpx u24 24),(R Xpx u24 24)⟩,⟨Xpy,(R (R (R (zp true [21,22,31] [] 0 0 (by decide)) u23 23) u87 87) u96 96),Xpy,Xpy⟩,⟨(R u60 Xpz 60),(R (zp false [30,54] [46] 0 1 (by decide)) u119 119),(R u60 Xpz 60),(R u60 Xpz 60)⟩⟩,⟨⟨(R (R XpA u16 16) u24 24),(R (zp true [19,31] [16] 0 0 (by decide)) u96 96),(R (R XpA u16 16) u24 24),(R (R XpA u16 16) u24 24)⟩,⟨XpB,(zp true [11,41,62] [] 0 0 (by decide)),XpB,XpB⟩,⟨XpC,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u23 23) u87 87),XpC,XpC⟩,⟨(R u128 XpD 128),(R (R (zp false [3,39,51] [] 0 0 (by decide)) u104 104) u116 116),(R u128 XpD 128),(R u128 XpD 128)⟩⟩,⟨⟨XpE,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),XpE,XpE⟩,⟨XpF,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),XpF,XpF⟩,⟨XcG,(R (zp true [28,31,61] [] 0 0 (by decide)) u96 96),XcG,XcG⟩,⟨XpG,(R (R (zp false [6,18,29] [] 0 0 (by decide)) u30 30) u94 94),XpG,XpG⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 47 4 (by decide)),(zp false [17,20,27] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R u49 XpH 49),(R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u23 23) u87 87) u96 96),(R u49 XpH 49),(R u49 XpH 49)⟩,⟨XpI,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u23 23) u87 87),XpI,XpI⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨XvF,(zp true [7,62] [32] 0 1 (by decide)),(R (zp false [27,33,39] [] 0 0 (by decide)) u104 104),XvF⟩,⟨XpK,Xsh,XpK,XpK⟩,⟨XpL,(zp true [21,38,62] [] 0 0 (by decide)),XpL,XpL⟩,⟨(R XbT u124 124),(R (R (zp false [3,9,29] [] 0 0 (by decide)) u30 30) u94 94),(R XbT u124 124),(R XbT u124 124)⟩⟩,⟨⟨XpM,(zp true [21,41] [32] 0 1 (by decide)),XpM,XpM⟩,⟨XpN,(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XpN,XpN⟩,⟨XpO,(zp true [25,28,47] [] 0 0 (by decide)),XpO,XpO⟩,⟨(R u128 (R (R XpP u96 96) u124 124) 128),(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R u128 (R (R XpP u96 96) u124 124) 128),(R u128 (R (R XpP u96 96) u124 124) 128)⟩⟩,⟨⟨XpQ,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),XpQ,XpQ⟩,⟨XpR,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),XpR,XpR⟩,⟨XcY,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),XcY,XcY⟩,⟨XpS,(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),XpS,XpS⟩⟩⟩,⟨⟨⟨Xbe,(zb 53 5 (by decide)),(R (zp false [17,30,51] [] 0 0 (by decide)) u116 116),Xbe⟩,⟨XpT,(zp true [7,26,37] [] 0 0 (by decide)),XpT,XpT⟩,⟨XpU,(zp true [19,26,28] [] 0 0 (by decide)),XpU,XpU⟩,⟨XpV,(R (R (zp false [17,29] [40] 1 0 (by decide)) u30 30) u94 94),XpV,XpV⟩⟩,⟨⟨XvG,(R (R (R (zp true [13,22] [16] 1 0 (by decide)) u23 23) u78 78) u87 87),(R (R (R (zp false [29,33,51] [] 0 0 (by decide)) u30 30) u94 94) u116 116),XvG⟩,⟨(R u88 XpW 88),(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),(R u88 XpW 88),(R u88 XpW 88)⟩,⟨XpX,(R (R (zp true [22,26,37] [] 0 0 (by decide)) u23 23) u87 87),XpX,XpX⟩,⟨(R u60 XbF 60),(zp false [3,18,24] [] 0 0 (by decide)),(R u60 XbF 60),(R u60 XbF 60)⟩⟩,⟨⟨XaQ,(R (R (zp true [22,41] [16] 0 0 (by decide)) u23 23) u87 87),XaQ,XaQ⟩,⟨XpY,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),XpY,XpY⟩,⟨Xcn,(zp true [25,41,61] [] 0 0 (by decide)),Xcn,Xcn⟩,⟨XpZ,(R (zp false [5,24,51] [] 0 0 (by decide)) u116 116),XpZ,XpZ⟩⟩,⟨⟨Xaa,(zp true [41,47] [32] 0 1 (by decide)),Xaa,Xaa⟩,⟨Xqa,(zp true [14,19,25] [] 0 0 (by decide)),Xqa,Xqa⟩,⟨(R u45 Xqb 45),(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),(R u45 Xqb 45),(R u45 Xqb 45)⟩,⟨Xqc,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u104 104),Xqc,Xqc⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 35 2 (by decide)),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u118 118),bk65.1.1.2.1.2.2⟩,⟨(R Xqd u30 30),(R XtB u78 78),(R Xqd u30 30),(R Xqd u30 30)⟩,⟨Xqe,(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),Xqe,Xqe⟩,⟨Xcz,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Xcz,Xcz⟩⟩,⟨⟨XvI,(zb 59 5 (by decide)),(R (zp false [18,39,57] [] 0 0 (by decide)) u104 104),XvI⟩,⟨(R Xqf u87 87),(zp true [7,41,61] [] 0 0 (by decide)),(R Xqf u87 87),(R Xqf u87 87)⟩,⟨Xqg,(zp true [19,37,41] [] 0 0 (by decide)),Xqg,Xqg⟩,⟨Xqh,(R (R (zp false [29,30] [46] 0 1 (by decide)) u30 30) u94 94),Xqh,Xqh⟩⟩,⟨⟨Xqi,(zp true [14,47] [32] 0 1 (by decide)),Xqi,Xqi⟩,⟨Xqj,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Xqj,Xqj⟩,⟨(R Xqk u56 56),(R (R (zp true [22,35,38] [] 0 0 (by decide)) u23 23) u87 87),(R Xqk u56 56),(R Xqk u56 56)⟩,⟨Xql,(R (R Xti u30 30) u94 94),Xql,Xql⟩⟩,⟨⟨Xqm,(zp true [25,47] [32] 0 1 (by decide)),Xqm,Xqm⟩,⟨Xqn,(R XsJ u78 78),Xqn,Xqn⟩,⟨Xqo,(zp true [26,37,62] [] 0 0 (by decide)),Xqo,Xqo⟩,⟨XdE,(R (zp false [5,51,57] [] 0 0 (by decide)) u116 116),XdE,XdE⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 41 5 (by decide)),(R (R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u104 104) u116 116),bk1.1.2.2.1.1⟩,⟨Xab,(zp true [7,19,26] [] 0 0 (by decide)),Xab,Xab⟩,⟨(R u49 Xqp 49),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R u49 Xqp 49),(R u49 Xqp 49)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,39] [46] 0 1 (by decide)) u104 104),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [62] [16,32] 0 1 (by decide)),(R (R (zp false [24,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk1.2.2.1.2.2.2⟩,⟨(R u88 Xqr 88),(R XsV u78 78),(R u88 Xqr 88),(R u88 Xqr 88)⟩,⟨Xqs,(R (R Xsr u23 23) u87 87),Xqs,Xqs⟩,⟨(R u60 Xqt 60),(R (R (zp false [51,53] [46] 0 1 (by decide)) u116 116) u118 118),(R u60 Xqt 60),(R u60 Xqt 60)⟩⟩,⟨⟨(R (R Xqu u16 16) u24 24),(zp true [19,37] [16] 0 0 (by decide)),(R (R Xqu u16 16) u24 24),(R (R Xqu u16 16) u24 24)⟩,⟨Xqv,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Xqv,Xqv⟩,⟨XbV,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u23 23) u87 87),XbV,XbV⟩,⟨(R Xqw u64 64),(R (zp false [3,51,57] [] 0 0 (by decide)) u116 116),(R Xqw u64 64),(R Xqw u64 64)⟩⟩,⟨⟨Xqx,(zp true [28,47] [32] 0 1 (by decide)),Xqx,Xqx⟩,⟨(R u60 XbW 60),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),(R u60 XbW 60),(R u60 XbW 60)⟩,⟨Xqy,(zp true [28,35,61] [] 0 0 (by decide)),Xqy,Xqy⟩,⟨Xqz,(R (zp false [6,27,39] [] 0 0 (by decide)) u104 104),Xqz,Xqz⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 48 3 (by decide)),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u94 94),bk1.2.1.2.1.2.2⟩,⟨(R u113 XdL 113),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R u113 XdL 113),(R u113 XdL 113)⟩,⟨XqA,(R (R XsE u23 23) u87 87),XqA,XqA⟩,⟨(R (R XqB u116 116) u119 119),(R (R (R XrO u16 16) u30 30) u94 94),(R (R XqB u116 116) u119 119),(R (R XqB u116 116) u119 119)⟩⟩,⟨⟨XaV,(zp true [11,26] [32] 0 1 (by decide)),(R (R (zp false [27,39,54] [] 0 0 (by decide)) u104 104) u119 119),XaV⟩,⟨XdO,(R (R Xth u23 23) u87 87),XdO,XdO⟩,⟨XqC,(R (R XsG u23 23) u87 87),XqC,XqC⟩,⟨(R Xdm u124 124),(R (R (R Xsi u16 16) u30 30) u94 94),(R Xdm u124 124),(R Xdm u124 124)⟩⟩,⟨⟨XqD,(R (R (zp true [22,26] [32] 0 1 (by decide)) u23 23) u87 87),XqD,XqD⟩,⟨(R Xcm u94 94),(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),(R Xcm u94 94),(R Xcm u94 94)⟩,⟨XqE,(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),XqE,XqE⟩,⟨Xet,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u30 30) u94 94),Xet,Xet⟩⟩,⟨⟨XqF,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),XqF,XqF⟩,⟨(R (R XqG u96 96) u124 124),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R (R XqG u96 96) u124 124),(R (R XqG u96 96) u124 124)⟩,⟨XqH,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),XqH,XqH⟩,⟨XqI,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u94 94),XqI,XqI⟩⟩⟩,⟨⟨⟨XvM,Xeu,(R (R (zp false [17,51,54] [] 0 0 (by decide)) u116 116) u119 119),XvM⟩,⟨XdT,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),XdT,XdT⟩,⟨XcH,XsK,XcH,XcH⟩,⟨XqJ,(R (zp false [17,53] [46] 0 1 (by decide)) u118 118),XqJ,XqJ⟩⟩,⟨⟨(R Xbp u78 78),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (R (R (R (zp false [29,39,54] [] 0 0 (by decide)) u30 30) u94 94) u104 104) u119 119),(R Xbp u78 78)⟩,⟨(R (R u88 (R XqK u87 87) 88) u96 96),(zp true [11,25,47] [] 0 0 (by decide)),(R (R u88 (R XqK u87 87) 88) u96 96),(R (R u88 (R XqK u87 87) 88) u96 96)⟩,⟨(R (R Xcb u104 104) u119 119),(R (R XsM u23 23) u87 87),(R (R Xcb u104 104) u119 119),(R (R Xcb u104 104) u119 119)⟩,⟨(R u60 XqL 60),(R (zp false [3,18,51] [] 0 0 (by decide)) u116 116),(R u60 XqL 60),(R u60 XqL 60)⟩⟩,⟨⟨XqM,(R (R (zp true [22,47] [16] 0 0 (by decide)) u23 23) u87 87),XqM,XqM⟩,⟨XqN,(R (R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u23 23) u78 78) u87 87) u96 96),XqN,XqN⟩,⟨XqO,Xtw,XqO,XqO⟩,⟨XqP,(R (zp false [5,27,51] [] 0 0 (by decide)) u116 116),XqP,XqP⟩⟩,⟨⟨XqQ,(zp true [47,61] [16] 0 0 (by decide)),XqQ,XqQ⟩,⟨(R Xeh u94 94),(zp true [14,19,62] [] 0 0 (by decide)),(R Xeh u94 94),(R Xeh u94 94)⟩,⟨(R u109 XqR 109),(zp true [35,37,41] [] 0 0 (by decide)),(R u109 XqR 109),(R u109 XqR 109)⟩,⟨XqS,(R (R (R XtP u16 16) u30 30) u94 94),XqS,XqS⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 37 2 (by decide)),(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk65.1.1.2.2.1.1⟩,⟨(R XqT u16 16),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R XqT u16 16),(R XqT u16 16)⟩,⟨(R (R XqU u87 87) u96 96),(zp true [14,25,62] [] 0 0 (by decide)),(R (R XqU u87 87) u96 96),(R (R XqU u87 87) u96 96)⟩,⟨XbZ,(R (R (zp false [3,29] [46] 0 1 (by decide)) u30 30) u94 94),XbZ,XbZ⟩⟩,⟨⟨XvO,Xtl,(R (zp false [20,27,53] [] 0 0 (by decide)) u118 118),XvO⟩,⟨XqV,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),XqV,XqV⟩,⟨(R XdA u104 104),(zp true [19,38,47] [] 0 0 (by decide)),(R XdA u104 104),(R XdA u104 104)⟩,⟨XqW,(R (R (R (zp false [29,39] [46] 0 1 (by decide)) u30 30) u94 94) u104 104),XqW,XqW⟩⟩,⟨⟨(R XqX u87 87),(zp true [14,62] [32] 0 1 (by decide)),(R XqX u87 87),(R XqX u87 87)⟩,⟨XqY,(R (zp true [11,31,61] [] 0 0 (by decide)) u96 96),XqY,XqY⟩,⟨(R u109 XqZ 109),(R (R (zp true [22,35,62] [] 0 0 (by decide)) u23 23) u87 87),(R u109 XqZ 109),(R u109 XqZ 109)⟩,⟨Xra,(R (R (R (zp false [3,29,54] [] 0 0 (by decide)) u30 30) u94 94) u119 119),Xra,Xra⟩⟩,⟨⟨XaA,(zp true [26,37] [32] 0 1 (by decide)),XaA,XaA⟩,⟨Xrb,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Xrb,Xrb⟩,⟨Xrc,(zp true [26,47,61] [] 0 0 (by decide)),Xrc,Xrc⟩,⟨Xrd,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Xrd,Xrd⟩⟩⟩,⟨⟨⟨Xbq,(zb 44 0 (by decide)),(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u116 116),Xbq⟩,⟨Xre,(zp true [7,19,38] [] 0 0 (by decide)),Xre,Xre⟩,⟨(R u113 XbP 113),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R u113 XbP 113),(R u113 XbP 113)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,54] [46] 0 1 (by decide)) u119 119),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R XsS u23 23) u87 87),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk65.2.2.1.2.1.1⟩,⟨Xrg,(zp true [11,14,47] [] 0 0 (by decide)),Xrg,Xrg⟩,⟨Xrh,(zp true [21,28,47] [] 0 0 (by decide)),Xrh,Xrh⟩,⟨Xri,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),Xri,Xri⟩⟩,⟨⟨Xrj,(zp true [19,41] [32] 0 0 (by decide)),Xrj,Xrj⟩,⟨(R Xrk u30 30),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R Xrk u30 30),(R Xrk u30 30)⟩,⟨Xrl,(zp true [25,26,35] [] 0 0 (by decide)),Xrl,Xrl⟩,⟨(R u128 Xrm 128),(R (R (zp false [5,6,29] [] 0 0 (by decide)) u30 30) u94 94),(R u128 Xrm 128),(R u128 Xrm 128)⟩⟩,⟨⟨(R Xrn u16 16),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R Xrn u16 16),(R Xrn u16 16)⟩,⟨(R u60 XcF 60),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),(R u60 XcF 60),(R u60 XcF 60)⟩,⟨XdZ,(zp true [28,38,47] [] 0 0 (by decide)),XdZ,XdZ⟩,⟨Xro,(R (R (R (zp false [6,29,54] [] 0 0 (by decide)) u30 30) u94 94) u119 119),Xro,Xro⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 51 1 (by decide)),(R (zp false [17,27,53] [] 0 0 (by decide)) u118 118),bk1.2.1.1.2.2.1⟩,⟨Xrp,(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),Xrp,Xrp⟩,⟨Xrq,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u23 23) u87 87),Xrq,Xrq⟩,⟨(R u60 Xrr 60),(R (R (zp false [15,39] [40] 0 0 (by decide)) u16 16) u104 104),(R u60 Xrr 60),(R u60 Xrr 60)⟩⟩,⟨⟨XvR,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(R (R (zp false [27,53,54] [] 0 0 (by decide)) u118 118) u119 119),XvR⟩,⟨XbU,(R (R (zp true [11,22,37] [] 0 0 (by decide)) u23 23) u87 87),XbU,XbU⟩,⟨Xrs,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u23 23) u87 87),Xrs,Xrs⟩,⟨(R u60 Xrt 60),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u60 Xrt 60),(R u60 Xrt 60)⟩⟩,⟨⟨Xru,(R (R (zp true [22,28] [32] 0 1 (by decide)) u23 23) u87 87),Xru,Xru⟩,⟨(R Xrv u94 94),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R Xrv u94 94),(R Xrv u94 94)⟩,⟨Xrw,(R (zp true [25,31,61] [] 0 0 (by decide)) u96 96),Xrw,Xrw⟩,⟨XaY,(zp false [5,18,27] [] 0 0 (by decide)),XaY,XaY⟩⟩,⟨⟨Xrx,(zp true [35,62] [32] 0 1 (by decide)),Xrx,Xrx⟩,⟨Xry,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Xry,Xry⟩,⟨Xrz,(R (zp true [31,37,61] [] 0 0 (by decide)) u96 96),Xrz,Xrz⟩,⟨XrA,(R (R (zp false [9,29,33] [] 0 0 (by decide)) u30 30) u94 94),XrA,XrA⟩⟩⟩,⟨⟨⟨XaX,(zb 56 2 (by decide)),(R (zp false [18,24,51] [] 0 0 (by decide)) u116 116),XaX⟩,⟨XrB,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),XrB,XrB⟩,⟨XrC,(zp true [19,28,62] [] 0 0 (by decide)),XrC,XrC⟩,⟨(R XrD u56 56),(R (zp false [18,51] [46] 0 1 (by decide)) u116 116),(R XrD u56 56),(R XrD u56 56)⟩⟩,⟨⟨XvS,(R (R (zp true [13,31] [32] 0 0 (by decide)) u78 78) u96 96),(R (R (R (R (zp false [29,53,54] [] 0 0 (by decide)) u30 30) u94 94) u118 118) u119 119),XvS⟩,⟨XrE,(zp true [11,26,35] [] 0 0 (by decide)),XrE,XrE⟩,⟨(R XcK u119 119),(R (R XtN u23 23) u87 87),(R XcK u119 119),(R XcK u119 119)⟩,⟨XcL,(zp false [3,20,57] [] 0 0 (by decide)),XcL,XcL⟩⟩,⟨⟨Xan,(R (R (zp true [22,61] [16] 0 0 (by decide)) u23 23) u87 87),Xan,Xan⟩,⟨XrF,(R (R (R (zp true [13,22,41] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XrF,XrF⟩,⟨(R u60 XrG 60),XsC,(R u60 XrG 60),(R u60 XrG 60)⟩,⟨XrH,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u30 30) u94 94),XrH,XrH⟩⟩,⟨⟨XrI,(zp true [61,62] [32] 0 1 (by decide)),XrI,XrI⟩,⟨XrJ,(R (R XsQ u23 23) u87 87),XrJ,XrJ⟩,⟨(R XrK u16 16),(zp true [35,41,62] [] 0 0 (by decide)),(R XrK u16 16),(R XrK u16 16)⟩,⟨XrL,(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u116 116),XrL,XrL⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
