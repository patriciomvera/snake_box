import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s21916 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 57349) (lf 57349)) (node (lf 1008911880453079192) (lf 8855355999663247949896) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 5302231115) (lf 13282196222757368004680)) (node (node (lf 110511187435657) (lf 83572547584016) (lf 110511187435657) (lf 110511187435657)) (node (lf 62126769446929) (lf 950352989393338382) (lf 62126769446929) (lf 62126769446929)) (lf 123709085573325) (lf 62129856913457)) (node (node (lf 79724190736521) (lf 139648178307096) (lf 79724190736521) (lf 79724190736521)) (node (lf 855784546461073558) (lf 1098994318964588586) (lf 855784546461073558) (lf 855784546461073558)) (lf 2023575) (lf 16577781943)) (node (node (lf 12282159251) (lf 131954818023496) (lf 12282159251) (lf 12282159251)) (lf 1144019871287656606) (lf 1843423) (lf 3244303))) (node (node (node (lf 2483134469) (lf 3359063) (lf 2483134469) (lf 2483134469)) (node (lf 161631833481222) (lf 131955220676686) (lf 161631833481222) (lf 161631833481222)) (lf 130306155323589) (lf 7449960523)) (node (node (lf 13624500363) (lf 9150404794865009737744) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357227335731) (lf 950373880517230612) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 132506252353681) (lf 132507191877809)) (node (node (lf 6493974569610265067656) (lf 102265185058846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1531963) (lf 122609505796152) (lf 1531963) (lf 1531963)) (lf 14564368537) (lf 8523833451)) (node (node (lf 88520954912905) (lf 136354475212896) (lf 88520954912905) (lf 88520954912905)) (lf 11953940561512800755716) (lf 876645) (lf 3391773))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (node (lf 15637717129) (lf 1004392885984198664) (lf 15637717129) (lf 15637717129)) (lf 131405666967751) (lf 1639371844329750628)) (node (node (lf 1171471) (lf 100065759117336) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 1004396186398179364) (lf 31339638579237) (lf 31339638579237)) (lf 102762974726248130400632852) (lf 9224480056519836713138)) (node (node (lf 3556974613) (lf 123157382692916) (lf 3556974613) (lf 3556974613)) (node (lf 1126004372998013082) (lf 7674728317161321299980) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 104576584825608356753915930) (lf 17114718399)) (node (node (lf 10671579275) (lf 105565196386356) (lf 10671579275) (lf 10671579275)) (lf 5302198343) (lf 7315693605) (lf 3211559))) (node (node (node (lf 40133852274697) (lf 3408249) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879669901) (lf 950352989259120652) (lf 11879669901) (lf 11879669901)) (lf 53331750412361) (lf 13503584177088541573198)) (node (node (lf 7600770206283894702214) (lf 102264782405656) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098977826827436180) (lf 1004399485335765034) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 581655) (lf 9150688575524852891828)) (node (node (lf 954862087049461892) (lf 109963645616186) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216705567) (lf 1044931881311469616) (lf 69823216705567) (lf 69823216705567)) (lf 1810525) (lf 136355549806784)) (node (node (lf 8191210140627843104918) (lf 116560447045686) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 99135754527527676485877828) (lf 7449927751) (lf 3424567)))) (node (node (node (node (lf 155655) (lf 3391821) (lf 155655) (lf 155655)) (node (lf 160532187619332) (lf 123158724870216) (lf 160532187619332) (lf 160532187619332)) (lf 13758980235) (lf 16175145189)) (node (node (lf 1138699) (lf 100065222246416) (lf 1138699) (lf 1138699)) (node (lf 1581233) (lf 1004410478573158414) (lf 1581233) (lf 1581233)) (lf 132505178595529) (lf 62129722499121)) (node (node (lf 88520417992841) (lf 105563719991326) (lf 88520417992841) (lf 88520417992841)) (node (lf 1107989974220062870) (lf 1004407182319927344) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 5973385289) (lf 66528306077753)) (node (node (lf 6715326495144419672198) (lf 123158993305676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4362592305) (lf 1843297) (lf 3522833))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 12282290311) (lf 123159530176596) (lf 12282290311) (lf 12282290311)) (lf 8707854109071898132676) (lf 16846266603)) (node (node (lf 1140957189) (lf 109960827043856) (lf 1140957189) (lf 1140957189)) (node (lf 133602945179827) (lf 116009886548010) (lf 133602945179827) (lf 133602945179827)) (lf 8855446076609906966672) (lf 16175145169)) (node (node (lf 1204243) (lf 113260301500446) (lf 1204243) (lf 1204243)) (node (lf 3959840811) (lf 1062972120760156228) (lf 3959840811) (lf 3959840811)) (lf 16711885001) (lf 17114816699)) (node (node (lf 720660063086346376) (lf 1966192) (lf 720660063086346376) (lf 720660063086346376)) (lf 112713432342661) (lf 1594336947366314084) (lf 3408159))) (node (node (node (lf 4765048839) (lf 3457387) (lf 4765048839) (lf 4765048839)) (node (lf 1044931881714614408) (lf 1004399483054063624) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 131405532717199) (lf 15906726093)) (node (node (lf 43432789794827) (lf 131951596797976) (lf 43432789794827) (lf 43432789794827)) (node (lf 7852204085) (lf 1004417077119418404) (lf 7852204085) (lf 7852204085)) (lf 134705007206549) (lf 66528305913909)) (node (node (lf 5704687637) (lf 139650057355316) (lf 5704687637) (lf 5704687637)) (node (lf 483381) (lf 9002758786880050085908) (lf 483381) (lf 483381)) (lf 2056413) (lf 17114800321)) (node (node (lf 172045) (lf 116560312827956) (lf 172045) (lf 172045)) (lf 15503794375) (lf 15906709733) (lf 3162411))) (node (node (node (lf 84122371432583) (lf 3506553) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906201741) (lf 950363984375562252) (lf 15906201741) (lf 15906201741)) (lf 62127843434513) (lf 140203773485263)) (node (node (lf 927828394254614662) (lf 8855355973274968883224) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339772796967) (lf 950363986388828202) (lf 31339772796967) (lf 31339772796967)) (lf 1827033) (lf 8121147447)) (node (node (lf 1677910023) (lf 1523770) (lf 1677910023) (lf 1677910023)) (node (lf 140200686117051) (lf 104464342564920) (lf 140200686117051) (lf 140200686117051)) (lf 6241820749) (lf 3293443)) (node (node (lf 88521357598865) (lf 109963645616186) (lf 88521357598865) (lf 88521357598865)) (lf 114912455614601) (lf 16577798375) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 1482917) (lf 8265069198701746569292) (lf 1482917) (lf 1482917)) (lf 1679437) (lf 16712081641)) (node (node (lf 5033517067) (lf 116557896908816) (lf 5033517067) (lf 5033517067)) (node (lf 16174817457) (lf 1071979316391034894) (lf 16174817457) (lf 16174817457)) (lf 132505178579145) (lf 13577312604388730732592)) (node (node (lf 88520417976457) (lf 1294366) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558553) (lf 1044957720908464176) (lf 35737953558553) (lf 35737953558553)) (lf 8120967257) (lf 13872496543862660726840)) (node (node (lf 10330428896601853558792) (lf 123159127523406) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115691323553) (lf 1585320401457348688) (lf 3522835))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 139653010145376) (lf 11879637157) (lf 11879637157)) (lf 8707854107422429315212) (lf 16040943819)) (node (node (lf 9731940491) (lf 123154966773776) (lf 9731940491) (lf 9731940491)) (node (lf 133603213631667) (lf 14966587448) (lf 133603213631667) (lf 133603213631667)) (lf 679955) (lf 7852679219)) (node (node (lf 82814444134824463330082835) (lf 9372062969021915398174) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 32439015923739) (lf 1062977070374420584) (lf 32439015923739) (lf 32439015923739)) (lf 761931) (lf 2089087)) (node (node (lf 972865490711134344) (lf 6863008549512073887796) (lf 972865490711134344) (lf 972865490711134344)) (lf 117111747289221) (lf 1925351) (lf 3522847))) (node (node (node (lf 13355786375) (lf 3162479) (lf 13355786375) (lf 13355786375)) (node (lf 163831125205002) (lf 1044957718224109576) (lf 163831125205002) (lf 163831125205002)) (lf 8781650092566125297806) (lf 15906676941)) (node (node (lf 87420906365067) (lf 7084360455804573614104) (lf 87420906365067) (lf 87420906365067)) (node (lf 7852171285) (lf 950352991003951142) (lf 7852171285) (lf 7852171285)) (lf 9003002018649834406036) (lf 134706483601589)) (node (node (lf 99516071190661) (lf 113261912113206) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738356244535) (lf 9002866873271107174420) (lf 35738356244535) (lf 35738356244535)) (lf 1826971) (lf 16712081633)) (node (node (lf 10551960982613777399830) (lf 136351522422836) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1035941177416278150) (lf 16443613413) (lf 3178801))) (node (node (node (lf 110511187370119) (lf 3416479) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906152589) (lf 1044957718492545036) (lf 15906152589) (lf 15906152589)) (lf 62128917192781) (lf 1080995317913796814)) (node (node (lf 26939175854089) (lf 113259898847256) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104703966975552176150) (lf 950373881993625642) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1728711) (lf 16712130803)) (node (node (lf 2080563207) (lf 123158187999296) (lf 2080563207) (lf 2080563207)) (node (lf 105015911309471) (lf 936853186835775550) (lf 105015911309471) (lf 105015911309471)) (lf 15101305037) (lf 3178761)) (node (node (lf 123705863954577) (lf 123157785346106) (lf 123705863954577) (lf 123705863954577)) (lf 128106595131529) (lf 16040911015) (lf 3408193)))) (node (node (node (node (lf 80273610948740) (lf 3391829) (lf 80273610948740) (lf 80273610948740)) (node (lf 15369412773) (lf 136353133035596) (lf 15369412773) (lf 15369412773)) (lf 59928551661581) (lf 1925227)) (node (node (lf 10403045515) (lf 6715425569931664982032) (lf 10403045515) (lf 10403045515)) (node (lf 132504104607889) (lf 1004399483859370004) (lf 132504104607889) (lf 132504104607889)) (lf 132505178579089) (lf 16175194345)) (node (node (lf 114910844559501) (lf 6863008537417445982238) (lf 114910844559501) (lf 114910844559501)) (node (lf 66524279119897) (lf 1004410480989077554) (lf 66524279119897) (lf 66524279119897)) (lf 8120901657) (lf 16712114409)) (node (node (lf 10330573028832560971784) (lf 139651802185806) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 106115624206496) (lf 15101272225) (lf 3473689))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 15637815463) (lf 1004379691844468744) (lf 15637815463) (lf 15637815463)) (lf 100949364644900102929465414) (lf 9224444023324234301610)) (node (node (lf 112709673787525) (lf 86871619387416) (lf 112709673787525) (lf 112709673787525)) (node (lf 1089973376486105234) (lf 129757338665068) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 1744981) (lf 16846332147)) (node (node (lf 12013723795) (lf 105565196386356) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 1099008066416705644) (lf 102816351084699) (lf 102816351084699)) (lf 1007699) (lf 14093884494345342271550)) (node (node (lf 483355) (lf 100067638165556) (lf 483355) (lf 483355)) (lf 1026932878649892996) (lf 1876069) (lf 3260709))) (node (node (node (lf 11208417415) (lf 3506545) (lf 11208417415) (lf 11208417415)) (node (lf 12550758539) (lf 1004380791624548364) (lf 12550758539) (lf 12550758539)) (lf 44535523156041) (lf 69826572574799)) (node (node (lf 113810124972175) (lf 8264961083723387158552) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702322458773) (lf 1004417077253636134) (lf 134702322458773) (lf 134702322458773)) (lf 974937) (lf 134705544077493)) (node (node (lf 810731505810817156) (lf 136351656640566) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823350956087) (lf 93469226237994) (lf 69823350956087) (lf 69823350956087)) (lf 2056395) (lf 139654621692128)) (node (node (lf 88521357615247) (lf 9371783759039157452854) (lf 88521357615247) (lf 88521357615247)) (lf 57729796874309) (lf 15369543845) (lf 3162419))) (node (node (node (lf 110510650499205) (lf 3441023) (lf 110510650499205) (lf 110510650499205)) (node (lf 129754184630412) (lf 116009215311886) (lf 129754184630412) (lf 129754184630412)) (lf 53331750363153) (lf 1974385)) (node (node (lf 44533509398541) (lf 9150593950447406153752) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015642841239) (lf 1062965521945559082) (lf 105015642841239) (lf 105015642841239)) (lf 2023647) (lf 17114783987)) (node (node (lf 10671562903) (lf 112163608428616) (lf 10671562903) (lf 10671562903)) (node (lf 864796144299327646) (lf 1098968476816965668) (lf 864796144299327646) (lf 864796144299327646)) (lf 794719) (lf 3195149)) (node (node (lf 123708011454617) (lf 9150485886046581620800) (lf 123708011454617) (lf 123708011454617)) (lf 8560226109437932765320) (lf 66528037642343) (lf 3195205))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 90117) (lf 90117)) (node (lf 1008911880453079184) (lf 112163608428616) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 7181295691) (lf 16175145191)) (node (node (lf 13490069641) (lf 83572547584016) (lf 13490069641) (lf 13490069641)) (node (lf 167130062790672) (lf 1004399483456716814) (lf 167130062790672) (lf 167130062790672)) (lf 132505178595533) (lf 62129856716849)) (node (node (lf 88520417992845) (lf 98966650126366) (lf 88520417992845) (lf 88520417992845)) (node (lf 1107989974220161190) (lf 1099000916034355242) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 9076798002143725928598) (lf 9372063017957968363702)) (node (node (lf 10671546503) (lf 136352864600136) (lf 10671546503) (lf 10671546503)) (lf 1144019321196298398) (lf 1827023) (lf 3293455))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 161635054829607) (lf 136353267253326) (lf 161635054829607) (lf 161635054829607)) (lf 114912724033677) (lf 7449960491)) (node (node (lf 7453250302387237781643) (lf 100065222246416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357093109778) (lf 1044957719029415956) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 8855446076609906966728) (lf 16175177961)) (node (node (lf 7674638247921714299016) (lf 9371783745845017919518) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4228341811) (lf 127558314950712) (lf 4228341811) (lf 4228341811)) (lf 15101272265) (lf 8523833403)) (node (node (lf 119307817394325) (lf 1835104) (lf 119307817394325) (lf 119307817394325)) (lf 11953940565910847266820) (lf 942181) (lf 3440925))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 15637815433) (lf 1004393985495842824) (lf 15637815433) (lf 15637815433)) (lf 131405666967695) (lf 13429734148749317144652)) (node (node (lf 17043571204107) (lf 102264782405656) (lf 17043571204107) (lf 17043571204107)) (node (lf 7852171315) (lf 1004399484933111844) (lf 7852171315) (lf 7852171315)) (lf 134705007239381) (lf 2007157)) (node (node (lf 5704458261) (lf 131953475846196) (lf 5704458261) (lf 5704458261)) (node (lf 1126002723126591642) (lf 87970862792724) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1827037) (lf 9408965512754617893054)) (node (node (lf 12550660251) (lf 109963242962996) (lf 12550660251) (lf 12550660251)) (lf 4899528711) (lf 7852564549) (lf 3227943))) (node (node (node (lf 9739988966106397196292) (lf 3424633) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15906250923) (lf 1004396184787566604) (lf 15906250923) (lf 15906250923)) (lf 44535523123217) (lf 140203907735787)) (node (node (lf 927820697673220230) (lf 9150485864056349065240) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134152566636692) (lf 950357389318963242) (lf 134152566636692) (lf 134152566636692)) (lf 974871) (lf 1103514964915290292)) (node (node (lf 954862087250813060) (lf 113262180548666) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823216672799) (lf 1062946279820984368) (lf 69823216672799) (lf 69823216672799)) (lf 6510321749) (lf 3162371)) (node (node (lf 8191210140627843104910) (lf 123157516910646) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 99135164195684672269221896) (lf 7449927719) (lf 3506487)))) (node (node (node (node (lf 1161938600137375748) (lf 3440973) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 160535408967717) (lf 131954818023496) (lf 160535408967717) (lf 160535408967717)) (lf 15772278987) (lf 16712016101)) (node (node (lf 1006739467) (lf 102264245534736) (lf 1006739467) (lf 1006739467)) (node (lf 1450129) (lf 1004417075643023374) (lf 1450129) (lf 1450129)) (lf 114912858284177) (lf 62129454063665)) (node (node (lf 97317584773263) (lf 113260301500446) (lf 97317584773263) (lf 97317584773263)) (node (lf 9076653868811560468630) (lf 950367285326413872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8120901717) (lf 13872496543863466164312)) (node (node (lf 1253401) (lf 131955086458956) (lf 1253401) (lf 1253401)) (lf 35738356228145) (lf 12986944728738600517712) (lf 3358995))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 139652204838996) (lf 15503646887) (lf 15503646887)) (lf 8117504253868195217548) (lf 15906726091)) (node (node (lf 5167521805) (lf 112159850332176) (lf 5167521805) (lf 5167521805)) (node (lf 102816485367955) (lf 122607358967856) (lf 102816485367955) (lf 102816485367955)) (lf 8855446076609906933904) (lf 16175145137)) (node (node (lf 3422724115) (lf 123155906297886) (lf 3422724115) (lf 3422724115)) (node (lf 8254873643) (lf 1099000917779185732) (lf 8254873643) (lf 8254873643)) (lf 14564270233) (lf 16846315707)) (node (node (lf 7969714099905612644488) (lf 2031736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 125908377215173) (lf 1892581) (lf 3440927))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 127554490237064) (lf 122604673761288) (lf 127554490237064) (lf 127554490237064)) (lf 131405532684431) (lf 132507057823949)) (node (node (lf 43432789794823) (lf 136349643374616) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339638464533) (lf 1044957720103157796) (lf 31339638464533) (lf 31339638464533)) (lf 134704470204565) (lf 13724918087124272316468)) (node (node (lf 99516071190675) (lf 102266795671606) (lf 99516071190675) (lf 99516071190675)) (node (lf 532533) (lf 9002812830075578630164) (lf 532533) (lf 532533)) (lf 1810587) (lf 17114734817)) (node (node (lf 1279072873453092876) (lf 123157382692916) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 13490512007) (lf 16443580645) (lf 3195179))) (node (node (node (lf 9731907719) (lf 3539321) (lf 9731907719) (lf 9731907719)) (node (lf 11879620749) (lf 1004407179904008204) (lf 11879620749) (lf 11879620749)) (lf 53331750395977) (lf 140203773452495)) (node (node (lf 1187857) (lf 9150503878454858579992) (lf 1187857) (lf 1187857)) (node (lf 34638441930791) (lf 1004407181917274154) (lf 34638441930791) (lf 34638441930791)) (lf 1777863) (lf 8523800691)) (node (node (lf 3691192343) (lf 139650460008506) (lf 3691192343) (lf 3691192343)) (node (lf 106115691372703) (lf 107762877497400) (lf 106115691372703) (lf 106115691372703)) (lf 761941) (lf 3350935)) (node (node (lf 106113677910169) (lf 112162668904506) (lf 106113677910169) (lf 106113677910169)) (lf 128106595147913) (lf 15638257863) (lf 3309885)))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1138823) (lf 1138823)) (node (lf 1351813) (lf 8855365009061525962828) (lf 1351813) (lf 1351813)) (lf 42336231399437) (lf 16175145161)) (node (node (lf 9597722763) (lf 131951059927056) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 950352989795991572) (lf 16174686353) (lf 16174686353)) (lf 114912724066449) (lf 132507192107241)) (node (node (lf 114908697043081) (lf 139648580960286) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524816023607) (lf 1062972119417978928) (lf 66524816023607) (lf 66524816023607)) (lf 6510288921) (lf 13872496542763149099064)) (node (node (lf 10330573011789929414664) (lf 131955220676686) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12953575601) (lf 1585320401457315920) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 136355548954736) (lf 11208532105) (lf 11208532105)) (lf 8707854109071898083468) (lf 16040943787)) (node (node (lf 112709673787531) (lf 131951059927056) (lf 112709673787531) (lf 112709673787531)) (node (lf 133603213598867) (lf 122608298491966) (lf 133603213598867) (lf 133603213598867)) (lf 1745107) (lf 7986896947)) (node (node (lf 10134659219) (lf 139648580960286) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276715) (lf 1071984269629177960) (lf 105015911276715) (lf 105015911276715)) (lf 1007709) (lf 14093884496544902529118)) (node (node (lf 972865490711117960) (lf 7084369478396991160372) (lf 972865490711117960) (lf 972865490711117960)) (lf 125908377182341) (lf 1990887) (lf 3178789))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 163834346553387) (lf 1062972116733624328) (lf 163834346553387) (lf 163834346553387)) (lf 8781650092566125265038) (lf 1080994218402152652)) (node (node (lf 113809185431691) (lf 8855247886883911794712) (lf 113809185431691) (lf 113809185431691)) (node (lf 99517816152213) (lf 1004396186532397094) (lf 99517816152213) (lf 99517816152213)) (lf 9002984002601856041108) (lf 136905641205973)) (node (node (lf 117108257235077) (lf 116560447045686) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356244511) (lf 9002947938064399990804) (lf 35738356244511) (lf 35738356244511)) (lf 1728715) (lf 16712081601)) (node (node (lf 10551960982613777399822) (lf 139650057355316) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1646665) (lf 15906676933) (lf 3211569))) (node (node (node (lf 13490004103) (lf 3359103) (lf 13490004103) (lf 13490004103)) (node (lf 96768433094796) (lf 1062972117002059788) (lf 96768433094796) (lf 96768433094796)) (lf 53331750395921) (lf 1144046262788374734)) (node (node (lf 44531361898505) (lf 8265096191712208519192) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 1004417077522071594) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2023635) (lf 17114800375)) (node (node (lf 3691241495) (lf 136352327729216) (lf 3691241495) (lf 3691241495)) (node (lf 140200551866551) (lf 1062977066146562152) (lf 140200551866551) (lf 140200551866551)) (lf 14832804045) (lf 3227913)) (node (node (lf 123708011454623) (lf 131953878499386) (lf 123708011454623) (lf 123708011454623)) (lf 128107132035209) (lf 16577781927) (lf 3440961)))) (node (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 139651667968076) (lf 12148056197) (lf 12148056197)) (lf 100344237589254090412032012) (lf 7449976939)) (node (node (lf 11476787339) (lf 98965710602256) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 116008409301012) (lf 1466419) (lf 1466419)) (lf 132506252353737) (lf 132507192074417)) (node (node (lf 114909770817673) (lf 9150404802561591132190) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524816023577) (lf 1071979318806954034) (lf 66524816023577) (lf 66524816023577)) (lf 15101272277) (lf 1121531563521933528)) (node (node (lf 88520954929301) (lf 123159530176596) (lf 88520954929301) (lf 88520954929301)) (lf 1613893) (lf 15101206689) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 15637733513) (lf 1004380791356112904) (lf 15637733513) (lf 15637733513)) (lf 100948774286038799349235726) (lf 1941613)) (node (node (lf 13758505101) (lf 9150296712871999160344) (lf 13758505101) (lf 13758505101)) (node (lf 1089973376620322962) (lf 130856850292846) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 64327135043605) (lf 16443662515)) (node (node (lf 7748434236364146507923) (lf 109963242962996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 630578718380752904) (lf 855786745484361882) (lf 855786745484361882)) (lf 1007691) (lf 115457101795695841518534718)) (node (node (lf 2080595987) (lf 9371765743541136310324) (lf 2080595987) (lf 2080595987)) (lf 1026937276696404100) (lf 7315726437) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3178869) (lf 13356032135) (lf 13356032135)) (node (lf 15772115115) (lf 1004384090159480844) (lf 15772115115) (lf 15772115115)) (lf 53331750412365) (lf 69826438291535)) (node (node (lf 113810124955787) (lf 8855256894083166552088) (lf 113810124955787) (lf 113810124955787)) (node (lf 99517749035156) (lf 1044957720237375526) (lf 99517749035156) (lf 99517749035156)) (lf 729111) (lf 1117027414004498644)) (node (node (lf 954846693886673028) (lf 1490998) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956063) (lf 96767761121328) (lf 69823350956063) (lf 69823350956063)) (lf 1663131) (lf 139654621692096)) (node (node (lf 105014166282383) (lf 109963377180726) (lf 105014166282383) (lf 105014166282383)) (lf 44535120437257) (lf 1892455) (lf 3195187))) (node (node (node (lf 10268778629) (lf 3473791) (lf 10268778629) (lf 10268778629)) (node (lf 129753781928076) (lf 122606285078542) (lf 129753781928076) (lf 129753781928076)) (lf 62127843385361) (lf 62129856946281)) (node (node (lf 44533509398537) (lf 123155503644696) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802505322675) (lf 1062972119015325738) (lf 135802505322675) (lf 135802505322675)) (lf 1826967) (lf 16577880247)) (node (node (lf 10268893319) (lf 113263120072776) (lf 10268893319) (lf 10268893319)) (node (lf 1144019871287689398) (lf 7674701308757696561188) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 778319) (lf 3244301)) (node (node (lf 123708011454609) (lf 112163071557696) (lf 123708011454609) (lf 123708011454609)) (lf 8560262138234951729288) (lf 66528037642313) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 1008911880453030032) (lf 8265069196502723313736) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 13893214411) (lf 16712016103)) (node (node (lf 13490135177) (lf 86871082516496) (lf 13490135177) (lf 13490135177)) (node (lf 167133284139057) (lf 122605076414478) (lf 167133284139057) (lf 167133284139057)) (lf 114912858316945) (lf 62129722695761)) (node (node (lf 97316511015053) (lf 100066161770526) (lf 97316511015053) (lf 97316511015053)) (node (lf 1107989974220161174) (lf 1004400585250062384) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1777753) (lf 2039929)) (node (node (lf 12282224791) (lf 1638472) (lf 12282224791) (lf 12282224791)) (lf 1581121) (lf 2089183) (lf 3375377))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 161635054706694) (lf 139651802185806) (lf 161635054706694) (lf 161635054706694)) (lf 130306155323533) (lf 109412288176133265261412394)) (node (node (lf 1155085) (lf 9150422809263519252496) (lf 1155085) (lf 1155085)) (node (lf 102816619602099) (lf 1062972117538930708) (lf 102816619602099) (lf 102816619602099)) (lf 8265082710607389065360) (lf 132507057856721)) (node (node (lf 7674638256168252850312) (lf 109961766567966) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341803) (lf 130856849883192) (lf 4228341803) (lf 4228341803)) (lf 16711950553) (lf 17114816755)) (node (node (lf 119307280490633) (lf 139653010145376) (lf 119307280490633) (lf 119307280490633)) (lf 11953940565911115702276) (lf 876647) (lf 3522845))) (node (node (node (lf 2617319431) (lf 3228009) (lf 2617319431) (lf 2617319431)) (node (lf 96768164659336) (lf 950352988990685192) (lf 96768164659336) (lf 96768164659336)) (lf 131405532717255) (lf 132507057873101)) (node (node (lf 17043571204103) (lf 105563317338136) (lf 17043571204103) (lf 17043571204103)) (node (lf 3825639461) (lf 122606552809508) (lf 3825639461) (lf 3825639461)) (lf 121510599237781) (lf 66528306159701)) (node (node (lf 46732801155093) (lf 136351522422836) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227823600260169882) (lf 738671706507608084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1810643) (lf 17114800369)) (node (node (lf 12550627475) (lf 112162266251316) (lf 12550627475) (lf 12550627475)) (lf 12027736546106405347334) (lf 7852564517) (lf 3309863))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11476967565) (lf 1004399483322499084) (lf 11476967565) (lf 11476967565)) (lf 62128917192783) (lf 140203907735783)) (node (node (lf 927828394321764490) (lf 109961363914776) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1499191) (lf 116009885696042) (lf 1499191) (lf 1499191)) (lf 103367511432038938879508502) (lf 1117027413064843444)) (node (node (lf 1237015) (lf 116560715481146) (lf 1237015) (lf 1237015)) (node (lf 106115691405495) (lf 1071953479075741744) (lf 106115691405495) (lf 106115691405495)) (lf 6510321741) (lf 3227907)) (node (node (lf 8191210140627843072142) (lf 136351656640566) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 99135754527527676485877768) (lf 6912794663) (lf 3277113)))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 1106053) (lf 1106053)) (node (lf 160535408844804) (lf 136352864600136) (lf 160535408844804) (lf 160535408844804)) (lf 13893197963) (lf 15638241481)) (node (node (lf 2885804043) (lf 109960827043856) (lf 2885804043) (lf 2885804043)) (node (lf 1974449) (lf 1044957718626762766) (lf 1974449) (lf 1974449)) (lf 123709085573265) (lf 13577312605488510992464)) (node (node (lf 114909770817679) (lf 123155906297886) (lf 114909770817679) (lf 114909770817679)) (node (lf 31339772813337) (lf 1004410480854859824) (lf 31339772813337) (lf 31339772813337)) (lf 5973385241) (lf 13872496543863466164280)) (node (node (lf 31337759301641) (lf 1671244) (lf 31337759301641) (lf 31337759301641)) (lf 4362543153) (lf 12986944728738600517712) (lf 3391763))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 15503515783) (lf 131956428636256) (lf 15503515783) (lf 15503515783)) (lf 8707800064226900869260) (lf 15906726059)) (node (node (lf 5167489029) (lf 113259361976336) (lf 5167489029) (lf 5167489029)) (node (lf 133603213615283) (lf 122607493185586) (lf 133603213615283) (lf 133603213615283)) (lf 8855446076609772716176) (lf 16174948529)) (node (node (lf 3422740499) (lf 131951999451166) (lf 3422740499) (lf 3422740499)) (node (lf 34638576115755) (lf 1062972121565462608) (lf 34638576115755) (lf 34638576115755)) (lf 16711884953) (lf 16846250171)) (node (node (lf 972865490711134356) (lf 139654620758136) (lf 972865490711134356) (lf 972865490711134356)) (lf 117111478853765) (lf 1925349) (lf 3473695))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 127555161342088) (lf 1004407179635572744) (lf 127555161342088) (lf 127555161342088)) (lf 8781650092566125297862) (lf 16175177957)) (node (node (lf 9961376916589078724614) (lf 1245208) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3557072917) (lf 1062972118612672548) (lf 3557072917) (lf 3557072917)) (lf 9003002018649834406084) (lf 136905641320661)) (node (node (lf 117108257235091) (lf 105565330604086) (lf 117108257235091) (lf 117108257235091)) (node (lf 173727132631092) (lf 936830091722686484) (lf 173727132631092) (lf 173727132631092)) (lf 1827019) (lf 17114734785)) (node (node (lf 1302559) (lf 9150666023434607001652) (lf 1302559) (lf 1302559)) (lf 15503843527) (lf 15638241477) (lf 3244331))) (node (node (node (lf 110510650499207) (lf 3187075) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906250917) (lf 1004410478438940684) (lf 15906250917) (lf 15906250917)) (lf 62127843418185) (lf 9372026984762366017742)) (node (node (lf 9346855575561) (lf 112160387203096) (lf 9346855575561) (lf 9346855575561)) (node (lf 65425170178103) (lf 950367284923760682) (lf 65425170178103) (lf 65425170178103)) (lf 2023641) (lf 8523800679)) (node (node (lf 2080563219) (lf 109964048269376) (lf 2080563219) (lf 2080563219)) (node (lf 140200686117047) (lf 114359947362360) (lf 140200686117047) (lf 140200686117047)) (lf 761933) (lf 3514795)) (node (node (lf 123705863954585) (lf 113262180548666) (lf 123705863954585) (lf 123705863954585)) (lf 128107132035269) (lf 15638257831) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 1204359) (lf 1204359)) (node (lf 1876133) (lf 113263388508236) (lf 1876133) (lf 1876133)) (lf 59928820162629) (lf 16712016073)) (node (node (lf 10403029131) (lf 1179664) (lf 10403029131) (lf 10403029131)) (node (lf 12953460881) (lf 1004396185324437524) (lf 12953460881) (lf 12953460881)) (lf 132506252353741) (lf 16175194349)) (node (node (lf 97317584773261) (lf 6715425577628246376478) (lf 97317584773261) (lf 97317584773261)) (node (lf 66524279136281) (lf 1071979318672736304) (lf 66524279136281) (lf 66524279136281)) (lf 8120901705) (lf 136905775554793)) (node (node (lf 10330573028832560988180) (lf 136353267253326) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12953575585) (lf 15101305041) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 15637733541) (lf 139654083887216) (lf 15637733541) (lf 15637733541)) (lf 1695823) (lf 16846250155)) (node (node (lf 13758472331) (lf 136349106503696) (lf 13758472331) (lf 13758472331)) (node (lf 837769598330101906) (lf 122608701145156) (lf 837769598330101906) (lf 837769598330101906)) (lf 1990867) (lf 8255332403)) (node (node (lf 10403094675) (lf 100067638165556) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 1099005867393450088) (lf 105015911211163) (lf 105015911211163)) (lf 761883) (lf 14093884496544902398014)) (node (node (lf 1269787) (lf 7600878312461798129716) (lf 1269787) (lf 1269787)) (lf 1026937276964864197) (lf 1990891) (lf 3195173))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 163834346430474) (lf 1071979315988381704) (lf 163834346430474) (lf 163834346430474)) (lf 8781650092016033906830) (lf 1957999)) (node (node (lf 87420906365063) (lf 98966247473176) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573477) (lf 1004399485067329574) (lf 134702322573477) (lf 134702322573477)) (lf 9003002017000365523092) (lf 136905641205941)) (node (node (lf 117110136316053) (lf 123157516910646) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823350956091) (lf 90170691354660) (lf 69823350956091) (lf 69823350956091)) (lf 2056403) (lf 16711950529)) (node (node (lf 10551960982613777367054) (lf 7084387493895012302902) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 57729259987013) (lf 16443547845) (lf 3244337))) (node (node (node (lf 84122371432581) (lf 3383707) (lf 84122371432581) (lf 84122371432581)) (node (lf 129754184630436) (lf 1071979316256817164) (lf 129754184630436) (lf 129754184630436)) (lf 62127843418129) (lf 1144046262788341966)) (node (node (lf 44533509398543) (lf 9150539907251877609496) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730988573316399126) (lf 1044951123436044330) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1728663) (lf 16712130791)) (node (node (lf 3691175943) (lf 1572928) (lf 3691175943) (lf 3691175943)) (node (lf 140200551866527) (lf 1071984265401319528) (lf 140200551866527) (lf 140200551866527)) (lf 123160135106764) (lf 3293449)) (node (node (lf 106113677861009) (lf 136351925076026) (lf 106113677861009) (lf 106113677861009)) (lf 8560262142083443769540) (lf 15503777959) (lf 3506497)))) (node (node (node (node (lf 872488965) (lf 3473749) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 8855446074954330406990) (lf 15369412773) (lf 15369412773)) (lf 100344827939109294114947084) (lf 7315742763)) (node (node (lf 13624270987) (lf 6863008529720864587792) (lf 13624270987) (lf 13624270987)) (node (lf 32439284441139) (lf 950363984912433172) (lf 32439284441139) (lf 32439284441139)) (lf 123709085524113) (lf 16175194321)) (node (node (lf 114910844559497) (lf 100066161770526) (lf 114910844559497) (lf 114910844559497)) (node (lf 11511056563710617616408) (lf 122608297689144) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 14564368585) (lf 2056315)) (node (node (lf 84122774184073) (lf 1736788) (lf 84122774184073) (lf 84122774184073)) (lf 46734412161093) (lf 8302034753247350751392) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3195235) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 1004384089891045384) (lf 11879620745) (lf 11879620745)) (lf 100949364644900102929465358) (lf 62129722712141)) (node (node (lf 13758472325) (lf 86871619387416) (lf 13758472325) (lf 13758472325)) (node (lf 1482805) (lf 1004393987374891044) (lf 1482805) (lf 1482805)) (lf 102762974726248130400632900) (lf 16577880243)) (node (node (lf 1220629) (lf 113261777895476) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078634) (lf 792708304966385672) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 614427) (lf 17114816703)) (node (node (lf 3959676955) (lf 8855274923874838855732) (lf 3959676955) (lf 3959676955)) (lf 1026937276964839556) (lf 7047258149) (lf 3326245))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 129205167022219) (lf 1004392886252634124) (lf 129205167022219) (lf 129205167022219)) (lf 62127843434573) (lf 13503584177088541573222)) (node (node (lf 113810124955783) (lf 100065759117336) (lf 113810124955783) (lf 113810124955783)) (node (lf 134152566751396) (lf 1071979318001647654) (lf 134152566751396) (lf 134152566751396)) (lf 778263) (lf 1117027414004498612)) (node (node (lf 954862087250813074) (lf 139650191573046) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638576148511) (lf 855780696961564720) (lf 34638576148511) (lf 34638576148511)) (lf 2056347) (lf 139654621561024)) (node (node (lf 105014032031887) (lf 112162400469046) (lf 105014032031887) (lf 105014032031887)) (lf 57729259970569) (lf 7449944167) (lf 3227955))) (node (node (node (lf 13490004101) (lf 3506559) (lf 13490004101) (lf 13490004101)) (node (lf 129754184581260) (lf 1004392886386851854) (lf 129754184581260) (lf 129754184581260)) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 10035389090457605750796) (lf 131951596797976) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015642742935) (lf 1071972721200316458) (lf 105015642742935) (lf 105015642742935)) (lf 2023623) (lf 17114783975)) (node (node (lf 12282175639) (lf 116561655005256) (lf 12282175639) (lf 12282175639)) (lf 9371810785588751548574) (lf 1040479) (lf 3293453)) (node (node (lf 864779649745617040) (lf 113262583201856) (lf 864779649745617040) (lf 864779649745617040)) (lf 8560262142083443769480) (lf 13282196226605860044900) (lf 3293509))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 8855365006862502707272) (lf 1351717) (lf 1351717)) (lf 15772262603) (lf 15638257865)) (node (node (lf 7379382255801213173892) (lf 86871082516496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 167133284016144) (lf 1004407180038225934) (lf 167133284016144) (lf 167133284016144)) (lf 123709085573321) (lf 62129722695729)) (node (node (lf 114908697059469) (lf 102265185058846) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107986125593821334) (lf 122607358115888) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6510288981) (lf 66528440393785)) (node (node (lf 12282159239) (lf 113263388508236) (lf 12282159239) (lf 12282159239)) (lf 4362592313) (lf 1826975) (lf 3457297))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 1324114369164140550) (lf 9150593983432754987092) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 130305886822541) (lf 16040960235)) (node (node (lf 5167489035) (lf 102264245534736) (lf 5167489035) (lf 5167489035)) (node (lf 100617462112403) (lf 122606553661476) (lf 100617462112403) (lf 100617462112403)) (lf 8855378520966094717072) (lf 16175177937)) (node (node (lf 7674638256168252833928) (lf 112160789856286) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8254906427) (lf 1071979319612260414) (lf 8254906427) (lf 8254906427)) (lf 15101272217) (lf 17114816747)) (node (node (lf 119307817394313) (lf 136355548954736) (lf 119307817394313) (lf 119307817394313)) (lf 117111747322053) (lf 942183) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (node (lf 127555161342116) (lf 1004396184519131144) (lf 127555161342116) (lf 127555161342116)) (lf 113813078204559) (lf 16175177963)) (node (node (lf 43432789811215) (lf 123155503644696) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639445) (lf 1004407181514620964) (lf 3825639445) (lf 3825639445)) (lf 134704738771141) (lf 66528306045013)) (node (node (lf 5704425477) (lf 1474612) (lf 5704425477) (lf 5704425477)) (node (lf 532539) (lf 9002749779680795328532) (lf 532539) (lf 532539)) (lf 1810635) (lf 17114800353)) (node (node (lf 12550627467) (lf 113261777895476) (lf 12550627467) (lf 12550627467)) (lf 13893181639) (lf 6778560549) (lf 3326247))) (node (node (node (lf 9740205143286557491204) (lf 3473785) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15906201765) (lf 122604942196748) (lf 15906201765) (lf 15906201765)) (lf 53331750412305) (lf 132507192058063)) (node (node (lf 927828394321764486) (lf 7600977376260437671960) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 34638441930803) (lf 122606955462698) (lf 34638441930803) (lf 34638441930803)) (lf 1777875) (lf 8523817079)) (node (node (lf 2080579607) (lf 123157785346106) (lf 2080579607) (lf 2080579607)) (node (lf 106115691405471) (lf 97867272749106) (lf 106115691405471) (lf 106115691405471)) (lf 794717) (lf 3252619)) (node (node (lf 8191210140077751713934) (lf 139650191573046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 99135754527527676485861384) (lf 16040927463) (lf 3244349)))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1138821) (lf 1138821)) (node (lf 1315106070263537668) (lf 139651399532616) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 1053955576194228362) (lf 136905372803273)) (node (node (lf 2885902347) (lf 113259361976336) (lf 2885902347) (lf 2885902347)) (node (lf 12953460881) (lf 1062972117136277518) (lf 12953460881) (lf 12953460881)) (lf 123709085556937) (lf 13577312605488242360368)) (node (node (lf 114910844559503) (lf 136350046027806) (lf 114910844559503) (lf 114910844559503)) (node (lf 66524279136309) (lf 1004417077924724784) (lf 66524279136309) (lf 66524279136309)) (lf 6510288969) (lf 13872496543863466033208)) (node (node (lf 31337759285257) (lf 116562057658446) (lf 31337759285257) (lf 31337759285257)) (lf 1441187619047669808) (lf 1585320401457348696) (lf 3424531))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 126456052375686) (lf 136354475212896) (lf 126456052375686) (lf 126456052375686)) (lf 8707854109071898132620) (lf 16846282987)) (node (node (lf 9887797105876965343236) (lf 116557896908816) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102816619585683) (lf 10738098232) (lf 102816619585683) (lf 102816619585683)) (lf 696403) (lf 8892402629997261095088)) (node (node (lf 3422773267) (lf 136350046027806) (lf 3422773267) (lf 3422773267)) (node (lf 67624193450035) (lf 1071979320820219984) (lf 67624193450035) (lf 67624193450035)) (lf 9150593986187708924056) (lf 1144052310303654074)) (node (node (lf 972861642219094152) (lf 2080894) (lf 972861642219094152) (lf 972861642219094152)) (lf 125908377247941) (lf 1990885) (lf 3490079))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 127555161325704) (lf 1004417075240370184) (lf 127555161325704) (lf 127555161325704)) (lf 8191291231262545068174) (lf 16175177933)) (node (node (lf 9961593089371192508422) (lf 139648178307096) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7852171301) (lf 1071979317867429924) (lf 7852171301) (lf 7852171301)) (lf 8117540287063797563540) (lf 136905641320629)) (node (node (lf 117110136283283) (lf 109963377180726) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 1098959680723943444) (lf 1564735) (lf 1564735)) (lf 2056415) (lf 17114603713)) (node (node (lf 10551960965571011592206) (lf 131953475846196) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 13893165191) (lf 15638241445) (lf 3309867))) (node (node (node (lf 10268778631) (lf 3219847) (lf 10268778631) (lf 10268778631)) (node (lf 15906250893) (lf 1004417075508805644) (lf 15906250893) (lf 15906250893)) (lf 44535388905489) (lf 1144046262788374758)) (node (node (lf 26939175854093) (lf 8855364980474223640600) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 1004410480452206634) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1777815) (lf 8523800631)) (node (node (lf 3691175955) (lf 116561118134336) (lf 3691175955) (lf 3691175955)) (node (lf 140200686117023) (lf 127554087092280) (lf 140200686117023) (lf 140200686117023)) (lf 15101305045) (lf 3547567)) (node (node (lf 106113677910161) (lf 116560715481146) (lf 106113677910161) (lf 106113677910161)) (lf 114912455598217) (lf 16040911047) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 12148056197) (lf 123158993305676) (lf 12148056197) (lf 12148056197)) (lf 59928820162573) (lf 9150666052579048063176)) (node (node (lf 11476770955) (lf 139647641436176) (lf 11476770955) (lf 11476770955)) (node (lf 16174817457) (lf 950356288330924052) (lf 16174817457) (lf 16174817457)) (lf 123709085556881) (lf 132507192107217)) (node (node (lf 114909770817677) (lf 98966650126366) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953542169) (lf 1099000916437008432) (lf 35737953542169) (lf 35737953542169)) (lf 5973286937) (lf 16712130793)) (node (node (lf 10330573028832560988168) (lf 1687630) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12953460897) (lf 15101304993) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 139654620758136) (lf 11879637129) (lf 11879637129)) (lf 61028331806735) (lf 15772246187)) (node (node (lf 9731940485) (lf 139647641436176) (lf 9731940485) (lf 9731940485)) (node (lf 1089971177462849682) (lf 122609506451536) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1728659) (lf 16577896691)) (node (node (lf 12013707411) (lf 102266661453876) (lf 12013707411) (lf 12013707411)) (node (lf 138001528610987) (lf 1071986468652433516) (lf 138001528610987) (lf 138001528610987)) (lf 680011) (lf 14093884496544365527102)) (node (node (lf 253979) (lf 8855256909476329340980) (lf 253979) (lf 253979)) (lf 954875284611965060) (lf 133056612319460) (lf 3227941))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966965346314) (lf 1099000913752653832) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 1712209) (lf 62129856929871)) (node (node (lf 113809185431687) (lf 7600878297068635340824) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702322573461) (lf 1004410480183771174) (lf 134702322573461) (lf 134702322573461)) (lf 729159) (lf 136905641074869)) (node (node (lf 117110136283269) (lf 131953610063926) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356211743) (lf 855774099891798052) (lf 35738356211743) (lf 35738356211743)) (lf 1728667) (lf 16175079617)) (node (node (lf 86441664369572064459407374) (lf 102266795671606) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 40136939708425) (lf 16443547813) (lf 3309873))) (node (node (node (lf 9731907717) (lf 3408255) (lf 9731907717) (lf 9731907717)) (node (lf 1062946280492531852) (lf 1099000914021089292) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 62128917192777) (lf 1144045712696983758)) (node (node (lf 26939175837705) (lf 116558433779736) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015642841255) (lf 1044957720505810986) (lf 105015642841255) (lf 105015642841255)) (lf 1827015) (lf 16712130743)) (node (node (lf 10268893331) (lf 139650862661696) (lf 10268893331) (lf 10268893331)) (node (lf 140200551833759) (lf 1071986464424575084) (lf 140200551833759) (lf 140200551833759)) (lf 1826911) (lf 3178765)) (node (node (lf 123705863905425) (lf 139650460008506) (lf 123705863905425) (lf 123705863905425)) (lf 7969930299079227113608) (lf 1908841) (lf 3547567)))) (node (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 123159127523406) (lf 1368103) (lf 1368103)) (lf 130305886871749) (lf 8255299691)) (node (node (lf 11476885643) (lf 7379517363785671557136) (lf 11476885643) (lf 11476885643)) (node (lf 11289668611578937106450) (lf 1004410478975811604) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 132505178546321) (lf 16175194289)) (node (node (lf 114910844690577) (lf 9371765731446508404766) (lf 114910844690577) (lf 114910844690577)) (node (lf 11511308769138242404404) (lf 122608700391480) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 16711885013) (lf 8523833459)) (node (node (lf 88520954929289) (lf 139652204838996) (lf 88520954929289) (lf 88520954929289)) (lf 55531042086981) (lf 843877) (lf 3375389))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637815461) (lf 122606285029384) (lf 15637815461) (lf 15637815461)) (lf 100949364644900102929432590) (lf 62129722662989)) (node (node (lf 918813498284261508) (lf 98966247473176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3825639475) (lf 950352990869733412) (lf 3825639475) (lf 3825639475)) (lf 102762089264516544363790356) (lf 16846315699)) (node (node (lf 1677893651) (lf 116560312827956) (lf 1677893651) (lf 1677893651)) (node (lf 1126004372998078618) (lf 87970325921804) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1007643) (lf 17114783935)) (node (node (lf 10671579283) (lf 102266661453876) (lf 10671579283) (lf 10671579283)) (lf 1630279) (lf 7315693637) (lf 3162407))) (node (node (node (lf 40133852209157) (lf 3375481) (lf 40133852209157) (lf 40133852209157)) (node (lf 128655344099466) (lf 1004393985764278284) (lf 128655344099466) (lf 128655344099466)) (lf 44535523155985) (lf 13503521126143666995278)) (node (node (lf 711647915559436422) (lf 7527109335172172431384) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134152566751380) (lf 950356289807319082) (lf 134152566751380) (lf 134152566751380)) (lf 974919) (lf 1117027414004367540)) (node (node (lf 7822230218758660702340) (lf 105565599039546) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 69823216705591) (lf 882802294725836848) (lf 69823216705591) (lf 69823216705591)) (lf 9224371956932425629850) (lf 139654084690112)) (node (node (lf 8191075032088930599054) (lf 113261912113206) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 57729796874249) (lf 7047274535) (lf 3359031))) (node (node (node (lf 10268844169) (lf 3539327) (lf 10268844169) (lf 10268844169)) (node (lf 1450033) (lf 1004393985898496014) (lf 1450033) (lf 1450033)) (lf 114912858317001) (lf 62129856913489)) (node (node (lf 10035389090457605750792) (lf 136349643374616) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 135802505322663) (lf 1071979318270083114) (lf 135802505322663) (lf 135802505322663)) (lf 1630359) (lf 17114783927)) (node (node (lf 10671546515) (lf 123158724870216) (lf 10671546515) (lf 10671546515)) (lf 1144019871287689374) (lf 778271) (lf 3162383)) (node (node (lf 1008894837821472912) (lf 116561118134336) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8560262142083443753096) (lf 13282160193960349040712) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p21916 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1c2458c5e99871ba43884cc18172006225fc4af097d30e60a0856b0d9230e265fc56b197b050c61c4c2d8afe30b265dc4e30e2132e61e083e4996f06643c24c9f8ada327a3b4c00b10561da2655c373195532d62b381b718d715fc6354cb382ce0652658c2a505b92e162bf836317092036257813d09811e263fb8788833321d440641918332136c0c84caf895e142c0a486c90ad61302266c4b3099932b6055845f01f930862598c2090ab215c42a4cab854a30aa3fac5790fe9320e2868c82995305e42c381e903be06c40d680d1029601d2229c48908a51fd63fa8c8089a312cc2684ca786c22e662be8b98860714641814c8d991a1c3a652c157029e0062651c587030a070c0f34ca189fe13f41824c9f8156072a64ec4050abd0c0e0ca8c1b0e1d0c0618085010605326e2b5814302ce30e264ccc730e152e665cc81d0992f05f464ac5210359324e2a4854b067d30fe2c38c3e985b0744616838e98ab152c2a18c5499230dcc6234c8f81022eda646cbb310c101d603a80690031322e257839d09791f7e43a87de904321d441084e499131be437e85b68feb1fd41c74c878a7e3102408c8571021321603081969907050c0ca429d8dd20c3c14e4c818a22159c2c74c7f8af21ba4391835f0e6a313c2c74c7d8b0e0dd45c744d182aa134263dc51518f317ec388458b8a1e11dc2c54c77854a0c1a63ac4b50abd31ce26f83e498e301840c94c6d8b0e31b2637c50f08f21632636c367171d30f62b38c3c981f12cc6074c6b987a059c41c81d10f631fdc3d84c698ae2125c2ce47e190ca1f82633c5670a2630f40ca8c5790621e5e43287968de31bd437885b68fdf1fbc43947a798ae1e9a632c4430ce11c9639387250b6d318e25a87250d8131862c2872906ea1d0a62fc0d9089d3176259857309a1316e25984d0899b0e9c2664b5d96d20e345ae48378966133241ac83710692e765ce81948d9f1b3c36a85b68ccb0a9419d46638cc619942db4c598a5a06b261ac57d1869315e43a882c98ab06140f04c358b1e20b443a87a710e630d2629c52d186531460e080d103bd30e628684af18711fd641a88370fe9313e4168c4d90ea21ca625c0ed0395312637b8185188f0a941824c458afa1bbc1ac8734988720b45c44c418afa1bbc1b18734987f0dc40c28b8e987b144c2c74819878e0ff2400c3e7103221c4400481b90ca206a61dc4af0a0e13045da8b88987313040ca8c37903221c43ca4c3583a2138c39a4c3382fa06b2618c4b30da618bc2db47af906e1eba3d0c8710f4130be41a883710d130b63d387ef90ea1fba615c17d18531bfc1824c2782f22e3a5ecc58117b130960e081e0984700a41064c218ae60e9c2674c1f863614640cb47bf80ca1efc43687708be717d42f98502983b17043214c1b90d21e6e41b879a909f213c3da4c1985d6178c1114c178bda2fda04fc09f0abd30562ea86dc9823188c60847cb808e1f2c112859f0b4a082c6048c108f971efc3e0886d10de1ecc3e5820b0b423042609c09d088e037c02985028fd3214c3f44c11811a0952607c56f09a1303637b8c0b8a52185438d43a588320e92604c7c90f651ff641587fc8fcf1f9c1a64c078f861eca602c3cb003112ee25d83a284a302341284b818c462e02601c013002e08bc2d982ba98031714167820a97ff14742814631807618c25fec5b3045d2fee3438284908b21744224bf9838e071400c4bf780aa08ba3bcc86f0ef12fd6190834c8ec71d8c0054bf381de0a0a5f8c1c5067d19be2f386990cdd2fbe31a855e8fb3109c1de479d90da1f623b7c76f0f392fb63a0837a97d7016c281484f90de1f4a3b5c76b109d1f0e43687be8ecf1d9c3e148418b521dac4204be980ae112c2f783d08cdf1d0433746298ca618a4315855e97cf1c143ad4be58f7e21b43e84be3830e0c225f0c86f0f952f7e01e85d907712f7601e85d907752f6e1c287608f9321b43e447db8f8210ce43787da885b10cc2a3842c8efb20ac3be47fb90ba1fea426c84d0f6f21743db4bd98ade146c2ce4bd790ea1e9a5eac5cd0c2d039e27287ab10ca208a072c0e50026039a370c6bb05aa1b825e9c0450bbe08922e7c24d048a173c30b4bd18142157a5e7c6bb0b961b6a5e6c09b179718b412f4bc98be2189c33b4bc790ae20125e2c5810966146c28144538b06114a5e1c6330ce12c2e5868b0b0a0529a65348a6b0a052f062c28381158d2efe1a18bbd8e5a1cac2db4bbb972e079c1ffc1c100310fe61ff84eb07f118c626585d5077918be318862f0abd2ee629581ae976f14ac0d84bb5905e2ece4388818976307040514baf8ad612fc0e58bad903621943d14bab8ace072c2c68ba98f4221c44174ba78802106a409c40d08a91db63b68812974b05540d744dd89c6137439a447f8b060f1c202847f089d114e1e38452974710142144ba186d2244a33ac63304bd19ce33a85b10ce52e7e0cb8b9d8f4e21d43c94b9b8a5a06c25ccc735067b1ebc41b887c836718dc2af41a9836613bc0d4433b867a157419d4b9782fe06fc0f34b958cd2038a5c9c5cb0c2d2e461408475015603f25c5c57f036e2e2a5c7c1c303c10a7614e82ee971b146418a870e97170d5c5c24b898af2141c2b1858e970f07840df8158970b05cc0e84b838af211f4289859297030c941294b7f826e0ada5bec033017d) (ReplayFast.packedGroup 6 0x440ae4da980ba093a6d3c4730156214a67ac14310c5312e2f6822e903f003c04347a582ce06dc28681430ad633d42608817103e2f5c3d28c4b039d36960a0831910c5368e04d80189b4301cc00c4d9f86460d326cec23505b90c3618681949b3734b44164d99890611426cbc5630b1936563d38b88867b0cf439c4d9386ba06f44168bd719e11f8e27784ed06ca311a3d7c7e30fc21ebc643c879190d1836303860d0b6d36462e886270b6d363e1528d8d8e520cfa6c5c8310f2e20b43ef816b032a065c09e805d05be093414d821f05e1362633586690b6d361e2e983b89b0b070406d81de970b06dc5c24d83836e07426c0c3d10a0533fe0b98cfe9aff32b433e841c96830e745a04d7d8b962e4c6bdc5b30db90ed62ea83b49af31ec44354ba99752163a6bbc6b90db935d639487429ae705f40d84d71904e200c6624d6f88021e426b6c037076d35ae28081ac9ad317541dd4d67878231ba42cc5630a0e11ac1ce88589a0f341c2604d658776174c2174ba389062e8a6b1c07f0351358603f81b09abf0ac43604d5d89d613fc0d74d5b8c1616da6acc52d035d17662ec83bc979f0b6c5e782e29aaf20444194d5582f206c26a9c35d037a33c26a8c5f70e15353e02782469a9b0e6c36188369a971e840e54d4982d60c546414d4786ee07826a2c81110f61ce2400c39d0ad2200425f4c8d991a1302690cb87049d33d667a84c087cf061437f837706090f8e28b86c309aa0e6c1f38d2107c5350e37f83770e85350630a860b077133fe0de8cfe9a7f012c0434d3d802a056269dc8110f592036361880c9a730c640ca84e30e1d34de65786c9191934d637d82a90d8134ce29d87329a6314fc39a4d2f80fa0eb41fb4d2d97ae3134643cc87170934ae0e181e69a5300b40434d27802e0562692c5cb1726348e2d986da9837345460d8b8c9a43138438481969a3f13841f14d1d8e46346e373873499a31b0c66844498c5e11242074cc3862a330a68cc3c7089d345e204842a9a2b05ac18a819690871ffc4214d1380620eda688c5fb1931343e203855e90df061c4374d0d82ce06dc0e74d0b8ace163c0db882d17ae073a684cc4f0b1d341e5d9882f0b1d216625f8bb3105e16323b6c76d10b134160bf80189a07077c0e1837a89fb14a430a84fd07f5340602e81928dcb17541dc46df8dca16bc36f4cff8e460d745cc453d8a7a10ea67ec58d176a130267dcbdf05c533e63b4882299ef17341dc4cbb8f2e209c28c8cbb190533d661b819297c708a45f14ce599420fda662ccc50e1532062fd83e698ff209c63f8c8107361b0c26a4cc589be0f82640c5fb0e2531fe40188270bf60f8426f871098df100421c4c6785a608d41834c3b8bee1c4a618c2a5060113f627e871a984720dc62d815707712f0601d83b897772e940574baf880a113a5d5c65908712e96005877a97431bdc38d4b87805a00c42674875830e01442814871875e20da437c181003121b63668c3090cb148467248638af2319a42ec5871775215e2578bae90a715e45d548518b0e2e1a425c1bd198921262b18c3a908f144463f483f8b0e2f0241ec57918dd20ee2e38c228b7f15e464043a58b7e0e92415c52117491fde1b38ba083a715fc0e945938af2164a21dc57b0875130625784c0897b12bc25e45918af2164239ac57d0e69075e2bf81d6839f15fc0e741d58afe075239bc57d0e6d1cce2be87328e7715f439d443f8af610fa21cc57b087110f62bd843c82631fdc098400b90ba002a3b9c85d0ee51ffe43787fe8ff321bc3fc47b590de1ed2414c86f1095189642b86248f0f215c3c344e590ca13923c6c8650f19209e43288628f1f21c43c7476590e21d92404c87110111e4643a87908f1721d43c547ed8fda211a1e2c82b07891e0e41587828eeb20ac3ba47e590a61f922d4c86d0b511d8e4368762904b21b4428477f90da1dfa312c8490c4916a641d85a8904720fc2d447ff907a16a22a0c8290a811e4641285408f1f209c2a044e5904613921e2c7ff078904c63c881308f1b1e3c098478b8f1604c23b2c78d0261002e3b2800a994f1c8c0de8ca699e7177c113458b8af2162a678c17303a315fc0e8458d8af21632266c51d0ae6133239cc57d0e712e363748b8c98d316046344c258b0e3092370c5d70dc133be2f88bc29027160c40946c1896a1b0209dc4b7027516762c0859c89ab12cc26a44cf8966133a269c4b309a5113e2c1844e88a3160c228444d8b06113222ac58308a91d0e2c2874299db05f45cd41e58b0e07920efc58703bd2e3e2c38b8e83c3161c0f041e38b0e078a670c52319c1328e1b88ca298c71be46314b978b0e2e5a675c1770355079e2c381e687930f242814c5586ee3152674c583078e140a673c6c30e3533960d681b1029a01d2628c58718a1338e1b88185060933862c08571091e167266fc17d035d30f62bc8c3c900b215c26f880507c9337606880d50031336e0bc8c7c8b1f15e42c74cd9832e306c38846398ab618e266bc1ed187d309e2c081ed184d325e0aa8c9699ab15fc0b381d099a711dc34747ef8fde0e3a668c13d18b5200e4328802999f315c0c847a58fee1e92666c71110be21ce43a857d10e61cd23eec85d0fb9332e391857d06be1bbc39a4cc98ace331e39181b906c230d661a84db09b22e62662c5110e460d8461a4c5f8b0e)) (q (ReplayFast.packedGroup 6 0x197e3d987c904a504562c185850d3502361088a5d0cbe023408a483f872a2a9a046c5850b0e2f844478ac3011a0e245638897107d223e5f0828b111d1a6e34d8672911f2b042c185850b0e03944c38a7d1ba239f41bf888f064a2b1a5f0c3850512023656085830b02161c56182750d262b3c3118e8701ca29f40468be101ea2b2421286a509513a1e31185830b0e03ac0588be10506001c04687d514fa1d9c0748055157a398e2f182248d27160c2c286930ce5261e2c1858701ca20a453e48979cfa0dfa414c5830b0a161c4898999018e225a08ac2110cbe2b0452e85830aa2153c2c38829022a261c0728a7d154e0e545638341064a223a4c3c4fb09d2258e0fa8d60822b16042c38aa7040604544b148298b02161c4c388289ba315442a785850b0e20fc1c08341159b161c6e84987954e16042c381ff0512258e088824e911f160c2c3890712c6031c44548458c9216da414c201154d197e1088a5d04c22b0c1348acd012e160c2c3865f1d122b3c33e8829157a178c4228a7d01ca03a407580411cc521162c18581008e398c07580f101ea290456483f30d5212aa414ce89159e09845618e6d14fa09a4566867d0b0608ec52080f11052223c44984370d522b22414ce89159e09845618269159a19f42c1858101763a1c5648437130e26444c9846b0c2625ea32fc261158609a45668acb0d0e3a2c7368a7d1cf62b3c30d85dd105203ac14387d1104a197c21b8ac90226093a414cacb159e17745618acd0c3616ec34385830b02211414388930faa1f4c41486ae908b16ec34385830b0203d45648ac5071a0a143ea87d31053211441485ff0c860f4c20884a49cf7160c2c28e7a9d1709841234e7b8c6639ea744c5830b0a18cc2f386769d0f045c5534e85813619d2741c1b70ace072a740c82d1b2d39f62a8854f1cf939fe0728a8a9c8f1b5c7234d978a0e365a73ec2a5068539ee2f886769cf3012c0704e7780aa0c1a73ac6950ce52f865f082829ce7160c2c28e718cf219ca737c021041139b62c18587013639ae02a80e89cd305cc1b187af05e906260ce8188909b0b7426582da841b1704106884d0c85399e2ee8e658b7a380c1064c658c4e17c434b8c64841b00841064be197c20952731c28717ca0892730c59f0b4a190a72fc52703ee31a2713c52703f206b2509c6bb056d281e01581011c4d28065038a0108c2284a72ec5cb0bce18cc5c986cd0b6d281e22d846b140d396e31386528ccf199c1e6844c9cb315cc20284830c960ebc2144e5787e2173401883ba9c8f14b40aa8c5d1c8e134a5d6c4c1175a327a72ac13501320062729c0551ba939460c2836b03de0792727c5150bf635c221cc4650cb2393c39984d909be16346ab84389c9f21ec43e8811106a10e426b858c9c9b19645d586ef1a89392e12f809704f93926305871a9c8f1bdc0be8b778e3606bc5bac0310b9a0fc41dc4b6596ee2d943438b749c8b097c1394e4385c604dc15d4e41801e005c0ad4e3f801a00540ad41d983b2026406f4e3d884a12a267ec50719f938ee3c488389b87370c3884e3980f601bc00c4e3781b219c25fbc5f117ed38d62f487029c6714442c744898c261222718c5650b1938be1b783fe9c5b1594238858c9c57036c00c4e29806e389e04980be9c4b025c05f4843908617fa711c039007a133a6eac22f0dfa17c43a14dbf874e37526dcc1730dd214441b18dbf1b37366c2c74cd1904e1e5c6684c218a3a133461086c3027a36e229bc7ad10221eac2bf80c70782139429b843a9a971ea4055856d1a95388628c819499a314646688b8c9c3f14ec21c4cd199a2065270ec87b10222eaa70bc51b0ade385435d8b7f1c2d36e63748db89c37174436e4e13906e384c62d4e19838607fa70bc6dd0baa133a70acc5b106e04dc709c03b02b138462a4854b06810cf61b1833d1709383e2f9822e9c1b2e5c70681e710ba156c1e7844e9c1b13fc0c1844f081a0062705c51d184138260198037099d0ffe6f783fe99bb183430b43ff99ba37bc0f281e303060ffa703c07700d60062702c5130b1d380e2ff87ed0f79380639188729bff0d9c0e1833e9bfb070c0f14dfb89de13fc1fd4d959b2a33c26fccb8d185e30f26fbc16719e937d61e780d7089d37ce04183f69be317541fd4dd5810637526f7c1bf02fe0782683c5631a0d37b624f81269bd7059c6d64de982d6218a6f3c02b017d379622d8de3880210f269bc50b1a6d37860e282b6922b05ac0b389149bbf1afc15b4d05830634125d5c46d08020f045d54ddd828614340db8b9c997b15ac0b58cbc9bb706dc66a429d82e60a726ecc40f0abd375e0b38b98853b0d7414e4b9d82e62e7467847278e4e1d0a5e6c273179a09f26eac613093e0fe26e9c6e90dce279a0c4c133031137461af890506c2252a1afc35f06c6241a479c51111e5373e0b38b9d19a9373601d83bc91e7142c28c88f2944f17ac2f4850291eb23d42898a269b97158c23e887390e616326e4c5631919371e0b581949b8b0e7425f4dc3985e16326e0c519104e1e5c38884e3032936fe29a8533173136f6144827c9b77096c2db4db982d60c0a6dbc6c911ed2f865f087d289130f1c24483fc9b6b11f42c84db38a22214a6d8c0851b5f05f45db4dad8282218a186c141061936ae1b282a5192521ce439882c82c72ed4657415d82c6) (q (ReplayFast.packedGroup 6 0x1e2c1858715e6188c6088255151602240038e631cd62b62195c5830b0e0e842088253065603ac07880fb1516024c070804100aa398c56c432b850e0194341800715e6188c12a42538b06160425183a3022f19e40758286812301742c184f70b0213a41e983f707f6109435284a901d6045c0838065008629ea047c3f10052171c31d854301220f4c2dc808e8123094c1d084150d06024421280bb0655105612985830b020a1c07583a30656118c23c8a1d0c9e28421d1c5830b021094252432b8b06161c19542538b0616042c3841101220a1c07584a504a60cae5798a4f0c46304412a8a8b011239e2129c5830b0211cc22f846f140902462c185810b0e19e434184a315e6293c3118c1104aa2a2c04481011cf1023e1f883d307460e8425785690aee10543118c1104a60954048808f084e1a0c20e880706561e42213c57709ee13a414385a108ae109c1fa45a1883a201c0cc87910e46198432e85e10875109e2c1858108e6117c3098a1c882b291c57b83f315e61a0c142838d15cd0fc620a862315dd001600182bd006e109c2e983b907a616842dc800480070af41048003041500162e98037084e0ee41f886230f661f2400245a1857a0f4c2dc83f10c46007c2d08c0904110fc657b85a307e116e62de86810bba380c10545a187a60af400f82090f761ef43ba87ed0b4216f434085dd0bfd16862d08af70b470fb4579868301f60a1a2d0c3d3006e0954044800700ca03ac05f44158b06161c5778c1104aa2a2404480071cc639ac56b4005806e109c1dc800507e3291c1f88af6800b094c12a8089017e03ac1a38282800717142de85c70b4616842dc82bd0036000c002801f004a105412a87cd0fba186454f8b2b05ae2c6419482a28c33109c1dc86190c622cd45ba8a568c3328f41f88aa28a871f543e887b70f9220ec104820b0006007c01285b90b4216f42e285c1025209a412a841595de2a54581842709963732094c98716610456082827f011a084415e827d025219e420a87d50f6e082408a820a882b150c1424129857a04a410587bb0f6a1ff43e984150a870e3453344158b06160414282830d0603ac53784ab095210841e9841114da00a41d041298b0a16042de85c514e229dc38c8758822b171453b85bd14e2171c536801f004a28e430e8a5a820b023410882bd09ee13e42c2858109f6161c27481150252223c3d987bd0f861dac082826304c229cc53485c10c32297c73d8a750c360e4c1c082f705b60b743af8a730a9a150c33c86ad0c8629bc21784150c6229b230cc2610b0616142c3861914b2011c33b8a751d1219cc538829119e60b941c04677808e398a30cc2610b0616142c3809b01ca03a4147829300820e0433982e514ea178c1134105857a0234094888f0f661f2408a85830b0e18645358aeb0d362c9c6088105150d18661c985db8b0a161c44b83808253023410882bd0b06161c532812904ea2b8452e87b30f7a1f0c3e487ed0bb62c546088a83012603a402a80411cc62b522edc5830b0a161c34986270ce62f2433b8b110cf21a5c56a85db0b7a17fc58787cb07be2a0c524812d82020392094c11514ca02341088269161216142c3812905ca06ec1c04129857a2c4c2e0820b0f7a1dac3d9879d012e2c242c185850b0e04b44828913121604a472586750c322c5432c8640825b0af458985c104161ecc3ce8b090b0a161c096895d02520dfc0ddc395155504a604b82bd09f213ec1908333160a0c1c16d829f045200cc0948018825b0af458985c104161ecc3ce8b090b0a161c4cc838506fe0c841998b0505420a7c35986b5025a06ec5cc4999857a2c4c2e0820b0f721fa43f28bf5160e0c7418f86e713321c8c0de8dd69333160465a8966822b023410882bd0aa2153c2c28587069e04541908341067e0a945318a6504d22c4c2e0820b0f721fa44cc895d120a0d6c1a649998b061614569836313322aac58382eb15aa39b473d8a83162a20a421b8ac095a70af42c2858712260d641a64a6384c609842c2858714c62b4c4898359162d2b4e1b1835715a5298e2c2858712ba24146de835b12990456108811514c6098c130858515f625ac5858afb06b636f44af4b0b95f6161c4834afb8b0a161c57d8b0b06aa2c5e6de89089617161457d858712252bee1b0835315a736f44bb4a63822a023415e8a6504d22c4c2e0820b0f661ee43e187e514c52b0608b8b0e94c7025c2c2825f0cea16c42da8b1514c62b54560801504520aec5668b05064625aa560c34f057a13e427d822f05ca0c1458382a7070e0c7400c802b006629240c78a9894c7160c2c385e3044a010402380e9150504560468211057a160c2c2811514ca09d45708a5d0f661f245c08e751629297627b84f909f613a441d820918022c2c0128b17084e18c454c4115811a0af408a888f0f661ef43e187c90fda29745c085c10b0a16045318af70cf617742fe87050eba2a96148875894c708e45738c1915a529765c08a6304de2bea447c83b0412082c00f80250b7a17142e0888f130e09bc5368a3914b6187453b498794a62a9459c8b290c3b132c72b4115811a0af408a869b0c39223e598826f14e11a6e2c185850cbf1a7c339461d94ea2bfc599826f0b7a0c9459b820b0c3a197a082c10501c9045604682bd022a29d457f826f064a2cdc30e85c10416) (ReplayFast.packedGroup 6 0x1de433b8abd020a08ec5658681022a1a9c5648437132d04562c18993112610dc08d8ac8820b022c56180ef0b0616041278a410d4600740218065015e033c1e9841108b2128c56440e1841a2c52048c2bd000639bc3da87d30f761dd43be87b30f8600841088005051202946de8273000e0e64094838501c204145f98b0704a604541278a490d4603b402180910316018a08ace6f0f6a1f4c5f987b30f8619dc56a87bb0efa1ee43f280210b0e08ec08b8b11022a062c03f831d06be20a2129c0050512000c1c28211014a36f41398007073204a415e8e6f0f6a1f4c07087b30f8604145f9867715aa1eec3be80210c5a15442a7833f055a072454c82530476068408b81151621094e12785c90bda16da094c09b025104165428a83020a30641418a7f01ee08ec51d40e1958e2c2473787b501c21f4c04d8bf3150d0946076804300c503862c18587158e39bc3da87d317e60a0c54380eb01ee03840258a4c841b2b3c5488e6f109e2fca096c6ef19fd04a62c185871cda09140848e78822f2c442ee86790c9e19343538e6504a60f4c01883b8822b022c2c185810b0e0454057841103fe020c08d8b0f0cfe280421b8a1c822b16042c380eb03fd04165418a8d15221a04142409181222a0c51d80f7050502462c08587012207fa07ac7190db5024604580a50b0616040758123050602bc5248411008601941e984a28083301c33b400581ea000c0528211008209cc048800504a20e241c38b06812316142c3833306fd010600280410bb60a2c0968ab3070e2ac2020c041041a04b2020c2630422000c2c18585154e010432f8aba80832ae430d80410cf2045a002c005051a0102002c003014a0844139827d01ea0af42c28587020a001412c809106fe2aca082c62d0b02161c096820100fe091412785c90bda16dc15482ad1806097a003c6931cf6091a002c5830b0e2a9c5558e6f0f6a1f4c14180eb01ee001473c800681eb03d4082858112e1041607a8583020a04544fe410581ea08442b1810505ba1b5c4ff4115800602941088115025a0a2c13e80f5020a0b6c16e813d0d86010436b89ff0c9e33f422d89fa822b03d41088003057a2a9c73787b90fd22ab415e85850b0e367c1a68ab306420dfa07ac5510a9e04a409680f5022a0cfc1458286864b0d6c1ac835512310a1e2c2858704a22b34489825586ae2572128cb09071a2c7207ac4f909f60c142ed8129042213e427d82db05ba0c1c73d812d0422000c052820d04fa03d402086790d4e193c351863104a60e345628b211646094458f425395862c3c5888b0d04a30f64733420d85260102096c5810b0e080a094c211000613e427d8aa715620e1c1c68ab31556045418385db04c639ec55c8041157619e430d81178d5a083420b8ab6822b16142c38380820b16142c0875c81eb2c541c68b24812316142c3895f12120d844bb408d808a398a003c5810b0e03ac1018a3e800b16042c380eb01de080c53d4003820a000c00282bd011a007c10487b50fa6001a020c5850b021d7a003c5850b02001c1418287070a19e43af40078b06161c07580f101ca2a447398285071a2a12002c003020a09fc0468211057a001413a827300822bfc52a800701222a443e58add0b0616142c0858704762ccc2de820b0f661ed43e487d304a20c84194832516362c9c17b837d070a0a1433c868b1c7a2cba048c5830b0e04b2020c5830b0e1a4c0208af714a202440968a8c81231a4c2c185850f962f2456d40418b0616142de820b0f6a1f4c0208a47012228ec3e58bc9148502462c185851ce2160c2c3828701d60392020c5830b0e010408a812d0b7a082c3da87d301ea024414241158b0616042128697022612a207ac5bd04161ed43e980f5050e02463458af315161f2c56c40418b0616145e440058006023415e800504d229d43498a710b7a082c3d987c3008239ec52f40418b06161c2ef82250082011c52c809b01d10016001810504fe023410882bd04fa045c3da87d30009023e2c18587009603a2002c00501d60a1c7398a55000f044455d40058b06160400282850cf239cc52a8b370d0e1a245998b2f07e612aa002c3890b0e0e1427c858509f60e3458e837f07020ccc5928e7b060d000e0468105022a0af42a1800304d200140488007011d045e41d82090416300401285bd0b8204a207ac38d164203d4542400781d6044c0038286811f041415e808d022a150c0018269000a023c048ca530cfa0a141c68a4a811f02340828115057a150c00182690122023c14240918b06160433c867d0d02001c25583f31661023e08285810b0e0e141c682031561001613482bd0a86160c2c38005000e0a1c07580f101f639fa003c6830cfa2cb2002c2bd003e08243de876b0f761dd43fe809704d2150c00283d30b72001c04780eb020e0a1c032867d00862a3a047c5830b0212a433c8285071a1aa45914007803e160c2c384110176108c003828700ca19f40208043011d001e00f85830b02161c0788007040607fc1c2818b050a019c33e8041011f0384547400795722ad42e083a0800b160c2c08587000a104405d84ab0cf20a141c282031572186c60e40058b06160425281170945000e15e808d020a04542a1827f042209d400187b30f761f0c3e488250ffa1dd400283f10b8e00a4047809106560f6c003842504a5)))) (q (q (ReplayFast.packedGroup 6 0x2ad457bccab12d12bce18d88cc95df265c063889495d70e046494ae78db20ebc26a46c18da21b02570c5bd041d2b7609e8dc095b7149c2b781550dca2e1c0d4459d8ae212542ce4ad984b20d0a56bc65515552b5602a80de95a7382405f403f875a2e1c7048e23007d2b3e22c8d66959b2fe43184acb8ae2167424a875a80db0e9c28e8c0500da0fda1fcc3a707f12b2605d8126958f12042ce4ac5893a2f62561c3af086d1db6063876c95830d5c4ad476d8d1e1db421f44418b0a1bfc0be8d750882140a55ec31b19652aee1a389be86a70d4c4b44ab9899e305462d4ab7942219c2389c5fb0a2a209c38984df18f522b605588ac8ad311b42b44ab58696251a559c143117d207636489468ad315a41ce85fb10392ac6108824e879705ec1e54489810a12221e4c70107912ab629580850422357426582e3179e37c2555c6ff06e635d240ec515103929c61498a70954f02145dc4aa3814a09ca546c5f70d861c2a430cbdf151a0ee240ec4bd103a2ecc5e388611989103e31b840e953f2ef42af4a99854a0caa54ac5fb0c452a4628d8c0e951f096c5df4a8d8ba609d2389c82710061c4c6a683e095170e744f74a89850226a2534c7f3071d201618d85190dce0d6c5344799827a3402003c007100a1e62543c48d1be91abe30986ae950b1ba4189870e8fb7020c1bec5c90c2d04ae18d88270f2e1f843118b8d06fa307c17782f30d6204ac15187db17a52a0e17185d1099510ce3e08433054503861a180e1068129fe2d58d7a859b0b345bc4a3b8b5628ea53eca270c2d29ee1228c17049d29de2858c8c8d3b115434e844e94eb024c539c04b01bd29c60408dec94df313439c45d9807a1762536c319062a26e2535c7af06c60bba534c70f10be2f5c6268d3119a9299e041824c94cb08441714a639c860b72039c89700e6093a52fc701060d29761e7850294b72f7c21b4a59886e1adc36e85ab0e051b9628d8c0f0dca0ca252bc3ef170e0ee252ac0a104bd0f2e1e584f894a7313468d4a51849e09142f68b92949f0ccc13a4a4d87320da43ac4a4b842236f2524c39906da1d62523c3ed19ed290e09b833e94830844195833304e518ae2e9862b0ca528fe3168652947b172430b8a3b8b62194a51cc6b90e5d28761e5807307f528462d685b50db92816063843a940325dc70d49ff8b5a16d436d49d993b209d2414c2471052093a4ecc5ad1c9526de2ea8037077926664bb8922930f1aec2eb49778b5e16d432948f584b223d23e5c3630f9525c612c83409247174436d491f8f56321a48cc3150dd2209c3f08b8d05de1b0c14d82de8fbb1b9c3ee490b8b060f1c27c48f58452006244bc897049d236e4ed80611145191e32385b691a70e8c10888979a9e021a449c5110b1e20c441387971a71223e06c81e281a70f1c06945d78bae1b72427c5d10e4f396c3938652907f16143948bd1068120ee14483989057174420a4829809e08ba412c6c90981086610c82e2900f201c18a8319136d201e469830f11b520065c381aa8fbb059c653435186ae0d4c4ec4325864a0d4449147d9801a003c06f47d58636146460f819500ba04f416d82e305ee1b0c61d824a8fa3148c24388188f9b1b0c17147cb82d606545ce87930a7e313462047c985720c2a3dbc701079a2f1231fc60d0a46121c1e383f507fa00c46d0463d8c7e18f43ff478d97ae31340e9853f1a351e2e28c831b0e21001e28c80068ef308441224773816202dc00c47678a420534675476585561c360bb813a8d7f13b46b546b589e612d415c830686a30d4c1a846b3895e15a43c744d98e1a1364389465d88da17ec32e46a982fa3582352c2e305b61aec15d469b810a06a234bc48b1a311a4e29184870b391a462be8c4d104214e468d468b891a167427584ef089e156c0ef46898ad237121a8c35106aa247a341c5671b350c360b5830c8cc3146460d465f8a1e31e2224c5470891197628488008c8723cc47a463b8a3a34ba318c3731b1d188e28c8cc28963146468a4131896204c230ec4b10f19186e25887648c3312c43c542878baa0a1a0c4c04d0311176e0c28d46874b008c1d245a38d7a16d42d986710d7e1d0a2a1c1790a850ca628d83288b430ab4631457782fa389a2a8c6591c3e1cda2a7c58b08ee20cc42a869086bf0a9410c821706bd150e0f58c6c89f312cc5ff4445888a19c227bc55f0893027422444e98dfe3242271c17d010a20aa265c2e305b61aec36d44a38386077a237c1e902f206c4628807487132d741c3838916b510de28d856f106d06760ce8502884f0174090441d8ac621ca1b0c3610e6a105e27181d0866b0cd42af44159c9609d21f9c6ff02fa140a1f8c18506110e8e1088289049d0df618d8e2086bf0c04114822b17f22ef419f432b84220b72069c0d3081a113a194c56f099d0a1e26583ba84a718146ad420d987a06ee6278cca825316443d381d2823714cc29f8c6a822f00dc2e987d8822b1bbc734410582160392077c6110ebd0386152838081231eec3ba8062811f1dd43dd400782ce3362002c659132d000e00380050006029415e8211051209cc0478091072a29ea048c83f1cde1ed43e9838517e606ea047ce6d0136023c1224007800a0e1400180a5057a160c1088dbd051209cc1cc8007025203840488ac314fa03bc5f987d50fa21f4c3b387730efe) (q (ReplayFast.packedGroup 6 0x268600a801701c51d9e22e8bfe853b2f2c13e40e9853a07d4040852b182a2edc0d4817701d202dc590816081d307d4040828f053a2edc0bd8177190206a42958c15164203a40078160853b07d40408767053a1dcc0bd8c8e921f15b450b44fb8a22370a14ec08103ea0a3c093849d08ae0484538876709662b245db81a91902059427d817b02fa05540a98e550032027404d829c8ac31444685429d949a1d64060839904f20d3c39e8a3b0abe08bc2b0824d0bee243c14e89050252255214ec6e9053a14442c68831104e1c44187812912050a7648681b703ae1eac3f08967053a2502487c90f134204a60db812896b331fc07ece3b01f90cb65b48b59065a2d9a617c5110bf6162c617870a998712dc259816098cb10ac2188c650d4e1d0c3ac48018a42054c400412582f231440ef8125037e01d265fc043003a03b40324cb7994a2a42025c04b010e003c07144db89b613841f24cad9baa394c0c181e6831b145c270818d07c9134629084d0807f147401f4ca986ca0d7c152833b06020b6c16e822b0452329436c86d104ba16da1afc36506bd329e65581fc993b0664626843c88a3113422883cf01bd324604580ae991b17cc6c04c878dde0bca640c17903d62eda63fc56508e616422bdc57b0aca35ba601ccb71959205609a81588b7707b40bc8d030b751f4630a80850fa11a2e23c8c028a8f1bfc3a1443d887e10f426f8d3288bf036434581f10a8e152c22784ff03bd073e200845f018e15b405581b7039e20543d487ad10121e1c6bf45bb82f207b40f243a1803a16ec20c83dd07412d165a782cf168931e665481bf08dd31d60a18dce982b07d4354487182ce369229ec5670b1d137609e818f07c5135e1ad8c4d17ae1372233c4670a7a20b426b43518da6147c438432586a20c92345c1f10d1511262ad844894ab071460a462b8df6357a20fc41f0c551a2628486888c6f18dc52a4c6f862a33425d6c56b175930e628c8d3898430c54610453788c614da603c50b1b910d8628a8d70837b06f46268bd70e460d82502c585180d14d60b98c388a63119c63a8e8089af031c2338c6f0b2614d429884d703a634ec5024815818e205421e4c7588ce14f226ec1d303aa14fc26e4c6f88ce164429e882c882f2f5c62687370e7214fc20b47a78f4e164262bcc57032531ae15783048e5b1cac3968253177a1bd438d411b946e046c4f24c67896e12d415b45a98b521b2a2a8c73909be1542620c6c3109130ee129828b049d046e289816706c61bbc6cd811b0a6a2e6261cc6ef173130b628f8c5c8a7b06645eb80c703aa074c270853c904b144441240d38916034a60fc39d1901307610882da814710240514c1b8342093260cc47d0b2529be537882c982f01bc66f4c15855e1c32038c07117712a7e2028450904b158c4124667880a3662241c4b30b0610142418667153d2e8e2c18c9c8c970ec426746458b06101424186671746192c3228c0095bb14442fd8b7908ee20c456e8c7e98230e5c1274c0f80c23442604c5f71b15301e202866b1801300e03080fe953f396454f4c018b6e2ef463a413b855e04ea2a7c5fb0a9d2ea62b38ba91d0515a6364856882c7058c5c44bff8cb23514637495f8692257a5fac14309812f4e0b38bd297c332243a14bd3863230e25e8c31519a2247a5e4c6ff06e62f8c56644d598b6135428e8bde9127158c0a286c911250ef62e983bc96bf1ba41898b5e975f04dc5cfc03902c12e764168bd717162302143c03b050d2e063748c7a96f311dc2c94b6b849a319c1224b5f971635e463d4b5d8bf6334a59cc34b12912cde1a3896a966b1b9c666476582961d92074c121024e122c0744b33869624d2598c52b02a600fa597c0811b5d0d461ad8350965b06dc0a08dce9657086c1394b299b121d0a564c49315912c9e02e813d03512c96327829304f92c8e6fa8bf8964308445844b1f8dfe0dcc6ba830b19de0d1258ec5d30ba220da58dc03302b5205640a87b1039d2c66108828b04f92c5e2b9855e962312145d74b0f89b225d2331c6ff06e6198c6ba4af39912140a565c3b1085522ce0b38b9f039d22be24983a70855215e3688d348cbb012c00c44d98cba2c3c1c284d90e6219741ad81cd07022da23eac16702e6237232ec4d90e622ad41c287050faa2bcc64b8afb1b622c442938c331ae61aa409e805d15960edc1c68857115222bc4558af70cba2d7c14688b290af26344ce898501560e7428581b710ad2b2e2938aca95e72bcc3eac7d50e0a0e1426c8731156a1d6c3ae8c970a4e2bec6d8859d076e2dac4c68985073a2672545c9e9151627aa57bc8af11520e7445547d5956a13641ad8b6915ee06dc0e887ab104e1e5c46682110fa92c56361832a962705cc4ad4765838a1d92588c4d90e620e14382875c961f0c4c4ad4b0d9aca10aa585c74b15132a2444a4af782ce233226cc34709b20c4c57b895a961301fc14581b1049e09140bd8c4a95f701ec0a881a895ef136418d89af156a2bdc46644d995f606dc26c8b0512b52c1e2118d6c89b32ad413f8ac10422256c374817317161eac41387e105de0bcc14d821f0656091c36185f709b12c161ab817318592bee5828afb135d2c164b489af156a0a9446681670c62071c2748211065621bc16d86c302ae32fc4ce4b03892e2f622d4c5a910b52bfe5608cb495f7) (ReplayFast.packedGroup 6 0x17e402482250f821f143ff863d078a100c32b862506621aca1f4c34f09d6158c09a88470a4626a41b789af1a3a21e41b5895b108226346e9870517b215bc243899707d21d9c46684e118dd0fa65ec85230b0e05e46aa846107d20fbc52c84f8908f10f44c24841887a33844c2443d86de26bc1b5895b026a26a42758ccb108205ac43c8797087a04946e18894908313ac6658879100621dc5d9843d0a1204942b185fb119a05e42938e271aaa225409e805d08f61a244c68cb90ae22b1c4cb45638eaa26aa21ec99d06de26bc3aa856f09d604d41b5834f0e46256c4d589a90dde332c28a85fb10f22cd4413830f062a1c2c4a3843d119913ae1b38968826b1d5c1b389690ea6268c1b7834f135e1c8c09a89aa88c3055464a44598692251a09ac5671a36313c719412586de26bc1b38969026a049420ec7551345049609a89a30eae1c8c092836b135626a41a786e71a3621e441387e112b605ac18a8623190e31ec2fb821f14ce2612092c12511990e4e61e81df106208343cb8483126d077e4b58349129104d609a812506ce0dbc4668969041a26ba09ac36b12b504961b3836b06de0d3c1c98135024a11640ef894b12ba256439186e70a1631e4293841d12a9077e092839306ce0d3c0ef85630a0e11846bc896888c30dbc4d741df83be268a22ccd5b026b07bc5e3836712d20e4c1b5836f069e11644ae8959126a1c8c09a8cae88b311641a4894488b30d2422c81df128111661c983490ad60dbc423894887270e4c0f7817918a20d9c1b5836f069e049422c850f08c2254c4cf89650dde1c8c237c56710e511860bc852112c51166647886512f90e4e0f7817918a2077c432899a83bf05e42938962837f178c420412582f207bc64781bf132a04941c9897f1322116405d8988824b06fc0bc81ef191e049414c81df12f611944c041df88ee11844c9412583de05e462881bf08ae0dac09280d5024e323c4328101035206c409e80330a5a00644c1814b03be11844a7897d180e24ea0efc951131e301c49e41bf88ae05e40f780d903be156c0df844f09d611ba1c9c45703de0e4c093499582f207bc6478e5f0eae300c4c6412780fe049a4c1c98308c226526e4c5b5056d36be2d182b698970914625824e9b430a541cc4bc782f236ba3e7c4650cb21f3a433c16b10cd21a61ac816b16421a443c9486780c2145c18888af032d1e6e03085fb08f631ec4338869178e1e6c6d04dc78e26203a6e2cbf51ae616a62e185a89b87050c6384dc185620c12621c15509a5301e36486e9061e301a3d8c7b118852f461898b049737059c5e847af82aa30b22a8c1730f5e321a234cc4d033219642348550887702145cd41cf818e0a040e784e1087510f636184d083ab059c063835b087a0752421c6c70d8a210a6dec167039d075e06381d698e3145c6384c8d8636214229bc51502e614da5f5cbeb191931d61888cbc836706cc1a247158d761c52533c29514cd21460db850d18e9120e289830c88a315cc24141dd8a3a20dc62d83ad10a103960ee809908a203926d8c423148d12ee19082ba804f009c25d4daf80fe2e6a003c1670a320c6c2fd847b00c2001c5904dad83ee2c3a6d0c4db16410c5e18b8dac90ff07c461f481182d631ba3d8c35b082d10f63d8887f0f5a204406386590879367e02a80e29adf35bc3444d998bb615746a14d8f840a080c0bc8d2a9b170d5c1888ddc9b0334142814d7f8dfe0c22231c29500fe04820ebc1730dde0d8c0eb443f8782118c21f4d7b903a25123e7c7cf1b2d35e63778e009ae7050c25f4d7186b632d2537ca6f187905a60218169032535be40b8199159d334663e83750e52140466881e29adb0a3c6b5c1ef07312fd62b58bf4807f055c01f4c2d8dae30b26b3c27f073135962b58143039535863798c0a87c70f8c09e819103261c240c64d5f80161e040674d5b8a5a31e256dc1f915b5345e03d81ae94e31b5c2684a69827a327a07ec0fd0b21294e1088d16915f1e5c534413594a6205a036c3a90ab6152c2498e0b115e29c409a8815016601b465243a98ab6152c24983a9017210aa6a7c52907f935360e1872906ea0d022d3c5a7044d300e601846d08b2264a601c98108ba25ea459c1b7018e22ca21dc401180610ea6a3c6e70e7135162e4865281df03bc38d4bb7810a2eda667cccf0b1d32c61af8cb09a770a941b28c3105ba08c41cc4d3981da064a69ac13d15212c160db8b04812b025405f4d338812038a0ebc53703ad34c604e80e296531c9459443f38b0a0fca40ec81d133934be0be817906f1346628b8b3098930dc46244b458a4e07dc35442d181b23942166cb4505a20b3268bc2890746091c68ac04f1ba9344600c8d0f97f225c2681c1e919b504160ed8104894705e40f684a299ff1bdc1824cfd82fa0c1267bc571158d33b612c801899d7314c676802d02c11b8e2d585ed0dc61c6a66cc161035d334e68785b6953f120454f4cd189ee1d0a623c6f7188d333632c84650f9f3274416419582d60c540ca47698ed21f3a662c0b5017a00622bdc45b1c6215ec4164c858e521bfc1a08be317f132062e683ba98ff193c21640418082083a5ffcd0307012cc61888dc69643145c642445f891a117a538c0810a5615cc1d38e0b09262cc41fb814d180a02cc68b4a6b8dde29aa38ac2d716fd1b762e587150db9))) (q (ReplayFast.packedGroup 6 0x17fc30086850e0a1c2457c8923160100962a984b30a8a009214fc4b307de0edc128c42104f5092e02280670122018c549818b02b5019e0768066844f0004018803b148a2a4c022818f01220944033c0f715022aa400a8ade804b2c341db401b8f7a1fb43dd8775096600dc0128af100362bd472b8c81148a0f4c00f804500ce083e3ff81db8316076604c8a92804b00dc2598db108462bd44db83b70bbe2c041e987090c01006e259811715f200dc2ef86850bfe17f41e987091ad22c02004c00909660092000c21f096613cc27a830903b200043e087b5003600962e385c115da2be408b8e6f14c1006e00087c10f6a13cc27a821f06120764004c20f0036007c0128a4515260384554400189e613d410f830903b22ba417584b300121e743d9800119e6089c57a859f041e00a400f8aed1cae2912000c4b3000201141078ae1148a171c57a8e5715d9076615e82c118ce2b8a004cae905d613cc27a821f0612155c2aa84b5096e0b141a082bb15c60c8c14f82a10012169a04ec397043e155c2aa84b5096e13cc27a809d002a0d041848ae905760e1c1758ae30646275204ec5f7058a170410587b30f8613cc2738a81013a011c33b8a9319e62bf417282eb05d22ba457187150e361a7c3a0875a812700ac25b80930cb9027601282c504121ecc3e185c10aa613c45408047008202746798afd05d62ba43a08673020b113c072c59b0ebd038625984b70342056a04ec5bd00821a7c57e4099896612dc58d4091803e0b2c0c78091041d014e2b9842e802b005414681db0722014c1c0810b03fa05f408282030f6e12cc1bf80990b2e149c2c1809d066e039438d81d90da62ef204ec39100a61d6a00ac1db0722014c085809903fa080c2938015051a1d6c19b871a802b076c085810501320e440fe82030b36038402983810a4e0d3c04e828d0fb235a436180c1002a024c2b6824b12da111c1e6896e888f205c5eb86471211092e4ce89a90496191c4438925015611d45a0424b8ada10443d487ad17661e1c5c888a915ee142425e409d83b6042c3ec810501320e440fe82030b36038402983810b2e149c00a8093013a2c344c640538722042c0ed82030b36165c0fe8527020a1cfc0728052802b00543ec8a7315aa337c125821102c10766281855f00ae0762072c5830aa6304a029c10b0e820394082873d01be1d0408581db0b3611342a98052879b142464540e18a56021440c40df8b0613c4223855e81331aac04c4015802a005c06f405380a6103406f405380a6015c2cc80e086f327241ce89c2859b0b3416382c505922d1a070c5830e7e140a04cc391021608fc121810503b607f41018527013206bc27a805303b2037c049809b013a09ec2e4866f079902661bc83910216076c11f87d9020a25f4049809b0132027413d85c90cde0f342aa897b01c2330a4bec3910216076c0fe819b06f2080c11c897f12fa13cc4bd8c77070125f60ed810b01be015c1c881fd0406149c082858312fa140a047c01f0412023c033497f81be015c00a87d902c22f144bec3370e7e1d6a4bdc55309e20e4408581db040625f408243798722042c0ed81fd0406149c11f810506f20dfc697874712f613c42a9897d8e82166c226497b8dfe160c1f98ce9144e015c1be80df0126026c13d43cd8406160c4bd8649090215c4226855f0e7a0f34600837e92f7080c2c185970c5119be313866e866f1bdc3798380866b0cdc19a4955826e056a4a9c1c31b1925461b2839883d707ac1cc44bb863e0d3417284ba820f024c08384431b3d21f60f78e2e88db11b443e4251803a0942345c5070d15065628c8194929f05f46bf446383ea118a49dc50d1ae51ad625b86b48203040453a490f8a1a2fd2013c5c3004d1b7635b86dc8893159c487440f8aa61122050c0a1081d0d462b983508cd319a450249198a2a303a46fc16b1231234e14488d28d531aa4584487d8a16307a43dc729163d11061b9844080e7003403946918dce1a4243bc17314d520fe0e3883e8d6b13d435a487381762c92423c50f16f121062898cb2906b11cc5ac462b8e5618aa3ffc18f00cd0dee1bd81250705192e2b9864a8f07161c2af84f503c119f61a488de850b2d94142867d0d022dca142cb630cf62d82111c28517ca088a094c56702511d9e63e850118c11cde1b380d91bf9032e04580cb177502a62b580a9028e072a14cc39905321d62359c211179d0b6641b82d9099d1a2e0a18d068caf363c6fe4647836e074a243c525090d18f60408bb88c4b0e1c67a45f982862cc22b1c5890ebd0926108824889d738b46ab8ace89c3126405d8c7e890f07c4634446f83d22f1a21ec7230cb21cda1f4c6d70a42310a1e2c1b71a96360a198ce3b0d1504d63268646819b1df43c180af00020332092c39506620f1409a812506ce0dac1b7834f12d2268c4d788951352374c391851108fa11ba1e2c3c5066204941b3836b06de0fa44b489a3135626bc44a895b199621f441a8b83119a05e462c815508b10fa609a89a8878b04d44d4836f135e04941b3836b069e0f144b4889512b6267439186ef0a0e372a1e2c9a3066304d41b5836f069e13ac21e85631082211c4d78dd3131a26a44ad83e9133a0cc44668179176d0cc668e8879104e142c25787e110f621dc391857d02d60c545c68623190e0bbc27286c70d8a) (q (ReplayFast.packedGroup 6 0xb062d58d22857719b4142429f81ca20546ec428786d220ea141c36d129d06b60d681770d4909c62aa854684df05540d4426d8676377c1a0426b84fa09cc2e8862d0d4e194a038c17b00e109462b9851f106d092e0a484c080a7193c27080bb093221cc13c8bdd0c6e014a121c00d052a085c625423f9c7206a211ecd59035205e41014239964e11b211bc1fb160508c6394834484471e5c46f813d032908860ae895505b9083e21b8bc11521082e0f6817918b1081e1ba895283b7026c07141d98d3e1d0a0afc5731745051628f850282772fe4437813a823f047c4c5847712f1047e23584731119045e1b781ef111d041e36c8c5a820b190c47985070a1a23e207cc47709ba2b7207ac51b1c2503ce0068d3c81e308ac18440e5801e349a070c5d714b502762f9830a812706141b68c2881230c640a286c9169d023e2e685cb106d0196032894680cf0d744f240658e52018e1a48968809f255c23e88a280870cc4021404783ea2cba021c567107901062908ab880631b4c72440298ace16fc2c7850f1419009e10a827304ea194405f402597d60c22010c2c9058e212200fc4b509661b6a004c4b5096603d2000c001157e0844004401b82862382004c001157e12cc25b8b9f096e12d42aa855700120d0c15b82e506820d9417b8ad10036092c530401b80362b7c572838d00022afc1388af9003e090457a86870bbe088a00fc001157e00d400d8adf15ca0e3425984b7148a007c0af8a93031e0b1c468401f896612dc27a84e719b1002625a84b709e613d415c8ae300122ba41918ae5060a0afc17389b0801312d425b82b9003e00240108a6080132b8c0008abf09e613d40128ae5060e0afc11a8008803f12d425b82b915c6007c25a84b705722b8c0108a6115ca006c56f838d004a000455f8009046a2b4417489b3072a2aa2004ca4500022afc57a8009138612cc27884e707f60ff421185d8804b006c56f8001157e09c457c824115ea1a1c572838d04662b442ef82e9044500860008abf049612cc25b8b9e803f0afc572401b80022afc25a84b7003629141358a6104620a24145821115a22b9400f82b90d6a2b8c02382bf05d2019c44c401f803629140008abf04622b44022823f15ea08441358a61003a09b457c85570aaa12d425984b706820d0c03382b705ca33cc3e087c50ff21dd41d0806515da0f4c5ee401b800208f455f4015823a044c13b400989660102000cae500022b44162801515be0e3400d80090f721ed43f287d305062b7c010801f15010086078823b1489007e56f838d00aa17b4117823b05ca291418e80f70316063c0ec8a6080130b14004401b802a2b7c1c682c515ea16f410587b50fa6006c5fd8af88037007c00d8aa8803f12cc014802115da045c530401b80022b4400f8a45009e005456f82c515ea16f410587bd0fda1dac3dd877d096612dc00d8031004a0fbc1de811700322bc42088a61011203e4057401b803e291400a8af5040e2bb41398093005604440708a93004e0f4c1ec8af1084a006a013c01515be0b142de820b0f761ff40008ad1096a16e40138afd160217c46c8401f802a081c6d4401580c6039404e8afd0aa613c400f838715522ba400a869f0e82041200fc00115a2027457e8237148a17c425a84f109e6139c00f86270b6e17242e885d315ea2c0438d8aed07f61c241ee89f8803f0004568809d15fa08dc522801f058a081c57c82090f721eec13d87e50fd21dd411c8af501221a1457881071502010c07985fb041e023a079c34d064212d425b831f09760b945f68046812300045688237148a007c16282090f7a1dac2e080910b4a1902072c00115a2027457e8237148a007c2f882c5040e155c2aa84b5096e1a7c33986710e82189c5748341070e08243dc87e500c6011c15d827b05ca0c740c5818f03b10276031865500022b442a984f1046e08e457a85dd012219e433f867b15e22be40728455013903962aa84f3155200542cd87430ebd027655484f109ce166c08f84a9095610841fd4091858a291400f8ae10f7a1fb42de8207096617f42ff870907a60f7c1ee8b0115e22bb46b483b5006e0942031c3971551011e574838709e613d4571830506460b9c4ea404187a60f741ef8aed160e2bc2012c031096635a468983bb160210442e9870915f21a1c73085fc8037154c278859b094a1a742564001858a000425980090f761dd400d85c70b8217142de8aed15f22c0457a81171cae29845228021008a019c032806307a6063c1438a928037000400d8025002a2aa2012c02514c2006c049821f040e091200dcaa9001208841748ae3096a0b9425b82bb06421ee43f4801b15be0e341a6401b80360094530826f15f202741218af48037002400d8aed00522a040208afd008e00040128a610f761dd4522809101e603c45788aa915be0e44350874101c9024604881db00c508860128a6100121ecc3e1829f148a0114110429f8442011c0498a80844f00b44aa4025844e0092125c1c91525089e25984b703922a4c016815b03422aa2012c00900362bb401487bb0eea1df4000821f148a01140338065155229141ed8af100ce00a410384b3048a047c00a889115020e74648401b8f7a1fb43dd87750002081c25984b7003629840108227004a092c5224025896a12cc72b8af50bbe0a7c578802507a6) (ReplayFast.packedGroup 6 0x1e845d987971aca24ec4878193014a0e6c361805d09fa18ac38d825304b609cc13c82110c920de44e245dd8b7a0dfc2ecc87f12210b660be86f7188e0b622e6c22b048d039e377857d170a05cc073437f8b7a0dfc1a583fd128d0dfe01e89af12b626a401e85bd06fe17146c588cc86ff1bbc1ac845f06fe1ce443c8797119a171e28685f88b8b1bbc1ac857d0ad612bc45e850d02d631d42fc83110b831e4c3ca834b0fbe31344108bb3190e0bbc39a87390bca1ac430f8dc48b7b00f42dcc3850ebd0ff629381f707f9169e32888448b0707b466d45598b561824414455582a2345a01ec03d1355076637f872906e6076207ec69f01f90fc60c284e8873b15ac6418c371275042e703824481fb1d9c07e810b04090e2e37f837707e103f663083750a0234aa03fc37503860d1201ec7450e8e26a44d1807f007a0e1407e8203073a12e41c58c5319d604dc615837306610e7625a8cab071503f64d1807f007a0e7419885070ad6163c41988550a5a1bcc1c2837518c2195c32a80c1112a0a0423e868f01fa17dc0e48ce710910e7601e89a300fe12d40bc85070ad6163c419885510721e2429686f3070a070c394837518c2195c6248cad0caa03041ce889508fa1a3c07f85f700ba1c6c2aa8d58873b1d9413f82110ef235341ce806f19d901fe01e89a300fe12d22aac13d18810cc61c2834b066101fe3948d030a5a1bcc2c284b90aaa0e2c0be8373155630ac18482af056201fc66f813d02c2212401d86c309fa1c6c72482531b1218cc5f58557068115566558d030717141c2b5858f105a2f5c4888b8b12b5010e55181ca807b1d1c466803d0716010c2ac438b8086050c286838b187a139c2c1438b8aaa24321c3cc7108f60632021c385040a1bcc2c28387071606141bb8d990bb6079461285570182169c22585030a520d1c54489f113d2010c45345a781c60154184438b828614341c54387870a0814379837518c230fc5c78dfd02ca169c22181431346218c1888387009e2dc22d3c375171e060c6fe81db1a9900f63a3803c897b27b44f48d6f13d500f625e803d11990e2e26e82c7987a20c43cb83471662252a01ec1430a1a00f44d18c3d10621e5c598895a84ef0364588403d807a09dc2cf403d89723124163803c84ef12e40a184b5007b0ddc37981850b0a31240e187291a562e3c630815d0206036408580d501a2043443d82af00320e2c2ba85a50ce22f0c3138277007a10b22d2c5f1061115d62ba84f687172a7454b838b153513c61a389f289bb0d1c4b344bd8e8e13c426e88b9097a141c5ce853c897b06dc46c83570979137627884dd09550b1e0a482c689bb13742cfc34711c113c63a384f10ab2050c286890d187a160e4188797166224122acc4f10ab215c61a589168ab313c4486868b0d860d1c54c896889e3139c3a3854509e215566c589e28a8b0d2c4e544f1868e13744b344e782ce189465a44dd8de60dcc5558c47186213bc2f884c10c661992260c6cf0c5639242db44bd918212ee6ca88c6896f0d1c48344b5868e25a2255c34b11a912a66c280dd00311296546824e89230dd432b446d83e231f42778c6888c70d1c4b2423181be140a05cccef0ce208c420386270171113e37d8304889b18441088828888f021462544338422292c212ce2504e9108e0bd81b087fb084435443fb815620d21f7c5590ab60cfa1efc1ef051e0f621eec0c108c50f6e111891e87b30dac1cc43cd9b2630621dec08115910eee296871b035e08ec18443b78ace36d211ec0850479026e27080bb052612640be864f10e609e45ee821b010218f4091814b05a6026c73b8018876b16243ac43a18f4e354a1cec07b04890e46108828d0ef2091c0d086b2871b124435740bd817a2caa1aec465193902e65fc80b9085d02ce0598cc0868713fc695419783de1cda09fcc4514de065c643813f05de1c7c219808c866b1e5c24142fd8e920da4555874d0cca18c461882590ab607146778e0715320d7c34b8a5085b331ac675429f988a0c443f7426b84fa09cc58e8a3e846f028419a411386d60ffa00ac56f0eae07ec5ec82370eaa146c5628295002a0384089826b041e16ac2d6808f053e34ec58e8414853f0a54414426b81c21b6452b8a50822707ec562851b0ade08dc00a80e10eae1d5414a8bd9086e2944089826a81cb0bf417f8bea81c32f7c16c401583f62b142b787570eaa0a541c88bd9091a08dc28d84b30b020e341ce86e5053e07ec56282370a3615bc14a87550eae0e341ce86e506860e445ec848d0966160407080e5102a0d7400a80a117de097a070c1fb17b22b1411b851b0ade0a543aa8757071a0e743728391091a12cc2c080e0853f093c070cbdf053e03821c8c757046e07ec3aa851b158a2b6c1c68295182a0e421cece231a410e464b1807f02f6093c1268bfd01c10e362b7851b1afa023c107437f800a26ba1aec29503f61d5411b835d0ade1d5c562834317b21234259858104ea028419a839886bb2f64246856f0a362b14259858117be388c0708329053f10dc2da86b9053d0d0e28d8a01163a083a0d5c52703da05e40d543378ae22e8a06fc05709e2157c06f8d3086632aec4e0431f8a26333a18ec6b70e050c2e0fa8d6285d30aac5f842cb8c0616da0d2c5b30e021f220cec1a519860672163cab3127d0b160428615049d))))) (q (q (q (ReplayFast.packedGroup 6 0x30410280d1131a0fec44a416f86120abc2f980ef0da62ef406f84c9047a06bc0b78bea82e312cc1a8857302332ef4669410f88b606ac6f240d186ea2e3c0c181c30e521bcc63083510ae61e0c3348d32804b000401280d1021e121c0f8845f0ea214942318ac50ade04640b883310dae308c0478ba082e3255c4eb89df13ba276c1aa8e1d087904661a384f113da27ac4f483591c99043e43f87510e620e144ce811912ae2ccc2c387510a4a15bc0e1848703d207c45ec8ac508be19cc43f86d7184610dc04783b3050a0ffc0878bff0a02392208cc1f1158a121c22f875106b204641a589cf138e271472689c2823307c42c387510a4a15bc0e1848703d22f6456284b308be1b5c0708c23086e0ecc1ff823710c2046413d40d1800205c44ce834b119a03444a34171837612d209fcc3d10621e5c4168c4d0fbe144c3778359062205ac09f817081df1bdc28f80ee837700044ce89a30696251c61e88310f2e312436b821105c604f40dd895a804b009412bc747135d07a62598b1d0c5106ee2898b3082ff05fc00c4025804a26ba0d5cd570b2105fe0a6870c82eb18441e1871a804b1d1401284b481ff11644b440d182f207a40aa8c58804b04bc0128d0301a205d407f84aa82eb0dd43798c61030a328c2d280d902db2f0c6a640ff8a8a256c61e88310f2e120c4a340d18e520dd41f881c3195a1b5c28f86f31c921c9c145821107120914088827c804b121c00080d10e8a267459b802502f207a46288864804b147c25984990b0e05b40ba86f7030a30fc1b88ca301fe0424012860f07f105d64d28175119e05044a4417592ba233c0b8c3111bd105b60e185870dae15cc1a8851f09661844396871b0abe101c37840d188de03442dc859f025e0cc428f84b3185a1b5c09e84cd02da07040b8838b045232920b6c13d0de605b40b8c4dd0a260b1a0b6c587030a0ddc1c581e701b22faa097c001133903462dc800101a2147c4ce40d181a20dd407f86f318c2161c0978d4d040e2f0c2d185ef133a12cc281818302fe341415b8ca50c9504be1ba80ff03861bcc63085870c62061443d82af133a15cc70985a510d9034605d80d1081209645d840ff81b20d0c13b40c981aa07dc0bc8c5100ea00640a881aa800300044d5409b870a1d72044c52b091100060008ab4807b020424f8d4e800303fc3a8817501120af412b80ff0ad612e401e86f7000206dc1ad84dd198e1ec45c48c350caa20b429d87210e3e2f5c26b8d83018205c40b680c90136199c453853113d903260608b89105e202432a856b097227ac06489ed08a627a4545885908d604ba000c00102ea12da01ec17504ae000401e825d064a0dfc0dd89d686ff06dc0dd8d9513e10976000817504ae06ec490417581fe1d4407f808902ea097217ac15104360b6a12ec257000224444d181c98a0e051e341895a81932e2441788090ad6116c32d80c9097e051c0e48cf9073e2e9a12bc03d135d05d60be86f7054a0c1c3b2852d0c221554114822b0e362fe400c84c10daa09745df408982ea03fc12b80890b3e35c43a884dc811305d4044425782ea000425b4175800200f40ba825705ea0dfc6b884aa86ff000448842f582ea0bd415288cd162a1a2a17ac175007a000412b858906fe23746b8891c84af162425d417581fe05d43a8854482eb00f407f800102ea095c3a882f5070e0eee3618a98870f23ec487881717ae376c49542f586b6243212bc0ff00021d441bf89e282eb1d44518400181fe1d4400084b4811300f459b4001870e14b407f80010dee312404486110e361b0c4248149128d05be03d8e2a811331242a24001956a0eec1c380ff007a26bc4d18b89105e2ecc3d0882d189a1f7c283876502f214b42c38555112a256c30883210ad61bbc1ac8c450a7e1c840548211051a139c123844d0536087c11685f305ea00640b7817501120964000876904ad0f0e37a828d08990eee237838781fe1d4425a8ab5070e31244ad4387919a05ac1888cf5134500e601c827c867b1bdc67e42538dee05f41dd42098dde0cf2034c17b00d206c2097c1c9083503fe07f84b4822b17dc1c340ff93522ad401e82530b7a04bc29280ff12b61bdc0be82a50aaa0c1c195822b04521b543678bf9151d03fe44a89af01fe0af42b584af070a0b941ac86ef0702084448881b7123e34b419e881b0f3e001405487d1130a142423d80e709ce0f0c14d81151cc61f043da820916ae166c5bd40ff8eca149461384a302f207b4105834f1aaa054402e843b050203044c284a908f6265c07f84690f09139e10882a38656203416d412f919a2ad4129812f112a31241528911162a1e92097c321007a12bc2738a3511fa255c2be850d06b21bbc2e3816b062231d43c987950f2e0e743ef8c4d10422ecc2e182ef190e17941a586b10a1a15f42b584af1b8a1b2c390885b0e761e7431082a3025e1502273c8cd04a600f44d784e70502256c1ac85c7062222ba273c57d0ad612bc44188a30a1a171c0b5831118ea0d6437785c0897f2e244178bb30a0e21242d484be8977240451884e712650dfe1ac85c5036e362c25d41bb8376332409689e2837724ac48e81bb1711094e25a85bd06fe2d142de837f007a14944d782530bb90de60c3886f17f22b62129c35b051623341a581b70dee15ac25c81430a1a059c6ed87a90f56) (ReplayFast.packedGroup 6 0x1c0404e40838e9600364d480450e0a0e143ad800d03da07dc04181b301730a0402280b9122106ce022888711462a245e840b997a2256a050c34b1135020e022800d0e0a0e1425a872903da07dc2b7851b0b0212cc6538aab06e61bfc1f9817d0bde33f41588ab902a60c2402d8bf90abe18bc222400d896a080c1c280b901d607f40e1856f0a36160425980450e0a1ca41ba855f0366166c050840b081a06ec041800d02ae32dc08386d11912362463040838b0215bc259855f081a102c28d8e0d1a0a0374652808283771c1425985810ade07540dd40a183861ca41ba80a0836707f402b81b281730e14022870501721d6a101c38517ce011205cc0b91129015e1ba81c30e5215bc2598057174605ba0eac1c30e52328c27b8aaa836707f40d981bb9c2e081a0d9c729038615bc28d85810966328c37f8185046102e60f880b9119a04762b7851b008a20443d58b8b122102e655a895b017213a40c381810ade146c3b9811c835f11742b7851b1b8e2b3a050c56f096616042af80a10681015e2c0856f0966070c394855f080e10241ba851b01ee341400c8d2b00ae2f1464481758db22b0a0b8c3390abd04fe0e18cd0825f023c30b40f782ae192a077c14d14a902e6394808d092e15bc2748187054a2aac1b98c31045602e2046c4970ade12cc2028337150e07140598acb17f1020e25980df020e2bca040c62b098e140a022c001135500f647f8cb5125d00961268609059500166448c60800300043a8812f000a1b5c55a4005825e00040028ab5096a14945d08a91086e00ec2c08d410c0a1bdc152862b004a061c1148306803b2ef40d985b6800b0004097801d000900965fc8170803b15bc5388ab4800b2ad404081b7025e000436b8747152204f4002895706ae2e2c3d487ab11fa28d43d0879706222cc429a8b050322145c29981cb01ee0072002c12f000200943a38081000a0c9411b86d71522055c09e8437036e2e2c3d487ab0f421e5c01e83d3099a011429a812d0a6623844f581cb01560072022cb8b0f561e5c0b9808301dd00f601e812d11c234644f440058dae2a4409e83850e8e06dc2b78525000a2f640fe8045011a1f544f389dd06b615b46c187a90f42072c052811d85160844135408d808a1b5c548813d099a1f544f388dd13b60d6c28b8d830f561e5c0c9805d01760a2c1088a7b0245011607586d71522055c09e8437036e15bc292835717161ea43d587a10f2e047404185350a66072c052813f07a6233400ecb8b0f521e840db83570a6a14cc0e582090f561e5c188855103220114046801d0f7d04fe070828b04d5020e01e828b1a82020c558411d86ae2e2c3d587970dae06dc266803d0a6a082438e8659023a095c478411d97161eac3cb8b310a2e261201ec9011a32283a002c6d7152204f43a3852508ae166c01e80050faa279c46e88a306b607541e289df09022772002c1b70ade0d5c0b98b8b0f521e8400280ef0a6a082429986590396029408e8693115a285208ec0e104d609fc4668175112903be45b83c5143500161ab848f19ee03bc002820881df22dc4808a0f0502219a01ec59b0dae10dc54881570ade149424e8497007a0ee4070811d0b5a16bc61d403d886e123424e8497041e361c52385ab0b5a0aea000c001007a06bc55a899d0a3e1b5c3088ba0807b2ad40128385007a080c00080ef03760af41a382550e6204fc0db835b0faa07445eb882d047a147c36b829f0ace35c42c785911106143c239828511c90a7e3ea81b706b607443d587e10f2e1cc41c284dd116223ec4f183110dde2c841778a090536133450b83c5027a2bac62d423d945208f44f0413f827e24aa12ac29f0e8a240412a8a30853f1d144994285899a23b2077c025070a00f4101800101de06ee4ce852d0dae05543d783e903521afc0dd40ef807a02040778ac1196a2332077c8b111f628b44f1828106222c12040c025122100f655a812f035e1d141c286d701de04bc36b81af050a05543d783e919f602043078d5d00790a1601281af0e8a268c142825511990a1615e8745027f0d1c09f41af835e2ad212ec33b1bc20d0212bc4b30ae6082e242840516462e8a0d7c12f004a0e144d1820b0ebe1b5c72387af0de606bc0b28911036e159c56081d117ae20b429e85910a1e26a42388c0b1405082e1c2820b0ebd09566b88255196904fe45e891d027e24ca105c025134604bc488820b119a0d4c65a420b84ae1b5c28f820a84af1b5c57f88fd11ba2e2c5eb882d108e3584472420b97420a941b984e90602061c11a82e102ae2b32068c167062d0096000802501a212d44ce8257156a05541054257933a095c55a87511892233454486d7086e2a4409e889504ba256c1ac8311053e0e3c29f87f10f4209ee64f898c84bb0e9c4ad817586b2219c4c2416f93422e5a068c4b50386034439880250b0e00041c2899d0966147c12e817902ea256c37b837119460c14281805702dd05d655a82e50a3e1cc41c286d702ea1d7a12ec025070a081461f895b01a2268c190825d069604fc255425d86420af409f88cc847b0d2c09f88f681a3034425a4237868e275a0d7c51f0dae05540d783e883772dd438d41af8f5e2dda068c001004a26744d7851f0966161c1c286f3092231846a689a30356140c0bc80d08357015c22581da81a31d1454483850922)) (q (ReplayFast.packedGroup 6 0x2ae064873100020e143ad80e5112a24440558cd7096902ae29381ed0b3a26340558179008a0324398838512b616ec18981b1140e2cfa072c00101921cc41c2875b000e26742b5804501921b9c1a580e5128e23340a1831b068e29dc1dd896881cb19e40228007133a142c06486e706960d1c466895b06360d646a48cbd02d603943c9876f0d220e7443c87df10d6346c6a38c870e221c842f183d5108503ee46680df991a0112064c4b5008a03ec06483851b5a076a064c34b01f6032466b89331956245a064c0fb01be0d2c1c280c90b062442064c8b71266274c06485ba81f703ec02281bb000e073c466831b19361b0c54c881c839f06dc0dd8ac10faa07443d58797119a01142858143157903ee0fb80df069603ec2ec889b07e2221a07dc1f7039e037c44a88cd12b6244402286e90376171c3b7886b0f1617dc18d816b073a0e6c39481f106ea070c236876718fa37f407d84ef09fe1e0c2ca83f513522a544c241f7839e080a0edc0df1129073e3a589ae81931d9406440df81be03ac58589ae81bf12d406f81bb135e06dc0e680eb008a142c1a58007070a073c1b98947054a32ac65386310cca084454c8c9307de0e240e2826105b61b0c131813d02b600ec3d28431175a23b20e7c00d12b5037e0dd89af096a2444075874b15121d2c0e187290b0603ac1a580070b02073c1f881850dfe30fc65188d502ba273c2cc85970b36037c0a185030aa62a5c5508d4d04c6098423a842f1389073e3a583750b06353410389a912b6096412d80eb008a0d2c3748313128e0ab415588cd0f3605ac1ce8985073618fc291860d143a076c00c8d2b00fa37ea0ddc007133906ce6dd8340835f0d8c2a8413f8fea0112095c36d185501fe394807e803f174400f40098b96002208ec2d5130d04662b5893a820f00dc6d840fb8a9a103a07ac5bf00890006382800081cb05ac09540e18a2a0f8a05cc5b30dc502861b98c8480af11ec48c401d8a1e13aa006cbd10089001e25a800d003a001c64b8c3f008a0e145878570800f003400e8c3f008a0e14003831b161e22f2003c00d003a30fc5ec80450e0a0e140038b03158a12842468b0f0eb62aac32a8927124a24b40d78928800f003400e8c3f000e015c022401d808a0e1400e80b9014236b448840a1800e00342b780450142228c44384d102aa2e2c36187ab104e2a1428a869b115102e600e800d008a0e14587891d023a22f200ec007001a2f640228705070a007466d80b8803b001c0068bd90ade160425980450e0a0e1400e813f01731d6c250889480af1364442401d97b2146c24a8cf7092e1d6c02b80e4800f003400380b9192e007419840b9803a011405c828101c20d1c25b8bd113ad0386003800d003a020c19840b981c226a201fc58119c233dc5f5401d870a0034022870501c21d6c00380eb17b215bc28d84b3003a00fc0be80ef08820fcc1b98801094e20fc602403f870a0034022870501c21d6c0038cdb017226a200ec385001a011438280e10eb6001c66d8bd908ae146c2598ce119ee0d2c00e8cab07e62aac2b889cf1386271c1df8655050217ec3b6401d870a0034022870501c21d6c0038cdb017201144ab892d1416288437485371715001e25a80fb01ea0e14022870501c21d6c394856f003a041c15284e906f200fc46689a9000e2612083c0e1001a2f6422b856f008a041c0dd89dd12ae073c00389df0d26276a083c04511fa23741408bd0803b0e140228705001a03ac070875b01ea007448840fb870a0114382800d01d603843ad80f5003a146c6708cf701ee041c07d8519023a04645e480eb11b622cc4ef41198e522474152837909d103ee0228385001a1c14070875b01ea146c67b810719c203ac00e8bd908ae15bc47288f1117a23f407d80c716be203c21f8ad711b9041e0ba851b01ee1ca42b7858109660c4c18d88dd054a1bfc1b986c1036503ee472871311f903d61c2800d008a1c14070875b0ade160425980fb027e0d2c2b884ab01ea273c4e286931b7a271a07dc51b008a1c141c2800d01c21d6c0758ce119ee039407ac045069615c425589cf000e270a072c729038630fc63e837503c6385c0c181db06890386075800d17b215bc28d859d09361a9c3568ab501c202362b7851b04fa09d404b8ad2810705e4230401d8ade16042598057027d003625a801d156a0554194856f09a21b4436c8045001a146c041831312b605f466f8b8709c6305c04683b88107039400e8ab502aa0ca40418211109a0a6c152887712b5039600e81ed12210236152856f0a3616042598bf90366114408c80e514bd007625a801d008a233418d808301ea244200ec045119a0c6c55a81f1011a03ec4c68ca30ade146c44a801d01561b64083843702ae38a41d589851a7e018459d40fb82ea0072046c95b03e2011404188cd063600342b7851b06b220443f987a310f2202c1c78c450a7e14cc29d8895011a26340558c9f027a0ca4548839b0d86106c07d8660811b1b9c28c831b070a02346108997130a0f044344083810626ba0ddc56f0a36011440887ab171506ce1528301045608a45fc8118803b070c2b7851b0b0212cc152818506e20074395885681eb011428c81b7100a0d6c3618d351b9d02762b7851b0b0212cc70a80f50c562b0c0e2818100390236228855d038602340fe401d803a) (q (ReplayFast.packedGroup 6 0x5ac2fb802a85cb09dc3a9802504220a5c39189ab0dce1ccc32a8135013205ac52586c31aa200aa13bc2a9089d08762d6821d0c9a10520f6c21705c505ae14b821104ea292c04b838d0c26379c1d1409984220a5c17182dd027a04dc1548135149609d405280971636026401981ed0c6e072c05f81b5162d04564d4811505ca05ac1f8828905a905ae172816b022a0a2413b82d585aa2332170cd2918950b564d582a78596256a13bc36f076e20bc3d0821105121bfc0c28305055200944b482f3037216b420a86510ba2263453482e2800b353412d8207055a183410882e30d661b6472e800482d70b8461e88310f2e200c4138513022a0dbc16a8289042209dc153816b059622746a68729040e0aec12d8a53055a01742fb860d113e11dc26d83e50326137c09e87cd0e1505ae1b7874904222284452816b1a9a1ca410382bb04b6294c156805d0c1a064c09e82e30d66172c72e8be0854f0fc445342778e920a2413b88b50596228a13bc1b906420dbc3a4821105121bfc0c2830517c6009415382a9116a0bcc2d684150b92169c2e8824f11560864238813d005a36cc13b8aa285e716dc177c7250a8e18cc3138274859730f428986e91bf21b0c16542e58e920452170c11506de35b444042d586de35b2165c831104e0c546048622822b162408a41cd89720732065c0c701950a4e37a85a4835b30cc0d6419d805a0672029c29300a5033604580cc81731bd405c41d58b0e0752087c565021d0b1e61e88310f2e200c413882f176620b4289857908ee17ec63d818d05550a7e10d82e3006609ca13fc45b11dd04564d481150eb203f44668c3d10621e5c40182b704fe049444a829f08fa1bdc5f18c0b04220b8c4c28d290596018463882c7049d045608a89a8859704f40a182e30dae2672163c5f709b504563ac811501fa233415b829f987a20c43cb851312b626bc0b582c7053d04561b583df119a30f4418879710060adc37b8895181a0a241088be3130a0b8c6948061027a093c08a8b3c858f0844171879905770d9c1088289189629ec15d429f82d630f441887970a26159c14f820d04220b8c16e8a63027a1af46388c0b12c10a7e445829f11110aee0c18d2a856f1b0c36b868b13390aae2578143023220841eb819285173324145429f9a12332a146c1431179090e03b824285171a0c4eb428599922442089c1ef02250a0628783cc84ef368c42e42638dae147c5d040f982aa03e2130c5110a7a20b412bcbd704ad097e06c827709fe079212bcd5312b5063e496891d152a249207cc57315cd015e23d8061104e200c3cb805681c303e40c78c73185d015e070805680931ba4024423d94a208f2026c04d010d01464f689ef0cb212f2026c04d00a22f1212ac5f71741092653688d5061e2372069c9d7123a1f744f3400781a6001a11ec437049e09141f685ed17a908e653f8670846f091c12285e70fb508c6009881e844b1adc2eb420f8bce07da0a2c4b30289069e0d3819f0a05080e2c38d80840334140f3402b8056093a0fec3ed17bd07de2218bc2813f18b431b809f04bd07c621b842117b107b631a872e81e3018428b88030f2e03c20edc159102a290a015c02b112d07661b58d6a839f07bc61f41cd9b6e23fa0c0ce151c26060467f41bf84721a220ddc0a507b906ce5fc8019177a25c20c5c3630a6904fe5de81b281fb04946b640f19a3e31c2073c3671ad90346000897481571bec1588ce2808314840be804118b61bec35d83048137000449c4049861e34da022c0011189009638080f0800f21bc48540018002001c1c28761000e026c0c58385004a08040228b0f122100961a38025015601241f889688093039c024809b128e0344488404988b225a4055802500ca350c34c809b0316001c1c281d9194630fc1028109009103d610a8558804b256c0df80e701ea20c43cb882d17ae02ac04d80450316001c00083851bf22e2c25886c300ba04fc1a784b512221ca42d08d4d03861d8412d8cad01fa009209fc09b01ea20c43cb80450962017428c8827037617dc0b586e9105a1f7c18d813f05e609fc10f8248837f039c4ad80f510621e5c04d80450a320c344a341bb8dd20c4c388409b813612d20d7ccab12b5026e55a80e7013603d44168bd71716256c15288cd105e2ecc2b380450a22003460e81551339026e04d89108193085413e409b8192000400387310135032625a80e7119a03240d78cab156906be07a882f008a159c2888b39054a2ecc60e84e702aa28aa064c0e70156032455a81c30e520dd465680f51062209c022851112b61ba418987110bee0a3407dc211048d039e00389a281cb31745ef40df8cb20d72064c00700022f6a055c0070002026a024c6ff19c6093c15882150cc5003615284e6800f03240558045070a00346d6835b000e03ec4ce400d896a225406480ab06b601140db81bb0ad6142c0068ab5054a139c1958c1d102e1b0c09e84170f1a2eb432a80c115de2a7c4c6400d819202ac1ad81b7008a1b9c0038385001a36b4024400d92b6032439880ab039a0e141c0800701be01140008313035e003410f8ab504fe2a241c8838881bf0d6c0db80450dce01264ce87d5095e142c06f8b9903a22374390871f0f560c4c10481af01ce209c2f080490e1e089436381bf0f8d02ae1a580e50a4e02ac4888c79128d) (ReplayFast.packedGroup 6 0x238400d8d0d02323a0c1a680230fd61df4648409780f206e45c4882d105e2f5c3d08bb3012e24cc4808cb51a1a059c0a181191aca0c8c01186190195025e5c4882f17661e844168c4d037201e42b38cc90e4622f449684390d1604646b286590f9e100c2e18733019a1bb4375882281272e244168079125206f45124079801a034202ac15103d9011600587e68063055436b83e90f5e33ea013c42504f90036092828903d6003200ec5b30582298a006c001001a02644668c3d003a144c0ec401d8b1200740068205187e01e404c400d919a02642898c3d10621e5c186895b119a02640a0800d003a00c403280270e9a0dbc0e187490b0e061455586ff1946024c1588d4d071606ac2f88cef008a07dc04084b309f20754281811f098613145a982c91699009e00680310e92233400e8c3d105e1e8404c8141012e0d243a680d500aa27ac64f83e7036a009a02ac055133a30f4418879702821d341a488270ae627d461c86c3099a27cc02b89e880ab0d2444989f4806b13b437c8ab8804f0194144836f030a350c0f3838b00aa3a1404d80350572005c0088b95004e16da01ac5b512ee168c13c841501b600d405f409b8b6619ac0b782b8806326bc04d88cd0062037404c404582ba1b7c02282cc81bb0d9c1488c3d10621e5c289830d0282070c4ad81850ea600944d580ab063204fc0c88609042a36a2018c09b001a23344a38c3d10621e5c289830d105a16244ad89a91946030406f899701ba036c3ac88cd187a20c43cb8513061a256c0c28367001a33fc01882af133a057400c868b0d86084c16640d984b209b2018c51f09660d9c0e18587030a1bdc18480ab0be600c409f40d5914e02ce1a4889a8137018c04cc00d128d0206259815e80db05bc6d74045842a04fa00ec04500da0074000820d0165011600e800d013201942c381851a86026c61f8ca3021a036408180d5008a030432a858900021d8408a8695021e27ec25986ff085a36fc1d78be90102198a022c01d00da000406a8045187a20bc5d98141133a20944b940d58136328c06c800d013201946a18377030a1d14149816c81670074022409b80da007403cc00112bd01b6006809b003b02643a4874d003a01b403c851303de30f404b883118fa1e5c0b2830d1b4a256203cc09903de0a1c006806d01320dbc3a4874d003a07bc6f782b500f2045c06c855b0382079462f84ff08aa19d405989cd137a201c19640b3987a20c441389b913a201fe54a89c280f301e4036800d03de02641b78def056a1d3400e8c3d105e1d244e385670af227444df89c5049206e42008b6716d22abc197878e80f3003404c874d139e07bc04c836f04be00343a6801d187a20c4413806d0e9226e44e889c704922a542328b6d0926270a036c00d01321d341b7874903de01942c486ff0bb631546cc81cf1ca20b4432a80b3018201b41a489ed021e27aa036c9c7021e271200ec0d503c6003404c836f0e9207bc6f780650b0e159c2c4806d020a070c3b38c7d032e37f432a84ef09ea13fc43e857511ba23f400e83ad00f237ec1fb85e7041e19c46e4807e803b23c400e830f0dd2060c472401d91c60074475410591c20d240f1406d81aa078c006809906de1d240f78def00ca161c12f806d03861d9c63e8cad09de13d4089899d02ba1b7c0828149039a2d3c0d28b5105d62d22089c5730c5e08e4709406d83de02641b780d503c600343a48def056a044c0ee8e0b074e14742498159005a0fdc03684ff03c1077606a88dd11fa078c04c87490ace23942c58831104e23fc1878b80834b255c23288d6822726740ae86df029207345a782bf169503560f1800d01320dbc3a481ef00ca161c2c481850dfe176c62a8d99039e3944168855701660354082867d022614740ee83c9156d044e06086550ace2fa428185050b1a20b40cc8de311e104164ce8105176a365a06ac0d508e209fa06ac8e908ca239a059c1850226394406a855b0aae073c0f78def0b0e02cc1d48be90a0614bc1d8843118ca189c0d28e36841b144c61e81d990621e5c0ec40998132034208ac00113f90266006809903de16244668115043a30f441887970a260c341a4820d129504560068099119a08340f78589022a08761b387530531045608a8948841b073c07f41058ace16244ce8105039a092a0f1c00d117d0766186894c813302642b1418388ee17ec27d4097987a20c43cb8513061a025a08ac935041a24da04cc1ef001a23342898c3d105a20c43cb809903860d9c0e7819718da078c0b281830182045418689430182252406f893c822b30f44188797105a144c4ab81150282064c02e81ef07fe0a540b5c213189504564dd80df1369026646683df001a0e4c0068935012f0d244a5405389c20e9c029400d801a0342030c52904a9003608a8297001a1d4c16a400d822a0a5c3a685870ace0dac0c281d9004a1d4c13b821d120228dc2898c3d026a20bc5d98061001a32a44ce406194960a5c1088275012e240461e88311006209c41787a10a2622dc2b380990cea1b0c0b5802b141e17dc23c80611931087608a829703b20dac0c2874d0b0e159c4668513187a20b44178831189a1e845d98827043a19946518c31054a003412c8055183a32944ce421d84ee1d4c0128211052e087417289f5026a02642db86e7149609d436186330e16)))) (q (q (ReplayFast.packedGroup 6 0x5f4095836d0ae603e42688c9704ee04741cb82f2808f144429e882d17ae011a000c00100be222c029801a80bf000406680de800325a404d8511014a14f4416834904ae251c05288cd112a32d41a781670136144429e88310f2e006c000851d1c160e9c2668493027a02a2000c09b1352144429e882d17ae34340b388310f2e200c41787a1003615cc20884b90ace00044c285fb08ee030c741819302d2022c02f80af0ef61ddc3be87fb0efe1f5c0678bf30782153c1d283e0814b02e404d801b00f222f404988870b7e20c441380a5123a30840c740a5803615cc1b680a50a3a382c1d384cd09260b5c6508df2814b16fc4188797100601e449681b90a221c1400d8567124a2b742fd8477031a0a540618db30326029402e877916320e8c115837c818711dc2fd8add0a22038205cc09b0e0a0ed2054c19305ae0174672409b80c61d244d5406780ce00f2031c9af01be33244b440458a3e0602010c211051201c4223401b933a01140a4850701be2ea4052801b0ace163c01088490d921b0c15e8063119a26ac4ce85070e9214b408183650c561bdc0be82d9067a1c6c18483970172392411a813f067209ca031c063008b251c06e874d133a141c00d80cb01ba1d2404d8cab01be04140db810f02e6342c4d589a9018201144c2847f131a369c09e8aac808b05cc4ce85070ace006c2c786e91a16030c06281b71b2a20bc3d080a91062209c41c80cb06420004617865f0d860b9c532813d02620112087c0cb013606bc06e410581d62bbc5898d0a81bb267428380dd00f2159c488810392b6366c4d740dd933a141c2b3858f105e2ecc06e80ca81ab332450740cb928e25a406f809b199226bc3a68289133a141c2b3801b0b1e20b45eb8d5312b633244d782830e920db40be82770256000c0db85891492032c532813d03460b4c5d48da7014a263413e85a70be617c413840cb93fe1b6c370882a81372674283801b01be2e24466802190621e5c41787a1105a2f5c0db814302ce343469c8d6480372254010801b133a058c4d5401b8042267400d80cb0136035206dc0b7016204ec3b940d5803600844ce8ab3019735ec424402181be006c4ce85070e92032c0a4884900420b3c1618df701aa036c0fa8b6716aa2ebc5a140db92021a0c46e40d5933a037c06580211bee026446640cb8036251a011c92d0b16249200dc8950046040c00d874d133a037c5c4882d17ae141c02380d501be26745c488310f2e159c06581c9119e050c0ca89e681ab037c4ce85070ace032c4d6868312b1032e4ce850701b5008e011889480ab085c03d84a500a9008e08281030036267428380d5171220b45eb8023008f07d40db81128047006c081810f052a008c4ab89a705962322011c01b0206041414a810f01aa008c02382cb1199011e4ce8b8910620af419080471181008e00d8103020a043c4ce80d5171220c43cb882f17661e844168bd7036e141c2bc89e502e633c468588cb0286359408c8cf5032605a4011808b05ce0bb430c80cb197e1d8c3b840d581aa07d43fb8da081ab045414a80d500f2090c08b811f859622f208bc99d00f224c445d83690e521a2c17486c302b6299208ac99d0ace0a94283858f105e2ecc27341138616368409e834f175206ec0e9402f805e00b4171410f933a141c2b380db854a2e244178bb301b5041639883b50207037c00d899d0e9226bc2b385071712051c4178bb301bb0a9406dc35f0545035603c8904803725a406f801b019b1d3466489ae8037006c4b4409b827a0c2a023c0cd0135006e4ce801b01aa036c06f834917121d2441988551136037402389ce81bb2e244168bd71aa60d244dc404783ea019437f836d008e1d0c32a89d11386359c5ae40db81aa2674049834901ba235206ac9a901aa036c06f8895133a2e244168bd71aa620c4401882f176606e40fa810313ca03a414789db073217ec23b81bf069e27740e98d830176030421384da820707d42c4828f1491037e03c891081b7036c4ce88cd01bb2e244188797105e2ecc3d0882d17ae06e428384af0ace15e40a18cb502ce34346b28119064e0c8c30c808b02d2008c3c88413174a324206dc079110e06e44ce80790ace0a3445e868b187a1b0c417828f04221e8417182dd039604dc0ad80a5001e0a7414f40d58e92006a04dcb8910621e5c4178bb30f4220b45eb81b70a0e050c34581671a1a359408c8195013503362fd868b058e1c1c65d40cb82ce0aaa04dc6c5032605a40458cbf00461dc43ce87630542186a04bc0850745006e1da80970036026c4fb899d0a0e1a0c4eb8099114d026e04b80608037025c00d899d00c22e2441887971186050c4208021126d02662968c14812f006c0498cc903bd024e03c80518692240a00dc99d00360144445896b0a0e0184341852d182a252a030c079120d014602889ae8037267400d8969086a141c03c81b9171220b4417883117ae1e845d9879700a224cc4808cb502ce050c08c8d651a1a0c8c0118169011618646af405180f20a1200dc99d0a0e01e40498b89105e20cc5d9885513da025c208845b124223844f9801b13ee06dc14582b7023219644298051083201843464093933a141c25780790372024c04b8b890af620b43918bd7126624041938cd4812f0af44ce80790002025c5c4882d105e2f5c3d08bb31242) (q (ReplayFast.packedGroup 6 0x8441448081074601f441480858b560b0411084ca81030844144874f00131acc71f8c4b0c0e148c2c083eb00fa08840ad8009063a04cc281404f87de013c19d4017802e01ee5de8bf900320cfc159813e804f28f40134061851207e43ab8527015603240308215042609045fc81a9036205dc00c816104b2020453f8a13177d01862c082890e9e07e4293875700c2150c05580c9189601ec0428177031208fc12c827504e6331451e40c984221d9457d8c4b010a006412c827504e6331451e8a3b105102ae037842281272fe45df825902fd02065ec8437020e07f40f8827880f707e43ab85270b020a247138bb7036200b4037819d0bd60f441be8cf7004d018628084f31c6a2edc2d78a7c80b705f401286f717c60cf415781050a5a016c127871b00f61b4c0d9405b867a0abc3058719177a094c0a98d10805f084417182dd005e34a4089895480970d9c3328259186208a465180e304560a9460e80ab153236ac0e182890422024c0788a4b0baa19145be400586ce150c0e18211051235343a680cb0e52081c3188a530576096c1568cad00b6018404080050c1a055c025820080c3089c359405385120e6400184b30a42014c36c86d100fe0e8c07d806f033e383a010ccab0e520da43a684b30a4205540298a5300421b6403040678192019a020c04101de029431540ef8a4203bc0be802500820854082807f0452306c60b409b8966148400c83f300f6054c6ae408f8102016c10a821303b600d46ba866b011e173c2568d3f1c19023e28e83c70405016e12382451a8a379c13e40118a4212cc032858500220854109808f00c2026c0e28d1100de05ec126805b022a140a047c5210966045c04786070135045e2c281c51a220f2c08ac6f91912096c12e409b8682096c2c28c891aea026c2f885ef034e093204dc341067e04fc5e182b31a2205ec52e40618b0a29f430b850100c1023e1a0825b067e16142db8c8905660f2c68840118a4201942c280110ae6026c04782471a2a093a047c521096635f40478a7d0336316a04dc085099a093c62586dd079501060be809b0dbe03bc08a824f00f601bc0d08d110a92010208ac6090dba370403f409b8c560b340d0809a812f184c04b411384220a2453184cd12ee10ca087c2e3026e0b72082c215042606ca07cc155035903de48088e1025a22f2078c367177a04fc1568dfe81db0d8c4d740e59b062f5c41683b7135103863a4874d1499037e4f1856701bb1444081891c81b300044d140d5954a0e62066c3990e9e0e0a065c3690e52004a063ca4f05b90316497812d146d030e00080b8817f086c007851b0ade03dc02f40b993e20d244e54017838e005c06c40b38ace040a01bc02d03b5004e009800f1a1d004602f8011006d02be08d88fe815301e445e81411bd2247202fcad304d500462b98c931c22284c12c8011017e009c2e8805e806f14842b98c93006e134c0a98b7f12ee009a01bc0a9076600dc02f40a9817e009c2e9805e812b02540f440a5842a084c08e82251aee0de4182409b849e182403f40938d46173409a408b8176099470884d480ff1a6435186030b6e04fc5de825b0c7101c64a2893500fe250a01ac6fd0df200d42a5813e80cf09e413e825904b6084c2db886f0049014e3b281550a42134417182df0a92086c02980711a2101862f38d7480bf09cc13e825b0ca5015e289816718ae3812029c2d301ca134a028c7170bda08bc02c805b0289013e21482690855011e1b282a506021b5c6ce82628003037c023896900f200040288079009e00044978053125a015c48e86e90036159c0aa821114ca1a943618177185e2a9c492405780f2013c000892f00a624744b48093117a0a2416540018002014c13089688003014c4b4804f0002159c50c8a3313ca11c41d0405380f224444b4845900a625a42b3809b1096006c02b89ae80a7014c04d88cd02ce36944a34053809e01e42c480a9017223341b686ff013616fc14788310f2e144400081670422014c20a86531a8a213c1d187990431015e0aa852119be05f4259836d050609dc11984e305c61b6405240538b5a16c4177400789160f1c31d8006809f1d24031400192d2116400080df008f03344b440018002006c2b980470a421ebc2688155099e1b0c705839b009e27cc4fa808b13d1013e2b380790002006c02387af0ae6134436181551c161484267839b00ae03ac02f805300c216fc416883117ae354c4ab804f1c9e276a030ca33141a0a044f2405f8ace01e402b8cc901aa28d451b80611079015e497892d124a0184011404792d2000400d8573008e017c02b8e0b027a02bc3ea80670ac214442df80c1018e2ea4418847f01da1e5c4ef84b111e1015e00d80af00ce16fc416883117ae354c46e895700ae276a033c07900cd02be2c4807901d602a60ff82891491017e2c4807901d607fc00d8573117a24bc4968c3d1062015c49282891842292448e40478002006c03c85670e921b5c61684cd04a204f41cd805f01aa332441e8479008e240202fc8bd124a017c01140a58b0a0db437f83f30506337c43a85f516520f42045c5bf00c311f42fd83611061017e23c804781e220c2000c09b00c2017c000804711150186030805f8036026c38280010a22037c664853d105a2f5c6a98047116e228c05980538506148425983f30bea) (ReplayFast.packedGroup 6 0x20c43ef8827002e087c6ea806b045a26e44e883150c461ba417885f705363044631833b042a36ea00bc00503ea235461e8831104e12cc1b4828f005a084c0458215006a1d0c00e8279002e299c038402d848a091c088827d046e172401a874280430014147806506d229340fa80270042006a013c0f3006e05ac0ed402186d2019400281f5059a085401a87430116084c2598585051e007413c80271baa08cc02c8bf719de0f3c091850308ae14142c988310f2e008418689e500570c6443880a8804f159c002828f06d2084c10a801d04f21d0c0098585002e093402e806b1c0e2fe403d833f0bde04e428185050b1e20c43cb802102820c3402b831f0632246a010c005003f07d4466401d84ce1c9c12e8e110676082c2d14017842a084c12085e70b9e005c5e1848b01ae048a008c1db016e00e2007c605049900362c780d510620d3c1114009815e24ba002c0050eaa0034144800903fe0e641a780e0801300143aa80050022084414482c50062038a002c021003a001400480110e9e1d5c01383950b2e007c0138395000a1d5c004801104220a2400780bf010d007e10880030512007a013c0050eae007414480090022084400180270966146c00780bf17b233840ba8897017a08f2013c00900220a241cc8021003a0014108802c80430a24002800900220d944a882a5153219946d587571862166c60e8259045608a46548032803b0a240028009013e004410880030aee05f40fc8527007a05540a8814b176e1d5c055803f048e00646928027016a0b7467b8a4b179a0aa42d38a2712222bbc53c4009800a0044108800305120084015801d03e61d3c3ab80090966146c00780bf17b2338411e804d112e08c46828a26803b00ac01080050022084400182890e9e1d5c02085990086012c01784b30102003c05f86d9011a007404a404b93ea03144f2402f8086034c4ce801104220c546a48cbd0ede1b0c43582e30c4638fc2fb802f0745010e07b88dc808300140158072803b30840694009842200740268009105100ae010800500560042010c0050022084414481f90eae00842a1808302f200745db804c8043001402f8005051200440fc852701561d5c064400581b20104010801105122544002804b03fd0106008802101b200f63b28365054a199461882f511e9008606c8021000a1d34006802100220a240ff8399069e00f451789e3125623ec1ed8a30807b0044144802103fe0e641a7803d0a22037c059811e800b004414480051499008606c801104220a242a1876500421d3404b8041011228bc4f1892b146228246e981730afe06dc0c58d2d123e082428a81d70a6614e438e885f0f3e205c2728655143e01541df8043072a014c688899d00de0a8c1d180f5055a01fa021c7650a860844144839901ea010c0aa826f05b608fc1998813020209ca021c99d09960a8c09e83330085010645a88b1110e228c6dc88b6804300443ac802101c500160ff80050eb1004607f80110eaa251c4d5806105120104008895103f2016c48886e706ca06dc44a88cd02820c640b38bd31c420c0c4ce87950d861e8404e827a80c300443a789ae80830a24008805b0e9e0184036807911aa26e44e8891714da0d8c428804080f30044144874f00b6018403689ab1222092446681410a321f2c4ad406d93ce28dc4e9890112660c3c28c80ed16590186144801100b61d3c0fc80610eae251c4d789a912b624444d5830f16de08243408b5a80b707cc1b383988083267428d856f1735004606c80110512254402081ff00f2268a020c28900220d94020805b01c50106008806d0eb2268c144895106ca006c020894680db00441b286ff1856032c5f182af0136038a008c06d018600444d180898e9a1d4c2b38543011203744ac4089922203b408185110a1e22d450684670112288a008c01100db030c036834f06ce03864d1808f919a32d4488406d85120e640ff800d801a268a008c0c300221d242a189a312b62254488817301da0392008c0110eb2038c061806509660a240708369019607fc70c8dff1a9a01b4656825b011d00463ac80e301b20a24070836901960042071c01b1345033600d89ca810f05d43aa8757042215bc28d84b30b020a241cc81f90b3603340718897025e29f41158187010e1de2071c4cd074e0b5c1808ca107ee08ec1fa40cd89660b8c7058a51112e02f6043818714f9027e0f983d8803f013c16089ff147210545418999003e169c720809f04ee02f4437404f84220a24171810f1c82088458d829f1796292a016c02d13fe105454189991c7e33846948a50805b0b8c16e822105f60be417b802d16d500fe0fc839902fa149c3aa82ff05ee0b744ff84151332007c01f40338066292c4cc85d1009e00ec03d403380662df403d85d5009d0256108828911a629f40c48a5081030a243ab80bf0eaa0844040843714c6044c2d98bd511a50236259821105b61a94705813914fa234a040c51b03f203e2039c2890199017e14481f90199003e2b7851b0102003c02f404d9052185c1be89d880571d5c1088289011a00ac28d856f017e234c09785e90bda0134122402b84220a2404a83a300e600ac6948a831495025610886b31c7e0b82046c2110512148c03e856f017e0204670848f099a382c1d383950e2a013a040c56f0b02023404a826a80fb))) (q (ReplayFast.packedGroup 5 0x29c30e800b0ec61e043b880cf175632fa007c0070e9226ba001c005002207ec4d1800f000a02ec0038001003612cc28f86d70ae60d441288003000a0a3c1088a4b06561cb4139841f02e1003e002801103f6005400b8005002207ec4d18005051e02ec00881f5000e006c2b988cd0a2630f44188797128e0504186895b06ca011436680670b4e009411581651a02003a00ac749000d004600a8011002710740034011800a0a3c00f839906ca004c0018011000e006c0a786d70422006200fc0070eaa268c00280bb051e0e64009800700361b5c52040198656031c1998a3b04e620a405880510215004e00387490eaa005c002828f0732004c1a780070eaa006447d801f12550066002828f07320d94009834f119a30f465a8831122e0cd448e401780c602e2009c013000a0a3c1cc80070e9202641c14013800e00443aa80171346054c0a68005051e0e641b280070a5a01a41a787490032159c05d83bd00260304010812708ae121409489290046333449640218182244c0948a0f08ee28d200cc153029a055400c877304b209cc13c8215147625dc5bf8092802f001c3aa80e2802702ec00981208023001c3aa89a3002200141478399069e023a00ac0070eaa0362009c0bb00ea2fe412c80a28023358c0024007800e0014147801303f600541cc801106ca0084002828f002d0086009800707fa001200fccb51345007647d88dd120236e445e40178422013c4ff84151506266472080bb1c89004600b8005051e004c0fd839900220e0a00bc005051e004c0fd8399002a001c1b2821107fa090c03e808510522e4c1be80c680271d64008c9ab000e004c3a789a30e9e00141478a4900220002009c0130e9e268a009c0070026001414782a680271d3c002828f0002007c5264011800a0a3c27482a50fc6032c17e8cb1042213fc4378c1d0212043401d83f714a1001e4a380071356001400a899d0dbe0a3c0fd839900920d24008815d012223841b288dc80230d24024800501d2397c008836513d627a42b489f28023276c4ab856913b9001e3ac801701b2251c002828f06da0e640fa80650a8e1bfc0088a7f142219c436f801317c602940038a5100ee381c01b813a80230014147836d073207d4010862b00ca151c00e803703b6004410982370c4e093c11585c919b9007631582cd0116084c00e40218c560014147836d073207d437f815d059a2f8c10980db003b02841338066802f0364002828f149a07d400b86c3003a250446a89b91bf2274200ec005051e29340fa89a3119a00ac4d54017934600141478a4d0eb200840668005051e01941b481f5004e235448a8c3d105a) (q (ReplayFast.packedGroup 3 0x6c2b38ca9001226bc288895b1b362442006c013000a0a3c001874d001e254400880090ace144400e800d12b50046002800f002603541a780e90036004423040138026005600789a28027251c000801300061d4c0038911135621c4466401380020014001874d001e07d43a980d5069e150c074801b0a42258c008c165122206dc0e88bd7105a00a2007c7570005002e1bd8d6c800f039c0024003800a03f40098911001e001c008800503ea07ec00180010036233428986830016011c4ad400b82ce30f44168bd71a1a06dc4188797105e1e840cc8513089200140758947131a26a40a08deb00ae3a0c0b482bf015a) (ReplayFast.packedGroup 1 0x1a200540028003051e00040f7874d07b2001c005400180061d4c0008013000a000c3a6800d03ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21916 : (runProg 6 (evenMask 217) (s21916,get4 s21916 0) p21916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h62 h64 h78 h84 h87 h92 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4413 u23 23) u62 62) u87 87) u126 126)
  have u81 := (R (R (R (R Z4414 u23 23) u62 62) u87 87) u126 126)
  have u33 := (R (R (R (R Z4415 u23 23) u62 62) u87 87) u126 126)
  have u97 := (R (R (R (R Z4416 u23 23) u62 62) u87 87) u126 126)
  have u14 := (R (R (R (R (R Z5113 u23 23) u62 62) u78 78) u87 87) u126 126)
  have u86 := (R (R (R (R (R Z5429 u22 22) u23 23) u62 62) u87 87) u126 126)
  have good : Claims4 f s21916 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z826 u78 78),Z5792,(R Z826 u78 78),(R Z826 u78 78)⟩,(R u45 Z1892 45),(R Z2652 u20 20)⟩,⟨⟨Z185,(R (R Z4737 u23 23) u87 87),Z185,Z185⟩,⟨Z1221,Z6118,Z1221,Z1221⟩,Z2077,Z2847⟩,⟨⟨Z380,(R (R Z5056 u62 62) u126 126),Z380,Z380⟩,⟨(R Z1407 u92 92),Z6442,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u107 Z2240 107),(R u107 Z3045 107)⟩,⟨⟨(R u107 Z554 107),(R (R Z5555 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,(R Z1623 u87 87),(R u109 (R u107 Z2409 107) 109),Z3385⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z957 u17 17) u20 20) u23 23),(R (R Z5848 u62 62) u126 126),(R (R (R Z957 u17 17) u20 20) u23 23),(R (R (R Z957 u17 17) u20 20) u23 23)⟩,Z1981,(R u49 Z2693 49)⟩,⟨⟨(R u65 Z239 65),Z4846,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1276 u17 17),Z6210,(R Z1276 u17 17),(R Z1276 u17 17)⟩,Z2095,Z2876⟩,⟨⟨Z400,(R (R Z5266 u62 62) u126 126),Z400,Z400⟩,⟨Z1466,(R Z6548 u92 92),Z1466,Z1466⟩,(R u107 Z2272 107),(R u45 Z3119 45)⟩,⟨⟨Z602,(R (R Z5578 u23 23) u87 87),Z602,Z602⟩,(R Z1754 u33 33),(R u49 Z2491 49),Z3452⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,⟨(R u84 Z1031 84),Z5972,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2028,(R (R Z2756 u22 22) u62 62)⟩,⟨⟨Z300,(R (R Z4967 u23 23) u87 87),Z300,Z300⟩,⟨Z1309,Z6300,Z1309,Z1309⟩,Z2178,Z2942⟩,⟨⟨(R u14 Z471 14),(R (R Z5516 u23 23) u87 87),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1516 u94 94),Z7016,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u45 Z2312 45),(R u128 Z3246 128)⟩,⟨⟨(R u109 Z659 109),(R (R Z5615 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u43 Z1789 43),(R u49 Z2529 49),Z3500⟩⟩,⟨⟨⟨Z159,Z3859,Z159,Z159⟩,⟨(R u86 Z1124 86),Z6050,(R u86 Z1124 86),(R u86 Z1124 86)⟩,Z2054,(R Z2811 u23 23)⟩,⟨⟨Z348,(R (R Z5010 u62 62) u126 126),Z348,Z348⟩,⟨(R Z1357 u92 92),Z6404,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u43 Z2223 43),Z2996⟩,⟨⟨(R Z510 u78 78),(R (R Z5533 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1588,(R Z7338 u16 16),Z1588,Z1588⟩,Z2329,(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨Z773,(R (R Z5696 u62 62) u126 126),Z773,Z773⟩,Z1858,(R u49 Z2587 49),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z904 u17 17) u20 20) u22 22),(R (R Z5809 u62 62) u126 126),(R (R (R Z904 u17 17) u20 20) u22 22),(R (R (R Z904 u17 17) u20 20) u22 22)⟩,(R u109 Z1925 109),(R u84 Z2667 84)⟩,⟨⟨Z194,(R (R Z4814 u23 23) u87 87),Z194,Z194⟩,⟨(R u86 (R u84 Z1238 84) 86),Z6144,(R u86 (R u84 Z1238 84) 86),(R u86 (R u84 Z1238 84) 86)⟩,Z2081,Z2856⟩,⟨⟨Z384,(R (R Z5225 u23 23) u87 87),Z384,Z384⟩,⟨(R Z1411 u92 92),Z6464,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u43 Z2244 43),Z3067⟩,⟨⟨Z559,(R (R Z5561 u23 23) u87 87),Z559,Z559⟩,(R u30 Z1627 30),Z2435,Z3399⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z970 84),(R (R Z5855 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,Z1990,(R u113 Z2712 113)⟩,⟨⟨(R u14 Z258 14),(R (R Z4874 u62 62) u126 126),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1284,(R Z6242 u16 16),Z1284,Z1284⟩,Z2099,(R u128 Z2883 128)⟩,⟨⟨Z406,(R (R Z5296 u62 62) u126 126),Z406,Z406⟩,⟨(R u30 Z1471 30),Z6640,(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u107 Z2276 107),(R u109 Z3147 109)⟩,⟨⟨(R Z612 u92 92),(R (R (R (R Z5582 u23 23) u62 62) u87 87) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1770,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3462⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3806,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1038 84),Z5984,(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z2038,(R u86 Z2770 86)⟩,⟨⟨Z315,(R (R Z4975 u23 23) u87 87),Z315,Z315⟩,⟨(R u30 Z1320 30),Z6328,(R u30 Z1320 30),(R u30 Z1320 30)⟩,Z2200,Z2962⟩,⟨⟨(R u14 Z478 14),(R (R Z5520 u23 23) u87 87),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u30 (R u14 Z1525 14) 30),Z7213,(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,(R u109 Z2316 109),(R u128 Z3297 128)⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R Z5641 u62 62) u126 126),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,(R u107 Z1818 107),(R u113 Z2549 113),Z3517⟩⟩,⟨⟨⟨Z172,Z3863,Z172,Z172⟩,⟨(R u86 Z1131 86),Z6070,(R u86 Z1131 86),(R u86 Z1131 86)⟩,Z2059,Z2827⟩,⟨⟨(R Z352 u87 87),Z5032,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1362,Z6418,Z1362,Z1362⟩,(R u107 Z2227 107),(R u43 Z3009 43)⟩,⟨⟨(R u43 Z521 43),(R (R (R (R Z5540 u23 23) u62 62) u87 87) u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1602,(R (R Z7354 u16 16) u92 92),Z1602,Z1602⟩,(R u45 Z2334 45),Z3325⟩,⟨⟨Z808,(R (R Z5723 u62 62) u126 126),Z808,Z808⟩,Z1870,(R u113 Z2603 113),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 (R u84 Z920 84) 86),Z5818,(R u86 (R u84 Z920 84) 86),(R u86 (R u84 Z920 84) 86)⟩,Z1943,(R u84 Z2672 84)⟩,⟨⟨(R u1 Z213 1),(R (R Z4820 u23 23) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1242 86),Z6160,(R u86 Z1242 86),(R u86 Z1242 86)⟩,Z2087,(R Z2866 u64 64)⟩,⟨⟨Z390,(R (R (R (R Z5233 u23 23) u62 62) u87 87) u126 126),Z390,Z390⟩,⟨Z1419,Z6476,Z1419,Z1419⟩,(R u43 Z2248 43),(R Z3077 u64 64)⟩,⟨⟨(R Z586 u16 16),(R (R Z5567 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1659,(R (R Z2459 u16 16) u64 64),Z3410⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1016 84),(R (R Z5868 u62 62) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1994,(R u113 Z2719 113)⟩,⟨⟨(R u86 Z276 86),(R (R Z4896 u62 62) u126 126),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1293,(R (R Z6256 u16 16) u92 92),Z1293,Z1293⟩,(R u45 (R u43 Z2115 43) 45),(R u49 Z2902 49)⟩,⟨⟨Z429,Z5311,Z429,Z429⟩,⟨Z1483,Z6676,Z1483,Z1483⟩,(R u45 Z2299 45),Z3211⟩,⟨⟨(R Z616 u92 92),Z5587,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1775,(R u113 Z2511 113),Z3467⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1063 u17 17) u22 22) u23 23),Z6012,(R (R (R Z1063 u17 17) u22 22) u23 23),(R (R (R Z1063 u17 17) u22 22) u23 23)⟩,Z2046,(R u86 Z2779 86)⟩,⟨⟨Z328,Z4981,Z328,Z328⟩,⟨(R u30 Z1326 30),Z6350,(R u30 Z1326 30),(R u30 Z1326 30)⟩,Z2204,Z2982⟩,⟨⟨Z499,(R (R Z5525 u23 23) u87 87),Z499,Z499⟩,⟨Z1573,Z7270,Z1573,Z1573⟩,(R u109 Z2321 109),(R u128 Z3307 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5650 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1833 u97 97),(R u113 Z2553 113),Z3545⟩⟩,⟨⟨⟨Z176,Z3875,Z176,Z176⟩,⟨(R u86 Z1140 86),Z6084,(R u86 Z1140 86),(R u86 Z1140 86)⟩,Z2063,(R Z2836 u87 87)⟩,⟨⟨Z359,(R (R Z5040 u62 62) u126 126),Z359,Z359⟩,⟨Z1384,Z6426,Z1384,Z1384⟩,(R u107 Z2232 107),(R u107 Z3028 107)⟩,⟨⟨(R u43 Z530 43),(R (R Z5546 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1610,(R Z7371 u16 16),Z1610,Z1610⟩,(R u109 Z2357 109),Z3351⟩,⟨⟨Z812,(R (R Z5745 u62 62) u126 126),Z812,Z812⟩,Z1879,(R u113 Z2614 113),Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3708,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z924 84),(R (R Z5835 u62 62) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,Z1962,Z2681⟩,⟨⟨(R u65 Z231 65),Z4826,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1247,Z6188,Z1247,Z1247⟩,Z2091,(R u128 Z2871 128)⟩,⟨⟨Z395,Z5247,Z395,Z395⟩,⟨Z1429,Z6508,Z1429,Z1429⟩,(R u43 Z2252 43),(R u128 Z3089 128)⟩,⟨⟨(R Z591 u16 16),(R (R Z5571 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,(R (R Z1672 u92 92) u94 94),(R u128 Z2480 128),Z3436⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1022 84),Z5956,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2017,Z2731⟩,⟨⟨Z286,(R (R Z4923 u23 23) u87 87),Z286,Z286⟩,⟨(R Z1305 u81 81),(R Z6280 u16 16),(R Z1305 u81 81),(R Z1305 u81 81)⟩,Z2155,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z446 65),(R (R Z5511 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1509,Z6696,Z1509,Z1509⟩,(R u45 Z2307 45),(R Z3236 u64 64)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z5596 u62 62) u126 126),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,(R Z1780 u97 97),Z2522,Z3493⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1076 86),Z6032,(R u86 Z1076 86),(R u86 Z1076 86)⟩,Z2050,Z2795⟩,⟨⟨Z335,Z4997,Z335,Z335⟩,⟨Z1353,Z6380,Z1353,Z1353⟩,(R u43 Z2213 43),Z2992⟩,⟨⟨(R Z506 u78 78),(R (R Z5529 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1579,(R (R Z7322 u16 16) u92 92),Z1579,Z1579⟩,(R u109 Z2325 109),(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨Z752,Z5662,Z752,Z752⟩,Z1849,(R u113 Z2558 113),Z3553⟩⟩,⟨⟨⟨Z180,Z3883,Z180,Z180⟩,⟨(R (R u86 Z1145 86) u94 94),(R Z6106 u16 16),(R (R u86 Z1145 86) u94 94),(R (R u86 Z1145 86) u94 94)⟩,Z2067,Z2840⟩,⟨⟨Z369,Z5048,Z369,Z369⟩,⟨Z1398,Z6434,Z1398,Z1398⟩,(R u107 Z2236 107),(R u107 Z3037 107)⟩,⟨⟨(R u107 Z545 107),(R (R Z5551 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1619 u87 87),(R Z7451 u92 92),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3373⟩,⟨⟨Z822,Z5758,Z822,Z822⟩,Z1886,Z2633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z827 u78 78),(R (R Z5794 u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,(R u45 Z1904 45),(R u84 Z2661 84)⟩,⟨⟨(R u84 Z186 84),(R (R Z4749 u62 62) u126 126),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),Z6124,(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,Z2078,Z2850⟩,⟨⟨Z381,(R (R Z5222 u23 23) u87 87),Z381,Z381⟩,⟨(R Z1408 u92 92),Z6444,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u107 Z2241 107),Z3047⟩,⟨⟨(R u107 Z556 107),(R (R Z5556 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z1624 u87 87),(R u109 (R u107 Z2419 107) 109),Z3388⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z958 u17 17) u20 20) u23 23),(R (R Z5850 u62 62) u126 126),(R (R (R Z958 u17 17) u20 20) u23 23),(R (R (R Z958 u17 17) u20 20) u23 23)⟩,Z1982,(R u49 Z2694 49)⟩,⟨⟨Z244,(R (R Z4847 u62 62) u126 126),Z244,Z244⟩,⟨(R Z1279 u17 17),Z6216,(R Z1279 u17 17),(R Z1279 u17 17)⟩,Z2096,(R u128 Z2877 128)⟩,⟨⟨Z402,Z5267,Z402,Z402⟩,⟨(R u30 Z1467 30),(R Z6552 u92 92),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u107 Z2273 107),(R u45 Z3121 45)⟩,⟨⟨Z604,(R (R (R (R Z5579 u23 23) u62 62) u87 87) u126 126),Z604,Z604⟩,(R Z1755 u33 33),(R u49 Z2492 49),Z3454⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1034 84),Z5976,(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z2032,(R Z2757 u22 22)⟩,⟨⟨Z302,(R (R Z4968 u23 23) u87 87),Z302,Z302⟩,⟨(R u30 Z1314 30),Z6304,(R u30 Z1314 30),(R u30 Z1314 30)⟩,Z2193,Z2946⟩,⟨⟨(R u14 Z472 14),(R (R Z5517 u23 23) u87 87),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1517 u94 94),(R (R Z7178 u16 16) u92 92),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 Z2313 109),Z3263⟩,⟨⟨(R u109 Z660 109),(R (R Z5623 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u43 Z1793 43),(R u49 Z2530 49),Z3501⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3860,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u86 Z1125 86),Z6052,(R u86 Z1125 86),(R u86 Z1125 86)⟩,Z2056,Z2815⟩,⟨⟨(R Z349 u87 87),Z5026,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1359 u92 92) u94 94),Z6406,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u43 Z2224 43),(R Z2997 u126 126)⟩,⟨⟨(R Z511 u78 78),(R (R Z5535 u23 23) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1591,(R Z7339 u16 16),Z1591,Z1591⟩,(R u45 Z2330 45),Z3317⟩,⟨⟨Z774,(R (R Z5700 u62 62) u126 126),Z774,Z774⟩,Z1859,(R u49 Z2588 49),Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3674,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R (R Z905 u17 17) u20 20) u22 22),(R (R Z5812 u62 62) u126 126),(R (R (R Z905 u17 17) u20 20) u22 22),(R (R (R Z905 u17 17) u20 20) u22 22)⟩,(R u109 Z1930 109),(R u84 Z2669 84)⟩,⟨⟨(R u1 Z195 1),(R (R Z4815 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 (R u84 Z1239 84) 86),Z6148,(R u86 (R u84 Z1239 84) 86),(R u86 (R u84 Z1239 84) 86)⟩,Z2082,Z2859⟩,⟨⟨Z387,(R (R Z5228 u23 23) u87 87),Z387,Z387⟩,⟨Z1412,Z6466,Z1412,Z1412⟩,(R u43 Z2245 43),(R Z3073 u64 64)⟩,⟨⟨Z565,(R (R Z5562 u23 23) u87 87),Z565,Z565⟩,Z1630,(R Z2456 u64 64),Z3401⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z971 84),(R (R Z5862 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,Z1991,(R u113 Z2713 113)⟩,⟨⟨(R u14 Z262 14),(R (R Z4881 u62 62) u126 126),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1286,(R Z6248 u16 16),Z1286,Z1286⟩,Z2100,(R u128 Z2884 128)⟩,⟨⟨(R u1 Z414 1),(R (R Z5305 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1475 30),Z6648,(R u30 Z1475 30),(R u30 Z1475 30)⟩,(R u107 Z2277 107),(R u109 Z3150 109)⟩,⟨⟨Z613,(R (R (R (R Z5584 u23 23) u62 62) u87 87) u126 126),Z613,Z613⟩,Z1771,(R u113 Z2506 113),Z3463⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z5992 u92 92),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,Z2041,Z2772⟩,⟨⟨Z318,(R (R Z4976 u23 23) u87 87),Z318,Z318⟩,⟨Z1321,Z6332,Z1321,Z1321⟩,Z2201,(R Z2968 u62 62)⟩,⟨⟨Z488,(R (R Z5521 u23 23) u87 87),Z488,Z488⟩,⟨(R u30 (R u14 Z1531 14) 30),Z7246,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,(R u109 Z2317 109),(R u128 Z3298 128)⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z5645 u62 62) u126 126),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,(R u107 Z1819 107),(R u113 Z2550 113),Z3519⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3864,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u86 Z1133 86),Z6072,(R u86 Z1133 86),(R u86 Z1133 86)⟩,Z2060,Z2830⟩,⟨⟨Z353,Z5033,Z353,Z353⟩,⟨Z1365,Z6420,Z1365,Z1365⟩,(R u107 Z2228 107),(R u43 Z3011 43)⟩,⟨⟨(R u43 Z522 43),(R (R Z5541 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1604,(R (R Z7355 u16 16) u92 92),Z1604,Z1604⟩,(R u45 (R u14 Z2336 14) 45),Z3328⟩,⟨⟨Z809,(R (R Z5730 u62 62) u126 126),Z809,Z809⟩,Z1873,(R u113 Z2604 113),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 (R u84 Z921 84) 86),Z5819,(R u86 (R u84 Z921 84) 86),(R u86 (R u84 Z921 84) 86)⟩,Z1950,(R u84 Z2673 84)⟩,⟨⟨(R u65 Z221 65),(R (R Z4822 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1243 86),Z6182,(R u86 Z1243 86),(R u86 Z1243 86)⟩,Z2088,Z2867⟩,⟨⟨Z392,(R (R Z5234 u23 23) u87 87),Z392,Z392⟩,⟨Z1420,Z6480,Z1420,Z1420⟩,(R u43 Z2249 43),(R Z3078 u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z5568 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u128 Z1660 128),(R (R Z2460 u16 16) u64 64),Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1018 84),(R (R Z5869 u62 62) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1995,(R u113 Z2720 113)⟩,⟨⟨Z277,(R (R Z4899 u62 62) u126 126),Z277,Z277⟩,⟨Z1299,(R Z6264 u16 16),Z1299,Z1299⟩,(R u109 (R u107 Z2129 107) 109),(R u49 Z2908 49)⟩,⟨⟨(R u65 Z434 65),(R (R Z5312 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,Z6680,Z1503,Z1503⟩,(R u45 Z2300 45),(R Z3232 u64 64)⟩,⟨⟨(R Z617 u92 92),Z5588,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1777,(R u113 Z2512 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1064 u17 17) u22 22) u23 23),Z6016,(R (R (R Z1064 u17 17) u22 22) u23 23),(R (R (R Z1064 u17 17) u22 22) u23 23)⟩,Z2047,(R Z2781 u126 126)⟩,⟨⟨Z330,Z4987,Z330,Z330⟩,⟨Z1341,Z6352,Z1341,Z1341⟩,Z2205,Z2986⟩,⟨⟨Z500,(R (R Z5526 u23 23) u87 87),Z500,Z500⟩,⟨Z1575,Z7281,Z1575,Z1575⟩,(R u109 Z2322 109),(R u128 Z3308 128)⟩,⟨⟨(R Z748 u16 16),(R (R Z5652 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1837,(R u113 Z2554 113),Z3546⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3880,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u86 Z1142 86) u94 94),Z6088,(R (R u86 Z1142 86) u94 94),(R (R u86 Z1142 86) u94 94)⟩,Z2064,(R Z2837 u87 87)⟩,⟨⟨Z360,Z5042,Z360,Z360⟩,⟨Z1385,Z6428,Z1385,Z1385⟩,(R u107 Z2233 107),(R u107 Z3031 107)⟩,⟨⟨(R u43 Z531 43),(R (R Z5548 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1611,(R Z7388 u16 16),Z1611,Z1611⟩,(R u109 Z2360 109),Z3353⟩,⟨⟨Z813,(R (R Z5748 u62 62) u126 126),Z813,Z813⟩,Z1882,(R u113 Z2616 113),Z3616⟩⟩⟩,⟨⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R u86 Z926 86),(R (R Z5837 u62 62) u126 126),(R u86 Z926 86),(R u86 Z926 86)⟩,Z1965,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z232 65),(R (R Z4836 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R Z6194 u92 92),Z1254,Z1254⟩,Z2092,Z2873⟩,⟨⟨Z397,Z5255,Z397,Z397⟩,⟨Z1432,Z6524,Z1432,Z1432⟩,(R u107 Z2269 107),(R Z3102 u92 92)⟩,⟨⟨Z592,(R (R Z5572 u23 23) u87 87),Z592,Z592⟩,Z1731,(R u128 Z2481 128),Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1025 84),Z5960,(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z2018,Z2734⟩,⟨⟨(R u86 Z289 86),Z4934,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R Z1306 u81 81),(R Z6284 u16 16),(R Z1306 u81 81),(R Z1306 u81 81)⟩,Z2175,(R u113 Z2928 113)⟩,⟨⟨Z455,(R (R Z5512 u23 23) u87 87),Z455,Z455⟩,⟨(R Z1513 u94 94),(R Z6721 u92 92),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u45 Z2309 45),Z3237⟩,⟨⟨(R u45 Z631 45),Z5597,(R u45 Z631 45),(R u45 Z631 45)⟩,(R Z1781 u97 97),(R u49 Z2523 49),Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1077 86),Z6036,(R u86 Z1077 86),(R u86 Z1077 86)⟩,Z2051,Z2804⟩,⟨⟨Z341,Z4998,Z341,Z341⟩,⟨(R (R Z1354 u92 92) u94 94),Z6384,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u43 Z2214 43),(R Z2993 u126 126)⟩,⟨⟨(R Z507 u78 78),(R (R (R (R Z5530 u23 23) u62 62) u87 87) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1582,(R (R Z7333 u16 16) u92 92),Z1582,Z1582⟩,(R u109 Z2326 109),(R u128 (R Z3312 u126 126) 128)⟩,⟨⟨Z758,(R (R Z5678 u62 62) u126 126),Z758,Z758⟩,Z1850,Z2575,Z3555⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3884,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u86 Z1146 86) u94 94),(R Z6108 u16 16),(R (R u86 Z1146 86) u94 94),(R (R u86 Z1146 86) u94 94)⟩,Z2068,Z2841⟩,⟨⟨Z372,(R (R Z5049 u62 62) u126 126),Z372,Z372⟩,⟨Z1399,Z6436,Z1399,Z1399⟩,(R u107 Z2237 107),(R u107 Z3041 107)⟩,⟨⟨(R u107 Z547 107),(R (R Z5552 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1620 u87 87),Z7462,(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u45 (R u43 Z2393 43) 45),Z3375⟩,⟨⟨Z823,(R (R Z5766 u62 62) u126 126),Z823,Z823⟩,Z1887,Z2645,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z829 u78 78),Z5797,(R Z829 u78 78),(R Z829 u78 78)⟩,(R u109 Z1918 109),(R u84 Z2663 84)⟩,⟨⟨(R u84 Z187 84),(R (R Z4770 u23 23) u87 87),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z6132 u92 92),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,Z2079,Z2852⟩,⟨⟨Z382,(R (R Z5223 u23 23) u87 87),Z382,Z382⟩,⟨(R Z1409 u92 92),Z6452,(R Z1409 u92 92),(R Z1409 u92 92)⟩,Z2242,Z3052⟩,⟨⟨(R u107 Z557 107),(R (R (R (R Z5557 u23 23) u62 62) u87 87) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1625,(R u109 (R u107 Z2420 107) 109),Z3392⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z959 u17 17) u20 20) u23 23),(R (R Z5852 u62 62) u126 126),(R (R (R Z959 u17 17) u20 20) u23 23),(R (R (R Z959 u17 17) u20 20) u23 23)⟩,Z1985,Z2705⟩,⟨⟨Z247,Z4856,Z247,Z247⟩,⟨Z1281,Z6220,Z1281,Z1281⟩,Z2097,Z2878⟩,⟨⟨Z404,(R (R Z5283 u62 62) u126 126),Z404,Z404⟩,⟨(R u30 Z1468 30),(R Z6560 u92 92),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u107 Z2274 107),(R u109 Z3143 109)⟩,⟨⟨Z606,(R (R Z5580 u23 23) u87 87),Z606,Z606⟩,(R Z1756 u33 33),(R u49 Z2495 49),Z3458⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1036 84) u92 92),Z5978,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,Z2034,Z2763⟩,⟨⟨Z305,(R (R Z4969 u23 23) u87 87),Z305,Z305⟩,⟨(R u30 Z1318 30),(R Z6312 u92 92),(R u30 Z1318 30),(R u30 Z1318 30)⟩,Z2194,Z2949⟩,⟨⟨Z475,(R (R Z5518 u23 23) u87 87),Z475,Z475⟩,⟨Z1518,(R Z7192 u92 92),Z1518,Z1518⟩,(R u109 Z2314 109),(R u128 Z3295 128)⟩,⟨⟨(R u109 Z663 109),(R (R Z5630 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,(R Z1807 u33 33),(R u49 Z2531 49),Z3505⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u86 Z1127 86),Z6056,(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z2057,Z2818⟩,⟨⟨(R Z350 u87 87),(R (R Z5027 u62 62) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1360,(R Z6410 u92 92),Z1360,Z1360⟩,(R u43 Z2225 43),(R Z2998 u126 126)⟩,⟨⟨Z512,(R (R Z5536 u23 23) u87 87),Z512,Z512⟩,⟨Z1599,(R Z7340 u16 16),Z1599,Z1599⟩,(R u45 Z2331 45),Z3321⟩,⟨⟨Z775,(R (R Z5705 u62 62) u126 126),Z775,Z775⟩,Z1862,(R u49 Z2591 49),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z906 u17 17) u20 20) u22 22),(R (R Z5814 u62 62) u126 126),(R (R (R Z906 u17 17) u20 20) u22 22),(R (R (R Z906 u17 17) u20 20) u22 22)⟩,(R u109 Z1931 109),(R u84 Z2670 84)⟩,⟨⟨(R u1 Z206 1),(R (R Z4817 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u86 (R u84 Z1240 84) 86),Z6152,(R u86 (R u84 Z1240 84) 86),(R u86 (R u84 Z1240 84) 86)⟩,Z2084,(R Z2861 u64 64)⟩,⟨⟨Z388,(R (R Z5230 u23 23) u87 87),Z388,Z388⟩,⟨Z1416,Z6468,Z1416,Z1416⟩,(R u43 Z2246 43),(R Z3074 u64 64)⟩,⟨⟨Z573,(R (R (R (R Z5564 u23 23) u62 62) u87 87) u126 126),Z573,Z573⟩,(R u30 Z1636 30),(R Z2457 u16 16),Z3403⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z972 84),(R (R Z5864 u62 62) u126 126),(R u84 Z972 84),(R u84 Z972 84)⟩,Z1992,(R u113 Z2714 113)⟩,⟨⟨(R u14 Z265 14),(R (R Z4887 u62 62) u126 126),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1287,(R Z6252 u16 16),Z1287,Z1287⟩,Z2101,(R u128 Z2886 128)⟩,⟨⟨(R u1 Z420 1),(R (R Z5308 u62 62) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1477,Z6660,Z1477,Z1477⟩,(R u107 Z2278 107),(R u109 Z3151 109)⟩,⟨⟨(R Z614 u92 92),(R (R Z5585 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1772,(R u113 Z2507 113),Z3464⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z6000,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,Z2043,(R u86 Z2773 86)⟩,⟨⟨(R Z321 u23 23),(R (R (R (R Z4977 u23 23) u62 62) u87 87) u126 126),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u30 Z1324 30),Z6336,(R u30 Z1324 30),(R u30 Z1324 30)⟩,Z2202,Z2975⟩,⟨⟨Z489,(R (R Z5522 u23 23) u87 87),Z489,Z489⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),(R Z7251 u92 92),(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,(R u109 Z2319 109),(R u128 Z3299 128)⟩,⟨⟨Z724,Z5647,Z724,Z724⟩,(R u107 Z1827 107),(R u113 Z2551 113),Z3521⟩⟩,⟨⟨⟨Z174,Z3866,Z174,Z174⟩,⟨(R u86 Z1134 86),Z6076,(R u86 Z1134 86),(R u86 Z1134 86)⟩,Z2061,Z2834⟩,⟨⟨Z354,(R (R Z5034 u62 62) u126 126),Z354,Z354⟩,⟨Z1367,Z6422,Z1367,Z1367⟩,(R u107 Z2229 107),(R u43 Z3016 43)⟩,⟨⟨(R u43 Z525 43),(R (R Z5542 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1605,(R (R Z7356 u16 16) u92 92),Z1605,Z1605⟩,(R u45 (R u14 Z2338 14) 45),Z3337⟩,⟨⟨Z810,(R (R Z5736 u62 62) u126 126),Z810,Z810⟩,Z1875,(R u113 Z2605 113),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 (R u84 Z922 84) 86),(R (R Z5821 u62 62) u126 126),(R u86 (R u84 Z922 84) 86),(R u86 (R u84 Z922 84) 86)⟩,Z1955,(R u84 Z2674 84)⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z4824 u23 23) u62 62) u87 87) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1244 84),Z6184,(R u84 Z1244 84),(R u84 Z1244 84)⟩,Z2089,(R u128 Z2868 128)⟩,⟨⟨Z393,Z5235,Z393,Z393⟩,⟨Z1423,Z6484,Z1423,Z1423⟩,(R u43 Z2250 43),Z3080⟩,⟨⟨(R Z588 u16 16),(R (R Z5569 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u128 Z1661 128),(R u128 Z2475 128),Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1019 84),(R (R Z5871 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1996,(R u113 Z2725 113)⟩,⟨⟨(R u86 Z283 86),(R (R Z4901 u62 62) u126 126),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1301 u81 81),(R Z6268 u16 16),(R Z1301 u81 81),(R Z1301 u81 81)⟩,(R u109 (R u107 Z2140 107) 109),(R u49 Z2911 49)⟩,⟨⟨(R u65 Z437 65),(R (R Z5509 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1506,Z6684,Z1506,Z1506⟩,(R u45 Z2301 45),(R Z3234 u64 64)⟩,⟨⟨Z618,Z5591,Z618,Z618⟩,(R Z1778 u97 97),(R u113 Z2515 113),Z3489⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),Z6020,(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R (R Z1065 u17 17) u22 22) u23 23)⟩,Z2048,Z2787⟩,⟨⟨Z331,(R (R Z4989 u62 62) u126 126),Z331,Z331⟩,⟨Z1342,Z6356,Z1342,Z1342⟩,Z2206,Z2987⟩,⟨⟨Z501,(R (R Z5527 u23 23) u87 87),Z501,Z501⟩,⟨Z1576,(R (R Z7297 u16 16) u92 92),Z1576,Z1576⟩,(R u109 Z2323 109),(R u128 Z3309 128)⟩,⟨⟨(R Z749 u16 16),Z5653,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1840,(R u113 Z2556 113),Z3547⟩⟩,⟨⟨⟨Z178,Z3881,Z178,Z178⟩,⟨(R (R u86 Z1143 86) u94 94),Z6092,(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,Z2065,(R Z2838 u87 87)⟩,⟨⟨Z363,Z5044,Z363,Z363⟩,⟨Z1386,Z6430,Z1386,Z1386⟩,(R u107 Z2234 107),(R u107 Z3033 107)⟩,⟨⟨(R u43 Z532 43),(R (R (R (R Z5549 u23 23) u62 62) u87 87) u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1614,(R Z7389 u16 16),Z1614,Z1614⟩,(R (R Z2381 u78 78) u126 126),Z3357⟩,⟨⟨Z820,(R (R Z5750 u62 62) u126 126),Z820,Z820⟩,Z1884,(R u113 Z2617 113),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z927 86),Z5843,(R u86 Z927 86),(R u86 Z927 86)⟩,Z1967,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z233 65),Z4838,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1255,Z6202,Z1255,Z1255⟩,Z2093,(R u128 Z2874 128)⟩,⟨⟨Z398,(R (R Z5256 u62 62) u126 126),Z398,Z398⟩,⟨(R Z1434 u20 20),(R Z6540 u92 92),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u107 Z2270 107),Z3105⟩,⟨⟨Z593,(R (R (R (R Z5575 u23 23) u62 62) u87 87) u126 126),Z593,Z593⟩,Z1742,Z2483,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1027 84),Z5964,(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z2020,Z2737⟩,⟨⟨(R u86 Z292 86),(R (R Z4935 u62 62) u126 126),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1307,Z6296,Z1307,Z1307⟩,Z2176,(R u113 Z2934 113)⟩,⟨⟨Z459,(R (R Z5514 u23 23) u87 87),Z459,Z459⟩,⟨(R Z1514 u94 94),(R Z6819 u92 92),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u45 Z2310 45),(R u128 Z3241 128)⟩,⟨⟨(R u45 Z634 45),Z5604,(R u45 Z634 45),(R u45 Z634 45)⟩,(R Z1782 u97 97),(R u49 Z2526 49),Z3496⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1088,Z6044,Z1088,Z1088⟩,Z2052,(R Z2809 u23 23)⟩,⟨⟨Z344,(R (R Z5000 u62 62) u126 126),Z344,Z344⟩,⟨(R (R Z1355 u92 92) u94 94),Z6392,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u43 Z2221 43),(R Z2994 u126 126)⟩,⟨⟨(R Z508 u78 78),(R (R Z5531 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1584,(R Z7335 u16 16),Z1584,Z1584⟩,(R u109 Z2327 109),(R u128 (R Z3313 u126 126) 128)⟩,⟨⟨Z764,(R (R Z5685 u62 62) u126 126),Z764,Z764⟩,Z1853,(R u49 Z2576 49),Z3557⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3885,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u86 Z1147 86) u94 94),Z6112,(R (R u86 Z1147 86) u94 94),(R (R u86 Z1147 86) u94 94)⟩,Z2069,Z2844⟩,⟨⟨(R Z377 u16 16),(R (R Z5052 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1403,Z6438,Z1403,Z1403⟩,(R u107 Z2238 107),(R u107 Z3042 107)⟩,⟨⟨(R u107 Z548 107),(R (R Z5553 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1621,(R u45 (R u43 Z2394 43) 45),Z3378⟩,⟨⟨(R Z824 u78 78),(R (R Z5772 u62 62) u126 126),(R Z824 u78 78),(R Z824 u78 78)⟩,Z1888,(R Z2650 u20 20),Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,Z5798,Z883,Z883⟩,(R u109 Z1924 109),(R u84 Z2664 84)⟩,⟨⟨Z189,(R (R Z4782 u62 62) u126 126),Z189,Z189⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),Z6140,(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,Z2080,Z2853⟩,⟨⟨Z383,(R (R Z5224 u23 23) u87 87),Z383,Z383⟩,⟨(R Z1410 u92 92),(R Z6456 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u43 Z2243 43),Z3056⟩,⟨⟨(R u107 Z558 107),(R (R Z5559 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,(R u30 Z1626 30),(R u109 (R u107 Z2421 107) 109),Z3395⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z5854,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1988,(R u113 Z2708 113)⟩,⟨⟨(R u14 Z256 14),(R (R Z4857 u62 62) u126 126),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1283,(R Z6236 u16 16),Z1283,Z1283⟩,Z2098,(R u128 Z2880 128)⟩,⟨⟨Z405,(R (R Z5290 u62 62) u126 126),Z405,Z405⟩,⟨(R u30 Z1470 30),Z6620,(R u30 Z1470 30),(R u30 Z1470 30)⟩,(R u107 Z2275 107),(R u109 Z3145 109)⟩,⟨⟨Z609,(R (R Z5581 u23 23) u87 87),Z609,Z609⟩,Z1768,(R u49 Z2496 49),Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z5980,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,Z2035,(R u86 Z2764 86)⟩,⟨⟨Z309,(R (R Z4974 u23 23) u87 87),Z309,Z309⟩,⟨(R u30 Z1319 30),Z6320,(R u30 Z1319 30),(R u30 Z1319 30)⟩,Z2195,Z2960⟩,⟨⟨(R u14 Z477 14),(R (R (R (R Z5519 u23 23) u62 62) u87 87) u126 126),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u30 (R u14 Z1522 14) 30),Z7200,(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,(R u109 Z2315 109),(R u128 Z3296 128)⟩,⟨⟨(R u109 Z664 109),(R (R Z5636 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,(R u107 Z1815 107),(R u49 Z2532 49),Z3506⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3862,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u86 Z1128 86),(R Z6064 u92 92),(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z2058,Z2819⟩,⟨⟨(R Z351 u87 87),Z5029,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1361,(R Z6412 u92 92),Z1361,Z1361⟩,(R u107 Z2226 107),(R u43 Z3005 43)⟩,⟨⟨(R u43 Z519 43),(R (R Z5537 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1601,(R (R Z7343 u16 16) u92 92),Z1601,Z1601⟩,(R u45 (R u14 Z2333 14) 45),Z3322⟩,⟨⟨Z776,(R (R Z5707 u62 62) u126 126),Z776,Z776⟩,Z1863,(R u113 Z2602 113),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5816 u62 62) u126 126),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R Z1939 u97 97),Z2671⟩,⟨⟨(R u1 Z211 1),(R (R Z4819 u23 23) u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1241 86),Z6156,(R u86 Z1241 86),(R u86 Z1241 86)⟩,Z2086,(R Z2865 u64 64)⟩,⟨⟨Z389,(R (R Z5232 u23 23) u87 87),Z389,Z389⟩,⟨Z1417,Z6472,Z1417,Z1417⟩,(R u43 Z2247 43),(R Z3075 u64 64)⟩,⟨⟨Z579,(R (R Z5566 u23 23) u87 87),Z579,Z579⟩,(R (R Z1650 u16 16) u64 64),(R (R Z2458 u16 16) u64 64),Z3405⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5866 u62 62) u126 126),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,Z1993,(R u113 Z2718 113)⟩,⟨⟨(R Z270 u22 22),(R (R Z4892 u62 62) u126 126),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1292,(R (R Z6253 u16 16) u92 92),Z1292,Z1292⟩,(R u45 (R u43 Z2103 43) 45),Z2889⟩,⟨⟨(R u1 Z423 1),(R (R Z5310 u62 62) u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1479,Z6664,Z1479,Z1479⟩,Z2294,(R Z3153 u126 126)⟩,⟨⟨(R Z615 u92 92),(R (R (R (R Z5586 u23 23) u62 62) u87 87) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1774,(R u113 Z2508 113),Z3465⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z6008,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,Z2044,(R u86 Z2776 86)⟩,⟨⟨(R Z323 u23 23),(R (R Z4978 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u30 Z1325 30),Z6340,(R u30 Z1325 30),(R u30 Z1325 30)⟩,Z2203,Z2976⟩,⟨⟨Z495,(R (R Z5523 u23 23) u87 87),Z495,Z495⟩,⟨Z1572,(R Z7255 u92 92),Z1572,Z1572⟩,(R u109 Z2320 109),(R u128 Z3300 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z5648 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u107 Z1828 107),(R u113 Z2552 113),Z3524⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3868,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u86 Z1137 86),Z6080,(R u86 Z1137 86),(R u86 Z1137 86)⟩,Z2062,(R Z2835 u87 87)⟩,⟨⟨Z356,Z5038,Z356,Z356⟩,⟨Z1383,Z6424,Z1383,Z1383⟩,(R u107 Z2230 107),(R u43 Z3018 43)⟩,⟨⟨(R u43 Z528 43),(R (R Z5545 u23 23) u87 87),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1608,(R (R Z7357 u16 16) u92 92),Z1608,Z1608⟩,(R u109 Z2356 109),Z3339⟩,⟨⟨Z811,(R (R Z5741 u62 62) u126 126),Z811,Z811⟩,Z1876,(R u113 Z2613 113),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z923 84),(R (R Z5830 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,Z1959,Z2675⟩,⟨⟨(R u65 Z226 65),(R (R Z4825 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1245 84),Z6186,(R u84 Z1245 84),(R u84 Z1245 84)⟩,Z2090,Z2869⟩,⟨⟨Z394,(R (R Z5245 u62 62) u126 126),Z394,Z394⟩,⟨Z1425,Z6488,Z1425,Z1425⟩,(R u43 Z2251 43),(R u128 Z3083 128)⟩,⟨⟨(R Z590 u16 16),(R (R (R (R Z5570 u23 23) u62 62) u87 87) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u128 Z1671 128),(R u128 Z2477 128),Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1021 84),(R (R Z5872 u62 62) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2006,(R u113 Z2726 113)⟩,⟨⟨(R u86 Z285 86),(R (R Z4903 u62 62) u126 126),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1304 u81 81),(R Z6272 u16 16),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 (R u107 Z2141 107) 109),(R u113 Z2921 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z5510 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1507,Z6692,Z1507,Z1507⟩,(R u45 Z2306 45),(R Z3235 u64 64)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5594,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,(R Z1779 u97 97),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1068 u17 17) u23 23),Z6024,(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,Z2049,Z2790⟩,⟨⟨Z333,Z4995,Z333,Z333⟩,⟨Z1343,Z6376,Z1343,Z1343⟩,(R u43 Z2212 43),Z2988⟩,⟨⟨Z505,(R (R Z5528 u23 23) u87 87),Z505,Z505⟩,⟨Z1578,(R Z7299 u16 16),Z1578,Z1578⟩,(R u109 Z2324 109),(R u128 Z3310 128)⟩,⟨⟨Z750,(R (R Z5661 u62 62) u126 126),Z750,Z750⟩,Z1841,(R u113 Z2557 113),Z3550⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3882,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u86 Z1144 86),Z6096,(R u86 Z1144 86),(R u86 Z1144 86)⟩,Z2066,(R Z2839 u87 87)⟩,⟨⟨Z365,(R (R Z5045 u62 62) u126 126),Z365,Z365⟩,⟨Z1397,Z6432,Z1397,Z1397⟩,(R u107 Z2235 107),(R u107 Z3035 107)⟩,⟨⟨(R u107 Z542 107),(R (R Z5550 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1617,(R Z7392 u16 16),Z1617,Z1617⟩,Z2382,Z3372⟩,⟨⟨Z821,(R (R Z5752 u62 62) u126 126),Z821,Z821⟩,Z1885,Z2628,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R (R Z5845 u62 62) u126 126),Z936,Z936⟩,Z1975,(R u49 Z2692 49)⟩,⟨⟨(R u65 Z237 65),Z4840,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1275 u17 17),Z6208,(R Z1275 u17 17),(R Z1275 u17 17)⟩,Z2094,(R u128 Z2875 128)⟩,⟨⟨Z399,Z5257,Z399,Z399⟩,⟨(R Z1435 u20 20),(R Z6544 u92 92),(R Z1435 u20 20),(R Z1435 u20 20)⟩,(R u107 Z2271 107),(R u45 Z3117 45)⟩,⟨⟨Z596,(R (R Z5576 u23 23) u87 87),Z596,Z596⟩,Z1748,(R u49 Z2490 49),Z3451⟩⟩,⟨⟨⟨Z87,Z3773,Z87,Z87⟩,⟨(R u84 Z1028 84),(R Z5968 u16 16),(R u84 Z1028 84),(R u84 Z1028 84)⟩,Z2021,Z2746⟩,⟨⟨(R Z295 u78 78),(R (R Z4966 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1308 30),Z6298,(R u30 Z1308 30),(R u30 Z1308 30)⟩,Z2177,(R u113 Z2937 113)⟩,⟨⟨(R u14 Z460 14),(R (R Z5515 u23 23) u87 87),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R Z1515 u94 94),(R (R Z6922 u16 16) u92 92),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u45 Z2311 45),(R u128 Z3244 128)⟩,⟨⟨(R u109 Z657 109),(R (R Z5606 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1784,(R u49 Z2528 49),Z3498⟩⟩,⟨⟨⟨Z156,Z3858,Z156,Z156⟩,⟨(R (R Z1094 u81 81) u87 87),Z6048,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,Z2053,(R Z2810 u23 23)⟩,⟨⟨(R Z347 u87 87),Z5004,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1356 u92 92) u94 94),Z6402,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u43 Z2222 43),(R Z2995 u126 126)⟩,⟨⟨Z509,(R (R Z5532 u23 23) u87 87),Z509,Z509⟩,⟨Z1585,(R Z7336 u16 16),Z1585,Z1585⟩,(R u109 Z2328 109),(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨Z772,(R (R Z5691 u62 62) u126 126),Z772,Z772⟩,Z1856,(R u49 Z2579 49),Z3572⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3886,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1201,Z6116,Z1201,Z1201⟩,Z2076,Z2846⟩,⟨⟨(R Z378 u16 16),(R (R Z5054 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1404,Z6440,Z1404,Z1404⟩,(R u107 Z2239 107),(R u107 Z3044 107)⟩,⟨⟨(R u107 Z551 107),(R (R Z5554 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z1622 u87 87),(R u45 (R u43 Z2395 43) 45),Z3382⟩,⟨⟨(R Z825 u78 78),(R (R Z5777 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,Z1889,(R Z2651 u20 20),Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21916 ok21916)
